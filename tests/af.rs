//! SHACL-AF: `sh:sparql` constraints, `sh:SPARQLFunction`, and `sh:rule`
//! run to fixpoint (stratified, capped, one pinned `NOW()`) before validation.

use shacl::{ShaclError, ShapesGraph, ValidationReport, parse_turtle};

const PREFIXES: &str = "@prefix sh: <http://www.w3.org/ns/shacl#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix ex: <http://ex/> .\n";

/// Inside SPARQL strings (Turtle prefixes do not reach the query).
const Q: &str = "PREFIX ex: <http://ex/> PREFIX xsd: <http://www.w3.org/2001/XMLSchema#>";

fn shapes(ttl: &str) -> Result<ShapesGraph, ShaclError> {
  ShapesGraph::from_turtle(&format!("{PREFIXES}{}", ttl.replace("$Q", Q)))
}

fn validate(shapes: &ShapesGraph, data: &str) -> Result<ValidationReport, ShaclError> {
  shapes.validate(&parse_turtle(&format!("{PREFIXES}{data}")).unwrap())
}

fn local(t: &impl ToString) -> String {
  t.to_string().rsplit(['/', '#']).next().unwrap_or("").trim_end_matches('>').to_owned()
}

/// Sorted focus nodes reported by shape `shape` (local names).
fn foci(report: &ValidationReport, shape: &str) -> Vec<String> {
  let mut v: Vec<_> =
    report.results.iter().filter(|r| local(&r.source_shape) == shape).map(|r| local(&r.focus_node)).collect();
  v.sort();
  v
}

/// A shape failing on every instance of `class`, so the report lists them.
/// `path:<p>` instead fails on every `ex:<p>` value that is not a string
/// (IRIs, numbers), so the report lists each (subject, value) pair.
fn probe(target: &str) -> String {
  match target.strip_prefix("path:") {
    Some(p) => format!(
      "ex:Probe{p} sh:targetSubjectsOf ex:{p} ; sh:path ex:{p} ; sh:datatype xsd:string ; sh:severity sh:Info .\n"
    ),
    None => format!("ex:Probe{target} sh:targetClass ex:{target} ; sh:hasValue ex:nothing ; sh:severity sh:Info .\n"),
  }
}

/// Sorted (focus, value) pairs of shape `shape`: local names, or the lexical
/// form of a literal value.
fn values(report: &ValidationReport, shape: &str) -> Vec<(String, String)> {
  let mut v: Vec<_> = report
    .results
    .iter()
    .filter(|r| local(&r.source_shape) == shape)
    .map(|r| {
      let val = match &r.value {
        Some(oxrdf::Term::Literal(l)) => l.value().to_owned(),
        Some(t) => local(t),
        None => String::new(),
      };
      (local(&r.focus_node), val)
    })
    .collect();
  v.sort();
  v
}

fn pairs(v: &[(&str, &str)]) -> Vec<(String, String)> {
  v.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect()
}

fn pin(s: &mut ShapesGraph, at: &str) {
  s.pin_clock(Some(at.parse().unwrap()));
}

#[test]
fn sparql_constraint_binds_this_and_reports_the_message() {
  let s = shapes(
    r#"ex:S sh:targetClass ex:Person ; sh:severity sh:Warning ;
      sh:sparql [ sh:message "{$this} has no name, only {?label}" ;
        sh:prefixes [ sh:declare [ sh:prefix "ex" ; sh:namespace "http://ex/"^^xsd:anyURI ] ] ;
        sh:select "SELECT $this ?label WHERE { $this ex:label ?label FILTER NOT EXISTS { $this ex:name ?n } }" ] ;
      sh:sparql [ sh:deactivated true ; sh:select "SELECT $this WHERE { }" ] ."#,
  )
  .unwrap();
  assert!(s.warnings().is_empty());
  let report =
    validate(&s, "ex:a a ex:Person ; ex:label \"A\" . ex:b a ex:Person ; ex:label \"B\" ; ex:name \"B\" .").unwrap();
  assert_eq!(foci(&report, "S"), ["a"]);
  let r = &report.results[0];
  assert_eq!(r.message.as_deref(), Some("http://ex/a has no name, only A"));
  assert_eq!(r.messages, [(None, "http://ex/a has no name, only A".into())]);
  assert_eq!(local(&r.source_constraint_component), "SPARQLConstraintComponent");
  assert_eq!(local(&r.result_severity), "Warning");
  assert_eq!(r.value.as_ref().map(local).as_deref(), Some("a"));
  let g = report.to_graph();
  let msg = oxrdf::NamedNode::new("http://www.w3.org/ns/shacl#resultMessage").unwrap();
  assert!(g.triples_for_predicate(&msg).any(|t| t.object.to_string().contains("has no name, only A")));
}

#[test]
fn shape_message_is_the_fallback() {
  let s = shapes(&format!(
    r#"ex:S sh:targetNode ex:a ; sh:message "shape says no" ;
      sh:sparql [ sh:select "{Q} SELECT $this WHERE {{ $this ex:p ?o }}" ] ."#
  ))
  .unwrap();
  let report = validate(&s, "ex:a ex:p 1 .").unwrap();
  assert_eq!(report.results[0].message.as_deref(), Some("shape says no"));
}

#[test]
fn select_must_project_this() {
  let err =
    shapes(&format!(r#"ex:S sh:targetNode ex:a ; sh:sparql [ sh:select "{Q} SELECT ?o WHERE {{ ?s ex:p ?o }}" ] ."#))
      .unwrap_err();
  assert!(err.to_string().contains("must project $this"), "{err}");
}

#[test]
fn rule_output_makes_constraints_pass_or_fail() {
  let s = shapes(
    r#"ex:Naming sh:targetClass ex:Person ;
      sh:rule [ a sh:SPARQLRule ; sh:construct "$Q CONSTRUCT { $this ex:name ?l } WHERE { $this ex:label ?l }" ] ;
      sh:rule [ a sh:SPARQLRule ; sh:construct "$Q CONSTRUCT { $this a ex:Adult } WHERE { $this ex:age ?a FILTER(?a >= 18) }" ] .
    ex:NeedsName sh:targetClass ex:Person ; sh:path ex:name ; sh:minCount 1 .
    ex:AdultNeedsId sh:targetClass ex:Adult ; sh:path ex:id ; sh:minCount 1 ."#,
  )
  .unwrap();
  let report = validate(&s, r#"ex:a a ex:Person ; ex:label "A" ; ex:age 30 . ex:b a ex:Person ; ex:age 10 ."#).unwrap();
  // a got a name from the rule (passes); b has none; a became Adult without ex:id (fails).
  assert_eq!(foci(&report, "NeedsName"), ["b"]);
  assert_eq!(foci(&report, "AdultNeedsId"), ["a"]);
}

#[test]
fn rule_chain_reads_the_previous_rule_output() {
  // B → C runs first by sh:order, so it only fires in a later round.
  let s = shapes(&format!(
    r#"ex:RA sh:targetClass ex:A ; sh:rule [ a sh:SPARQLRule ; sh:order 2 ;
        sh:construct "{Q} CONSTRUCT {{ $this a ex:B }} WHERE {{ }}" ] .
      ex:RB sh:targetClass ex:B ; sh:rule [ a sh:SPARQLRule ; sh:order 1 ;
        sh:construct "{Q} CONSTRUCT {{ $this a ex:C }} WHERE {{ }}" ] .
      {}"#,
    probe("C")
  ))
  .unwrap();
  assert_eq!(foci(&validate(&s, "ex:x a ex:A . ex:y a ex:D .").unwrap(), "ProbeC"), ["x"]);
}

#[test]
fn negation_runs_after_the_rules_it_negates() {
  // By sh:order the negating rule runs first and would mark ex:a an orphan
  // before ex:parent is derived; stratification runs it last.
  let s = shapes(&format!(
    r#"ex:Orphans sh:targetClass ex:Person ; sh:rule [ a sh:SPARQLRule ; sh:order 0 ;
        sh:construct "{Q} CONSTRUCT {{ $this a ex:Orphan }} WHERE {{ FILTER NOT EXISTS {{ $this ex:parent ?p }} }}" ] .
      ex:Parents sh:targetClass ex:Person ; sh:rule [ a sh:SPARQLRule ; sh:order 1 ;
        sh:construct "{Q} CONSTRUCT {{ $this ex:parent ?m }} WHERE {{ ?m ex:child $this }}" ] .
      {}"#,
    probe("Orphan")
  ))
  .unwrap();
  let report = validate(&s, "ex:a a ex:Person . ex:b a ex:Person . ex:m ex:child ex:a .").unwrap();
  assert_eq!(foci(&report, "ProbeOrphan"), ["b"]);
}

#[test]
fn negative_cycle_is_unstratifiable() {
  let err = shapes(&format!(
    r#"ex:S sh:targetClass ex:Q ;
      sh:rule [ a sh:SPARQLRule ; sh:construct "{Q} CONSTRUCT {{ $this a ex:P }} WHERE {{ FILTER NOT EXISTS {{ $this a ex:R }} }}" ] ;
      sh:rule [ a sh:SPARQLRule ; sh:construct "{Q} CONSTRUCT {{ $this a ex:R }} WHERE {{ FILTER NOT EXISTS {{ $this a ex:P }} }}" ] ."#
  ))
  .unwrap_err();
  assert!(matches!(err, ShaclError::Unstratifiable(_)), "{err}");
}

/// The rule form irukame emits for a dolfin `count` in `match:`: an
/// `OPTIONAL` grouped sub-select, `COALESCE` to 0, run once (`sh:targetNode`
/// on the shape itself, `$this` unused).
fn count_rule(shape: &str, head: &str, count: &str, test: &str) -> String {
  format!(
    r#"ex:{shape} sh:targetNode ex:{shape} ; sh:rule [ a sh:SPARQLRule ; sh:construct """{Q} CONSTRUCT {{ {head} }} WHERE {{
      ?x a ex:Dog .
      OPTIONAL {{ SELECT ?x (COUNT(?y) AS ?c) WHERE {{ {count} }} GROUP BY ?x }}
      BIND(COALESCE(?c, 0) AS ?n)
      FILTER(?n {test})
    }}""" ] .
"#
  )
}

#[test]
fn zero_count_fires() {
  let s = shapes(&format!("{}{}", count_rule("Under", "?x a ex:Under", "?x ex:shot ?y", "< 1"), probe("Under"))).unwrap();
  let report = validate(&s, "ex:none a ex:Dog . ex:one a ex:Dog ; ex:shot ex:s1 .").unwrap();
  assert_eq!(foci(&report, "ProbeUnder"), ["none"]);
}

#[test]
fn aggregate_runs_after_the_rule_deriving_its_input() {
  // By sh:order the counting rule runs first and would mark every dog
  // lonely (no ex:friend yet), never retracted; its grouped sub-select is a
  // strict read, so it runs in a later stratum, once the friends exist.
  let s = shapes(&format!(
    r#"{}ex:Friends sh:targetClass ex:Dog ; sh:rule [ a sh:SPARQLRule ; sh:order 1 ;
        sh:construct "{Q} CONSTRUCT {{ $this ex:friend ?f }} WHERE {{ ?f ex:likes $this }}" ] .
      {}"#,
    count_rule("Lonely", "?x a ex:Lonely", "?x ex:friend ?y", "< 2").replace("sh:SPARQLRule ;", "sh:SPARQLRule ; sh:order 0 ;"),
    probe("Lonely")
  ))
  .unwrap();
  let report = validate(&s, "ex:a a ex:Dog . ex:b a ex:Dog . ex:c a ex:Dog . ex:b ex:likes ex:a . ex:c ex:likes ex:a .").unwrap();
  assert_eq!(foci(&report, "ProbeLonely"), ["b", "c"]);
}

/// Harmless-cycles ex. 2 as irukame emits it: `subprop` copies `uniq` to
/// `link`; `link_counting` writes `uniq` for a single `link`. The
/// link_counting → subprop edge is an echo (its head's `link` is its own
/// premise), so only the strict subprop → link_counting edge stays.
const EX2_RULES: &str = r#"ex:Subprop sh:targetNode ex:Subprop ; sh:rule [ a sh:SPARQLRule ; sh:construct """$Q CONSTRUCT { ?x ex:link ?y } WHERE { ?x ex:uniq ?y }""" ] .
ex:LinkCounting sh:targetNode ex:LinkCounting ; sh:rule [ a sh:SPARQLRule ; sh:construct """$Q CONSTRUCT { ?x ex:uniq ?y } WHERE {
  ?x ex:link ?y .
  OPTIONAL { SELECT ?x (COUNT(?z) AS ?c) WHERE { ?x ex:link ?z } GROUP BY ?x }
  BIND(COALESCE(?c, 0) AS ?n) FILTER(?n = 1) }""" ] .
"#;

#[test]
fn ex2_link_counting_stratifies_and_infers_like_retox() {
  let s = shapes(&format!("{EX2_RULES}{}{}", probe("path:uniq"), probe("path:link"))).unwrap();
  // Same data and facts as retox `count_echo_subprop_materializes`.
  let r = validate(&s, "ex:a ex:uniq ex:b . ex:c ex:uniq ex:d . ex:c ex:link ex:e .").unwrap();
  assert_eq!(values(&r, "Probeuniq"), pairs(&[("a", "b"), ("c", "d")]));
  assert_eq!(values(&r, "Probelink"), pairs(&[("a", "b"), ("c", "d"), ("c", "e")]));
}

#[test]
fn ex1_count_echo_through_domain_rule_counts_agree() {
  // counting → domain is an echo (`?c a Ca` is a counting premise);
  // domain → counting is strict (the count reads `a Ca`): no cycle.
  let s = shapes(&format!(
    r#"ex:Counting sh:targetNode ex:Counting ; sh:rule [ a sh:SPARQLRule ; sh:construct """$Q CONSTRUCT {{ ?c ex:countOne ?count }} WHERE {{
        ?c a ex:Ca . ?c ex:propOne ?b .
        OPTIONAL {{ SELECT ?b (COUNT(?o) AS ?k) WHERE {{ ?o a ex:Ca . ?o ex:propOne ?b }} GROUP BY ?b }}
        BIND(COALESCE(?k, 0) AS ?count) }}""" ] .
      ex:Domain sh:targetNode ex:Domain ; sh:rule [ a sh:SPARQLRule ; sh:construct """$Q CONSTRUCT {{ ?c a ex:Ca }} WHERE {{ ?c ex:countOne ?n }}""" ] .
      {}"#,
    probe("path:countOne")
  ))
  .unwrap();
  // retox `count_echo_cycle_materializes` data, plus n5 typed only through
  // the domain rule (retox: rdfs2), which then counts with c.
  let r = validate(
    &s,
    r#"ex:a a ex:Ca ; ex:propOne "x" . ex:b a ex:Ca ; ex:propOne "x" . ex:c a ex:Ca ; ex:propOne "y" .
      ex:n5 ex:propOne "y" ; ex:countOne 7 ."#,
  )
  .unwrap();
  assert_eq!(values(&r, "ProbecountOne"), pairs(&[("a", "2"), ("b", "2"), ("c", "2"), ("n5", "2"), ("n5", "7")]));
}

/// retox `domain_echo_via_peer_still_refused`: `countOne` reaches a peer
/// `?d`, whose `a Ca` is no premise of the writer, so the count cycle stays.
#[test]
fn ex1_domain_rule_without_guard_is_unstratifiable() {
  let rule = |name: &str, q: &str| {
    format!(r#"ex:{name} sh:targetNode ex:{name} ; sh:rule [ a sh:SPARQLRule ; sh:construct """$Q {q}""" ] .
"#)
  };
  let err = shapes(&[
    count_rule("Counting", "?x ex:countOne ?n", "?y ex:propOne ?b . ?x ex:propOne ?b . ?y a ex:Dog", ">= 0"),
    rule("Peer", "CONSTRUCT { ?d ex:countOne ?n } WHERE { ?c ex:countOne ?n . ?c ex:peer ?d }"),
    rule("Domain", "CONSTRUCT { ?c a ex:Dog } WHERE { ?c ex:countOne ?n }"),
  ]
  .concat())
  .unwrap_err();
  let msg = err.to_string();
  assert!(matches!(err, ShaclError::Unstratifiable(_)), "{msg}");
  assert!(msg.starts_with("sh:rule set cannot be stratified: "), "{msg}");
}

/// The brief expected this refused; it is sound to accept, as retox does
/// (`unguarded_uniq_writer_now_accepted`): r2 reads `ex:p`, which no rule
/// writes, so it is on no cycle.
#[test]
fn ex2_unguarded_uniq_writer_off_cycle_is_accepted() {
  let r2 = r#"ex:R2 sh:targetNode ex:R2 ; sh:rule [ a sh:SPARQLRule ; sh:construct """$Q CONSTRUCT { ?x ex:uniq ?y } WHERE { ?x ex:p ?y }""" ] ."#;
  let s = shapes(&format!("{EX2_RULES}{r2}\n{}{}", probe("path:uniq"), probe("path:link"))).unwrap();
  let r = validate(&s, "ex:k ex:p ex:m .").unwrap();
  assert_eq!(values(&r, "Probeuniq"), pairs(&[("k", "m")]));
  assert_eq!(values(&r, "Probelink"), pairs(&[("k", "m")]));
}

/// A `link` writer that is not an echo of link_counting's premise (retox
/// `unguarded_link_writer_rejected`).
#[test]
fn ex2_unguarded_link_writer_on_cycle_is_unstratifiable() {
  let r2 = r#"ex:R2 sh:targetNode ex:R2 ; sh:rule [ a sh:SPARQLRule ; sh:construct """$Q CONSTRUCT { ?y ex:link ?x } WHERE { ?x ex:uniq ?y }""" ] ."#;
  let err = shapes(&format!("{EX2_RULES}{r2}")).unwrap_err();
  let msg = err.to_string();
  assert!(matches!(err, ShaclError::Unstratifiable(_)), "{msg}");
  assert!(msg.starts_with("sh:rule set cannot be stratified: "), "{msg}");
}

#[test]
fn aggregate_cycle_is_unstratifiable_and_names_the_rules() {
  let err = shapes(&format!(
    "{}{}",
    count_rule("Popular", "?x a ex:Popular", "?y ex:friend ?x . ?y a ex:Popular", ">= 1"),
    count_rule("Lonely", "?x ex:friend ?x", "?y a ex:Lonely", "= 0")
  ))
  .unwrap_err();
  let msg = err.to_string();
  assert!(matches!(err, ShaclError::Unstratifiable(_)), "{msg}");
  assert!(msg.starts_with("sh:rule set cannot be stratified: "), "{msg}");
  assert!(msg.contains("<http://ex/Popular> (sh:rule"), "{msg}");
  assert!(!msg.contains("Lonely"), "{msg}");
}

#[test]
fn negation_through_a_function_body_counts() {
  // ex:hasR reads ex:R inside a function; the cycle is still caught.
  let err = shapes(&format!(
    r#"ex:hasR a sh:SPARQLFunction ; sh:parameter [ sh:path ex:x ] ;
        sh:select "{Q} SELECT ?result WHERE {{ BIND(EXISTS {{ ?x a ex:R }} AS ?result) }}" .
      ex:S sh:targetClass ex:Q ;
      sh:rule [ a sh:SPARQLRule ; sh:construct "{Q} CONSTRUCT {{ $this a ex:P }} WHERE {{ FILTER(!ex:hasR($this)) }}" ] ;
      sh:rule [ a sh:SPARQLRule ; sh:construct "{Q} CONSTRUCT {{ $this a ex:R }} WHERE {{ FILTER NOT EXISTS {{ $this a ex:P }} }}" ] ."#
  ))
  .unwrap_err();
  assert!(matches!(err, ShaclError::Unstratifiable(_)), "{err}");
}

#[test]
fn runaway_rule_stops_with_no_fixpoint() {
  let s = shapes(&format!(
    r#"ex:S sh:targetSubjectsOf ex:n ; sh:rule [ a sh:SPARQLRule ;
        sh:construct "{Q} CONSTRUCT {{ $this ex:n ?m }} WHERE {{ $this ex:n ?k BIND(?k + 1 AS ?m) }}" ] ."#
  ))
  .unwrap()
  .with_max_rounds(20);
  let err = validate(&s, "ex:a ex:n 0 .").unwrap_err();
  assert!(matches!(err, ShaclError::NoFixpoint(_)), "{err}");
  assert!(err.to_string().contains("no fixpoint after 20 rounds"), "{err}");
}

#[test]
fn blank_node_heads_are_rejected() {
  let err = shapes(&format!(
    r#"ex:S sh:targetClass ex:A ; sh:rule [ a sh:SPARQLRule ; sh:construct "{Q} CONSTRUCT {{ $this ex:p [] }} WHERE {{ }}" ] ."#
  ))
  .unwrap_err();
  assert!(err.to_string().contains("blank nodes"), "{err}");
}

#[test]
fn recursive_function_hits_the_depth_limit() {
  let s = shapes(&format!(
    r#"ex:loop a sh:SPARQLFunction ; sh:parameter [ sh:path ex:x ] ;
        sh:select "{Q} SELECT ?result WHERE {{ BIND(ex:loop(?x) AS ?result) }}" .
      ex:S sh:targetNode ex:a ; sh:sparql [ sh:select "{Q} SELECT $this WHERE {{ FILTER(BOUND(?v)) BIND(ex:loop($this) AS ?v) }}" ] ."#
  ))
  .unwrap();
  let err = validate(&s, "ex:a ex:p 1 .").unwrap_err();
  assert!(err.to_string().contains("call depth"), "{err}");
}

#[test]
fn one_pinned_now_across_rounds_and_functions() {
  let at = "2026-06-15T12:00:00Z";
  let mut s = shapes(&format!(
    r#"ex:clock a sh:SPARQLFunction ; sh:select "SELECT ?result WHERE {{ BIND(NOW() AS ?result) }}" .
      ex:Stamp sh:targetClass ex:T ; sh:rule [ a sh:SPARQLRule ;
        sh:construct "{Q} CONSTRUCT {{ $this ex:seen ?t ; ex:seenFn ?f }} WHERE {{ BIND(NOW() AS ?t) BIND(ex:clock() AS ?f) }}" ] .
      ex:Spread sh:targetSubjectsOf ex:next ; sh:rule [ a sh:SPARQLRule ;
        sh:construct "{Q} CONSTRUCT {{ ?o a ex:T }} WHERE {{ $this a ex:T ; ex:next ?o }}" ] .
      ex:Same sh:targetClass ex:T ; sh:sparql [ sh:select """{Q} SELECT $this WHERE {{
          {{ $this ex:seen ?a }} UNION {{ $this ex:seenFn ?a }}
          FILTER(?a != "{at}"^^xsd:dateTime) }}""" ] .
      ex:Stamped sh:targetClass ex:T ; sh:property [ sh:path ex:seen ; sh:minCount 1 ] ."#
  ))
  .unwrap();
  pin(&mut s, at);
  // a → b → c: c becomes ex:T two rounds after a is stamped.
  let report = validate(&s, "ex:a a ex:T ; ex:next ex:b . ex:b ex:next ex:c .").unwrap();
  assert!(report.conforms, "{:#?}", report.results);
}

/// The plan's Person / Citizen / CanVote example: `ex:age` is a
/// `xsd:yearMonthDuration` from a SPARQLFunction, compared with `P18Y`.
/// The parentheses around the year difference matter: spargebra 0.4.6 parses
/// `a - b - c` as `a - (b - c)`.
const CAN_VOTE: &str = r#"
ex:age a sh:SPARQLFunction ;
  sh:parameter [ sh:path ex:bd ] ;
  sh:returnType xsd:yearMonthDuration ;
  sh:select """$Q SELECT ?result WHERE {
    BIND(NOW() AS ?now)
    BIND((YEAR(?now) - YEAR(?bd)) - IF(MONTH(?now) < MONTH(?bd) || (MONTH(?now) = MONTH(?bd) && DAY(?now) < DAY(?bd)), 1, 0) AS ?y)
    BIND(STRDT(CONCAT("P", STR(?y), "Y"), xsd:yearMonthDuration) AS ?result)
  }""" .

ex:CanVoteRule a sh:NodeShape ;
  sh:targetClass ex:Citizen ;
  sh:rule [ a sh:SPARQLRule ; sh:construct """$Q
    CONSTRUCT { $this a ex:CanVote } WHERE {
      $this ex:birthdate ?bd .
      BIND(ex:age(?bd) AS ?age)
      FILTER EXISTS {
        $this ex:of_country ?c .
        FILTER NOT EXISTS {
          ?c ex:legal_age_of_vote ?m FILTER(!(?m <= ?age)) } }
    }""" ] .

ex:CanVoteShape a sh:NodeShape ;
  sh:targetClass ex:CanVote ;
  sh:sparql [ sh:message "CanVote: condition not met" ; sh:select """$Q
    SELECT $this WHERE {
      $this ex:birthdate ?bd .
      BIND(ex:age(?bd) AS ?age)
      FILTER NOT EXISTS {
        $this ex:of_country ?c .
        FILTER NOT EXISTS {
          ?c ex:legal_age_of_vote ?m FILTER(!(?m <= ?age)) } }
    }""" ] .
"#;

const CITIZENS: &str = r#"
ex:fr ex:legal_age_of_vote "P18Y"^^xsd:yearMonthDuration .
ex:before a ex:Citizen ; ex:of_country ex:fr ; ex:birthdate "2008-06-14"^^xsd:date .
ex:today a ex:Citizen ; ex:of_country ex:fr ; ex:birthdate "2008-06-15"^^xsd:date .
ex:tomorrow a ex:Citizen ; ex:of_country ex:fr ; ex:birthdate "2008-06-16"^^xsd:date .
ex:claimed a ex:Citizen, ex:CanVote ; ex:of_country ex:fr ; ex:birthdate "2010-01-01"^^xsd:date .
"#;

#[test]
fn eighteenth_birthday_boundary() {
  let mut s = shapes(&format!("{CAN_VOTE}{}", probe("CanVote"))).unwrap();
  pin(&mut s, "2026-06-15T12:00:00Z");
  let report = validate(&s, CITIZENS).unwrap();
  // Function from a rule: 18 on or before the pinned day; not the day after.
  assert_eq!(foci(&report, "ProbeCanVote"), ["before", "claimed", "today"]);
  // Function from a constraint: only the asserted, unearned CanVote fails.
  assert_eq!(foci(&report, "CanVoteShape"), ["claimed"]);
  let r = report.results.iter().find(|r| local(&r.source_shape) == "CanVoteShape").unwrap();
  assert_eq!(r.message.as_deref(), Some("CanVote: condition not met"));

  // One day later, ex:tomorrow turns 18.
  pin(&mut s, "2026-06-16T00:00:00Z");
  let report = validate(&s, CITIZENS).unwrap();
  assert_eq!(foci(&report, "ProbeCanVote"), ["before", "claimed", "today", "tomorrow"]);
}

#[test]
fn sparql_target_selects_by_data_pattern_with_prefixes() {
  // ex:b is a blank node of the data: it is a focus node as is.
  let s = shapes(
    r#"ex:S sh:hasValue ex:nothing ; sh:target [ a sh:SPARQLTarget ;
        sh:prefixes [ sh:declare [ sh:prefix "ex" ; sh:namespace "http://ex/"^^xsd:anyURI ] ] ;
        sh:select "SELECT ?this WHERE { ?this ex:age ?a FILTER(?a >= 18) }" ] ."#,
  )
  .unwrap();
  assert!(s.warnings().is_empty());
  let report = validate(&s, "ex:a ex:age 30 . ex:b ex:age 10 . [] ex:age 40 .").unwrap();
  let mut foci: Vec<_> = report.results.iter().map(|r| r.focus_node.clone()).collect();
  foci.sort_by_key(|t| t.to_string());
  assert_eq!(foci.len(), 2);
  assert!(matches!(foci[0], oxrdf::Term::NamedNode(ref n) if n.as_str() == "http://ex/a"), "{foci:?}");
  assert!(matches!(foci[1], oxrdf::Term::BlankNode(_)), "{foci:?}");
}

#[test]
fn sparql_target_unions_with_target_class_without_duplicates() {
  let s = shapes(
    r#"ex:S sh:targetClass ex:Person ; sh:hasValue ex:nothing ;
      sh:target [ a sh:SPARQLTarget ; sh:select "$Q SELECT ?this WHERE { ?this ex:p ?o }" ] ."#,
  )
  .unwrap();
  let report = validate(&s, "ex:a a ex:Person ; ex:p 1 . ex:b ex:p 2 . ex:c a ex:Person .").unwrap();
  assert_eq!(foci(&report, "S"), ["a", "b", "c"]);
}

#[test]
fn sparql_target_on_a_property_shape() {
  let s = shapes(
    r#"ex:S sh:path ex:name ; sh:minCount 1 ;
      sh:target [ a sh:SPARQLTarget ; sh:select "$Q SELECT ?this WHERE { ?this ex:age ?a }" ] ."#,
  )
  .unwrap();
  assert_eq!(foci(&validate(&s, r#"ex:a ex:age 1 ; ex:name "A" . ex:b ex:age 2 ."#).unwrap(), "S"), ["b"]);
}

#[test]
fn sparql_target_must_project_this() {
  let err = shapes(r#"ex:S sh:target [ a sh:SPARQLTarget ; sh:select "$Q SELECT ?x WHERE { ?x ex:p ?o }" ] ."#)
    .unwrap_err();
  assert!(matches!(err, ShaclError::Sparql { .. }), "{err}");
  assert!(err.to_string().contains("projecting ?this"), "{err}");
  let err = shapes(r#"ex:S sh:target [ a sh:SPARQLTarget ; sh:select "$Q ASK { ?x ex:p ?o }" ] ."#).unwrap_err();
  assert!(err.to_string().contains("projecting ?this"), "{err}");
}

#[test]
fn sparql_target_calls_a_function() {
  let s = shapes(
    r#"ex:isAdult a sh:SPARQLFunction ; sh:parameter [ sh:path ex:x ] ;
        sh:ask "$Q ASK { $x ex:age ?a FILTER(?a >= 18) }" .
      ex:S sh:hasValue ex:nothing ;
        sh:target [ a sh:SPARQLTarget ; sh:select "$Q SELECT ?this WHERE { ?this ex:age ?a FILTER(ex:isAdult(?this)) }" ] ."#,
  )
  .unwrap();
  assert_eq!(foci(&validate(&s, "ex:a ex:age 30 . ex:b ex:age 10 .").unwrap(), "S"), ["a"]);
}

#[test]
fn sparql_target_sees_rule_output() {
  // Rules run before focus selection, so ex:b (an Adult only by the rule) is targeted.
  let s = shapes(
    r#"ex:R sh:targetSubjectsOf ex:age ;
        sh:rule [ a sh:SPARQLRule ; sh:construct "$Q CONSTRUCT { $this a ex:Adult } WHERE { $this ex:age ?a FILTER(?a >= 18) }" ] .
      ex:S sh:hasValue ex:nothing ;
        sh:target [ a sh:SPARQLTarget ; sh:select "$Q SELECT ?this WHERE { ?this a ex:Adult }" ] ."#,
  )
  .unwrap();
  assert_eq!(foci(&validate(&s, "ex:a a ex:Adult . ex:b ex:age 30 . ex:c ex:age 10 .").unwrap(), "S"), ["a", "b"]);
}

#[test]
fn rule_on_a_sparql_target_is_stratified_after_its_writers() {
  // By sh:order ex:R2 runs first and would make ex:b a Voter before ex:R1
  // marks it a Minor; its target's NOT EXISTS puts it in a later stratum.
  let s = shapes(&format!(
    r#"ex:R2 sh:target [ a sh:SPARQLTarget ; sh:select "{Q} SELECT ?this WHERE {{ ?this ex:age ?a FILTER NOT EXISTS {{ ?this a ex:Minor }} }}" ] ;
        sh:rule [ a sh:SPARQLRule ; sh:order 0 ; sh:construct "{Q} CONSTRUCT {{ $this a ex:Voter }} WHERE {{ }}" ] .
      ex:R1 sh:targetSubjectsOf ex:age ;
        sh:rule [ a sh:SPARQLRule ; sh:order 1 ; sh:construct "{Q} CONSTRUCT {{ $this a ex:Minor }} WHERE {{ $this ex:age ?a FILTER(?a < 18) }}" ] .
      {}"#,
    probe("Voter")
  ))
  .unwrap();
  assert_eq!(foci(&validate(&s, "ex:a ex:age 30 . ex:b ex:age 10 .").unwrap(), "ProbeVoter"), ["a"]);
}

#[test]
fn sparql_target_type_binds_parameters_from_the_target_node() {
  let s = shapes(
    r#"ex:OlderThan a sh:SPARQLTargetType ;
        sh:parameter [ sh:path ex:age ] ;
        sh:parameter [ sh:path ex:unit ; sh:optional true ] ;
        sh:select "$Q SELECT ?this WHERE { ?this ex:age ?a FILTER(?a > $age) }" .
      ex:S sh:hasValue ex:nothing ; sh:target [ a ex:OlderThan ; ex:age 20 ] .
      ex:T sh:hasValue ex:nothing ; sh:target [ a ex:OlderThan ; ex:age 50 ] ."#,
  )
  .unwrap();
  let report = validate(&s, "ex:a ex:age 30 . ex:b ex:age 60 . ex:c ex:age 10 .").unwrap();
  assert_eq!(foci(&report, "S"), ["a", "b"]);
  assert_eq!(foci(&report, "T"), ["b"]);
  let err = shapes(
    r#"ex:OlderThan a sh:SPARQLTargetType ; sh:parameter [ sh:path ex:age ] ;
        sh:select "$Q SELECT ?this WHERE { ?this ex:age ?a FILTER(?a > $age) }" .
      ex:S sh:target [ a ex:OlderThan ] ."#,
  )
  .unwrap_err();
  assert!(err.to_string().contains("required parameter"), "{err}");
}

#[test]
fn sparql_target_errors_fail_validation() {
  let s = shapes(
    r#"ex:loop a sh:SPARQLFunction ; sh:parameter [ sh:path ex:x ] ; sh:select "$Q SELECT (ex:loop($x) AS ?r) WHERE { }" .
      ex:S sh:hasValue ex:nothing ;
        sh:target [ a sh:SPARQLTarget ; sh:select "$Q SELECT ?this WHERE { ?this ex:p ?o BIND(ex:loop(?this) AS ?v) FILTER(BOUND(?v)) }" ] ."#,
  )
  .unwrap();
  assert!(matches!(validate(&s, "ex:a ex:p 1 .").unwrap_err(), ShaclError::Sparql { .. }));
}

#[test]
fn deactivated_shape_skips_its_sparql_target() {
  let s = shapes(
    r#"ex:S sh:deactivated true ; sh:hasValue ex:nothing ;
      sh:target [ a sh:SPARQLTarget ; sh:select "$Q SELECT ?this WHERE { ?this ex:p ?o }" ] ."#,
  )
  .unwrap();
  assert!(validate(&s, "ex:a ex:p 1 .").unwrap().conforms);
}

/// `$this` is written into the patterns for the join order (BUGS.md,
/// solar-community F), but a sub-SELECT that does not project it keeps its own.
#[test]
fn pre_bound_this_stays_out_of_a_sub_select_that_does_not_project_it() {
  let s = shapes(
    r#"ex:S sh:targetNode ex:a ;
      sh:sparql [ sh:select "$Q SELECT $this ?n WHERE { $this ex:p ?v . { SELECT (COUNT(?this) AS ?n) WHERE { ?this ex:p ?o } } FILTER(?n != 2) }" ] ."#,
  )
  .unwrap();
  let report = validate(&s, "ex:a ex:p 1 . ex:b ex:p 2 .").unwrap();
  assert!(report.conforms, "{:?}", report.results);
}

/// Guards the class-target read being (_ rdf:type _): a new `x a Sub` with
/// Sub subClassOf C must re-run the rule targeting C.
#[test]
fn rule_reruns_on_subclass_type_change() {
  let s = shapes(&format!(
    r#"ex:RC sh:targetClass ex:C ; sh:order 0 ;
      sh:rule [ a sh:SPARQLRule ; sh:construct "{Q} CONSTRUCT {{ $this ex:flag true }} WHERE {{ }}" ] .
    ex:RT sh:targetSubjectsOf ex:seed ; sh:order 1 ;
      sh:rule [ a sh:SPARQLRule ; sh:construct "{Q} CONSTRUCT {{ $this a ex:Sub }} WHERE {{ }}" ] .
    ex:NeedFlag sh:targetNode ex:x ; sh:path ex:flag ; sh:minCount 1 ."#
  ))
  .unwrap();
  let r = validate(
    &s,
    "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\nex:Sub rdfs:subClassOf ex:C .\nex:x ex:seed 1 .",
  )
  .unwrap();
  assert!(r.conforms, "{:?}", r.results);
}

/// Guards the skip mark position: a recursive rule must see its own output.
#[test]
fn recursive_rule_sees_its_own_output() {
  let s = shapes(&format!(
    r#"ex:T sh:targetSubjectsOf ex:knows ;
      sh:rule [ a sh:SPARQLRule ; sh:construct "{Q} CONSTRUCT {{ $this ex:knows ?z }} WHERE {{ $this ex:knows ?y . ?y ex:knows ?z }}" ] .
    ex:Need sh:targetNode ex:a ; sh:path ex:knows ; sh:minCount 3 ."#
  ))
  .unwrap();
  let r = validate(&s, "ex:a ex:knows ex:b . ex:b ex:knows ex:c . ex:c ex:knows ex:d .").unwrap();
  assert!(r.conforms, "{:?}", r.results);
}

/// Guards the wildcard read for UUID(): without it the rule is skipped in
/// round 2 and the run converges silently.
#[test]
fn nondeterministic_rule_hits_no_fixpoint() {
  let s = shapes(&format!(
    r#"ex:S sh:targetSubjectsOf ex:seed ; sh:rule [ a sh:SPARQLRule ;
        sh:construct "{Q} CONSTRUCT {{ $this ex:id ?u }} WHERE {{ BIND(UUID() AS ?u) }}" ] ."#
  ))
  .unwrap()
  .with_max_rounds(20);
  let err = validate(&s, "ex:x ex:seed 1 .").unwrap_err();
  assert!(matches!(err, ShaclError::NoFixpoint(_)), "{err}");
}

/// Accepted behaviour: the UUID() rule gets a positive edge from every
/// writer, closing a cycle with the other rule's strict NOT EXISTS read.
#[test]
fn nondeterministic_rule_in_negation_cycle_is_unstratifiable() {
  let err = shapes(&format!(
    r#"ex:S sh:targetSubjectsOf ex:seed ;
      sh:rule [ a sh:SPARQLRule ; sh:construct "{Q} CONSTRUCT {{ $this ex:p ?u }} WHERE {{ BIND(UUID() AS ?u) }}" ] ;
      sh:rule [ a sh:SPARQLRule ; sh:construct "{Q} CONSTRUCT {{ $this ex:q true }} WHERE {{ FILTER NOT EXISTS {{ $this ex:p ?x }} }}" ] ."#
  ))
  .unwrap_err();
  assert!(matches!(err, ShaclError::Unstratifiable(_)), "{err}");
}

/// UUID() inside NOT EXISTS must stay a strict wildcard read: the rule then
/// negates everything it writes, a strict self-loop.
#[test]
fn uuid_inside_not_exists_is_a_strict_read() {
  let err = shapes(&format!(
    r#"ex:S sh:targetSubjectsOf ex:seed ;
      sh:rule [ a sh:SPARQLRule ; sh:construct "{Q} CONSTRUCT {{ $this ex:p ex:o }} WHERE {{ FILTER NOT EXISTS {{ $this ex:r ?x FILTER(STR(?x) != STR(UUID())) }} }}" ] ."#
  ))
  .unwrap_err();
  assert!(matches!(err, ShaclError::Unstratifiable(_)), "{err}");
}

// SHACL-SPARQL custom constraint components (SHACL 6). Every name starts
// with `custom_`.

fn ex_path(local: &str) -> shacl::Path {
  shacl::Path::Predicate(oxrdf::NamedNode::new(format!("http://ex/{local}")).unwrap())
}

#[test]
fn custom_node_select_validator_binds_this_and_param() {
  let s = shapes(
    "ex:HasValueOf a sh:ConstraintComponent ; sh:parameter [ sh:path ex:required ] ;
      sh:nodeValidator [ sh:message \"{$this} lacks {$required}\" ;
        sh:select \"$Q SELECT $this WHERE { FILTER NOT EXISTS { $this ?p $required } }\" ] .
    ex:S a sh:NodeShape ; sh:targetNode ex:a, ex:b ; ex:required \"x\" .
    ex:W a sh:NodeShape ; sh:targetNode ex:b ; sh:severity sh:Warning ; ex:required \"x\" .",
  )
  .unwrap();
  let r = validate(&s, "ex:a ex:p \"x\" . ex:b ex:p \"y\" .").unwrap();
  assert_eq!(foci(&r, "S"), vec!["b"]);
  let res = r.results.iter().find(|x| local(&x.source_shape) == "S").unwrap();
  assert_eq!(res.source_constraint_component.as_str(), "http://ex/HasValueOf");
  assert_eq!(res.message.as_deref(), Some("http://ex/b lacks x"));
  assert_eq!(res.messages, vec![(None, "http://ex/b lacks x".to_string())]);
  assert_eq!(local(res.value.as_ref().unwrap()), "b");
  assert!(res.result_path.is_none());
  assert_eq!(local(&res.result_severity), "Violation");
  assert_eq!(foci(&r, "W"), vec!["b"]);
  let w = r.results.iter().find(|x| local(&x.source_shape) == "W").unwrap();
  assert_eq!(local(&w.result_severity), "Warning");
}

#[test]
fn custom_select_without_template_uses_default_message() {
  let s = shapes(
    "ex:C a sh:ConstraintComponent ; sh:parameter [ sh:path ex:p ] ;
      sh:nodeValidator [ sh:select \"SELECT $this WHERE { }\" ] .
    ex:S a sh:NodeShape ; sh:targetNode ex:a ; ex:p 1 .",
  )
  .unwrap();
  let r = validate(&s, "ex:a ex:q 1 .").unwrap();
  assert_eq!(r.results.len(), 1);
  assert_eq!(r.results[0].message.as_deref(), Some("Value violates C"));
  assert!(r.results[0].messages.is_empty());
}

#[test]
fn custom_property_validator_substitutes_path() {
  let s = shapes(
    "ex:Forbidden a sh:ConstraintComponent ; sh:parameter [ sh:path ex:forbidden ] ;
      sh:propertyValidator [ sh:select \"$Q SELECT $this ?value WHERE { $this $PATH ?value FILTER(?value = $forbidden) }\" ] .
    ex:N a sh:NodeShape ; sh:targetNode ex:a ; sh:property ex:P1, ex:P2, ex:P3 .
    ex:P1 sh:path ex:name ; ex:forbidden \"bad\" .
    ex:P2 sh:path ( ex:parent ex:name ) ; ex:forbidden \"bad\" .
    ex:P3 sh:path [ sh:inversePath ex:child ] ; ex:forbidden ex:bad .",
  )
  .unwrap();
  let r =
    validate(&s, "ex:a ex:name \"bad\" ; ex:parent ex:p . ex:p ex:name \"bad\" . ex:bad ex:child ex:a .").unwrap();
  let by = |n: &str| r.results.iter().filter(|x| local(&x.source_shape) == n).collect::<Vec<_>>();
  assert_eq!((by("P1").len(), by("P2").len(), by("P3").len()), (1, 1, 1), "{:#?}", r.results);
  assert_eq!(by("P1")[0].result_path, Some(ex_path("name")));
  assert_eq!(by("P2")[0].result_path, Some(shacl::Path::Sequence(vec![ex_path("parent"), ex_path("name")])));
  assert_eq!(by("P3")[0].result_path, Some(shacl::Path::Inverse(Box::new(ex_path("child")))));
  assert_eq!(values(&r, "P1"), pairs(&[("a", "bad")]));
  assert_eq!(values(&r, "P2"), pairs(&[("a", "bad")]));
  assert_eq!(values(&r, "P3"), pairs(&[("a", "bad")]));
}

/// Every `Path::to_sparql` variant agrees with core path evaluation:
/// reporting every value through `$PATH` equals `sh:in ()` failing every value.
#[test]
fn custom_path_parity_with_core() {
  for path in [
    "[ sh:alternativePath ( ex:a ex:b ) ]",
    "[ sh:zeroOrMorePath ex:a ]",
    "[ sh:oneOrMorePath ex:a ]",
    "[ sh:zeroOrOnePath ex:a ]",
  ] {
    let s = shapes(&format!(
      "ex:Every a sh:ConstraintComponent ; sh:parameter [ sh:path ex:every ] ;
        sh:propertyValidator [ sh:select \"SELECT $this ?value WHERE {{ $this $PATH ?value }}\" ] .
      ex:N a sh:NodeShape ; sh:targetNode ex:x ; sh:property ex:C, ex:K .
      ex:C sh:path {path} ; ex:every true .
      ex:K sh:path {path} ; sh:in ( ) ."
    ))
    .unwrap();
    let r = validate(&s, "ex:x ex:a ex:y ; ex:b ex:z . ex:y ex:a ex:w .").unwrap();
    let mut c = values(&r, "C");
    c.dedup();
    assert_eq!(c, values(&r, "K"), "path {path}");
    assert!(!c.is_empty(), "path {path}");
  }
}

#[test]
fn custom_validator_choice() {
  // Only a property validator, used on a node shape: does not apply.
  let s = shapes(
    "ex:C a sh:ConstraintComponent ; sh:parameter [ sh:path ex:p ] ;
      sh:propertyValidator [ sh:select \"SELECT $this ?value WHERE { $this $PATH ?value }\" ] .
    ex:S a sh:NodeShape ; sh:targetNode ex:a ; ex:p 1 .",
  )
  .unwrap();
  assert!(validate(&s, "ex:a ex:q 1 .").unwrap().results.is_empty());
  // Only sh:validator (ASK), used on a property shape: applies.
  let s = shapes(
    "ex:C a sh:ConstraintComponent ; sh:parameter [ sh:path ex:p ] ;
      sh:validator [ sh:ask \"ASK { FILTER(false) }\" ] .
    ex:N a sh:NodeShape ; sh:targetNode ex:a ; sh:property ex:P . ex:P sh:path ex:q ; ex:p 1 .",
  )
  .unwrap();
  assert_eq!(validate(&s, "ex:a ex:q 1 .").unwrap().results.len(), 1);
}

const PREFIXED: &str = "ex:Prefixed a sh:ConstraintComponent ; sh:parameter [ sh:path ex:prefix ] ;
  sh:validator [ sh:message \"{$value} lacks {$prefix}\" ; sh:ask \"ASK { FILTER(STRSTARTS(STR($value), $prefix)) }\" ] .";

#[test]
fn custom_ask_validator_per_value() {
  let s = shapes(&format!(
    "{PREFIXED}
    ex:N a sh:NodeShape ; sh:targetNode ex:a ; sh:property ex:P . ex:P sh:path ex:code ; ex:prefix \"AB\" ."
  ))
  .unwrap();
  let r = validate(&s, "ex:a ex:code \"AB1\", \"XY2\" .").unwrap();
  assert_eq!(values(&r, "P"), pairs(&[("a", "XY2")]));
  assert_eq!(r.results[0].result_path, Some(ex_path("code")));
  assert_eq!(r.results[0].message.as_deref(), Some("XY2 lacks AB"));
  assert_eq!(r.results[0].source_constraint_component.as_str(), "http://ex/Prefixed");
  // On a node shape the value node is the focus node.
  let s = shapes(&format!("{PREFIXED}\n ex:S a sh:NodeShape ; sh:targetNode \"ZZ\" ; ex:prefix \"AB\" .")).unwrap();
  let r = validate(&s, "").unwrap();
  assert_eq!(values(&r, "S"), pairs(&[("\"ZZ\"", "ZZ")]));
}

#[test]
fn custom_multi_valued_param_is_a_cross_product() {
  let s = shapes(&format!(
    "{PREFIXED}
    ex:N a sh:NodeShape ; sh:targetNode ex:a ; sh:property ex:P . ex:P sh:path ex:code ; ex:prefix \"A\", \"B\" ."
  ))
  .unwrap();
  // "AX" fails prefix B; "C" fails A and B.
  assert_eq!(
    values(&validate(&s, "ex:a ex:code \"AX\", \"C\" .").unwrap(), "P"),
    pairs(&[("a", "AX"), ("a", "C"), ("a", "C")])
  );
}

#[test]
fn custom_optional_param_absent_is_unbound() {
  let s = shapes(
    "ex:Max a sh:ConstraintComponent ; sh:parameter [ sh:path ex:on ] , [ sh:path ex:max ; sh:optional true ] ;
      sh:validator [ sh:ask \"ASK { FILTER(STRLEN(STR($value)) <= COALESCE($max, 3)) }\" ] .
    ex:N a sh:NodeShape ; sh:targetNode ex:a ; sh:property ex:P, ex:Q .
    ex:P sh:path ex:code ; ex:on true .
    ex:Q sh:path ex:code2 ; ex:on true ; ex:max 5 .",
  )
  .unwrap();
  let r = validate(&s, "ex:a ex:code \"abcd\" ; ex:code2 \"abcd\" .").unwrap();
  assert_eq!(foci(&r, "P"), vec!["a"]);
  assert!(foci(&r, "Q").is_empty());
}

#[test]
fn custom_missing_mandatory_param_does_not_apply() {
  let s = shapes(
    "ex:C a sh:ConstraintComponent ; sh:parameter [ sh:path ex:need ] , [ sh:path ex:opt ; sh:optional true ] ;
      sh:nodeValidator [ sh:select \"SELECT $this WHERE { }\" ] .
    ex:S a sh:NodeShape ; sh:targetNode ex:a ; ex:opt 1 .",
  )
  .unwrap();
  assert!(validate(&s, "ex:a ex:q 1 .").unwrap().results.is_empty());
  // Spec-literal: a component whose parameters are all optional applies to
  // every shape with a suitable validator, even one with none of them.
  let s = shapes(
    "ex:C a sh:ConstraintComponent ; sh:parameter [ sh:path ex:opt ; sh:optional true ] ;
      sh:nodeValidator [ sh:select \"SELECT $this WHERE { }\" ] .
    ex:S a sh:NodeShape ; sh:targetNode ex:a .",
  )
  .unwrap();
  assert_eq!(foci(&validate(&s, "ex:a ex:q 1 .").unwrap(), "S"), vec!["a"]);
}

#[test]
fn custom_malformed_definitions_fail_at_load() {
  let bad = |ttl: &str, needle: &str| match shapes(ttl) {
    Err(ShaclError::Sparql { reason, .. }) => assert!(reason.contains(needle), "{reason}"),
    other => panic!("expected a Sparql error ({needle}), got {:?}", other.map(|_| ())),
  };
  bad(
    "ex:C a sh:ConstraintComponent ; sh:parameter [ sh:path ex:p ] ; sh:validator [ sh:message \"m\" ] .",
    "sh:select",
  );
  bad(
    "ex:C a sh:ConstraintComponent ; sh:parameter [ sh:path ex:value ] ; sh:validator [ sh:ask \"ASK {}\" ] .",
    "reserved",
  );
  bad(
    "ex:C a sh:ConstraintComponent ; sh:parameter [ sh:path ex:shapesGraph ] ; sh:validator [ sh:ask \"ASK {}\" ] .",
    "reserved",
  );
  bad(
    "ex:C a sh:ConstraintComponent ; sh:parameter [ sh:optional true ] ; sh:validator [ sh:ask \"ASK {}\" ] .",
    "sh:path",
  );
  bad(
    "ex:C a sh:ConstraintComponent ; sh:parameter [ sh:path ex:p ] ;
       sh:propertyValidator [ sh:select \"SELECT $this WHERE { $PATH ?p ?o }\" ] .",
    "predicate",
  );
  // A node shape using a component whose validator needs $PATH.
  let e = shapes(
    "ex:C a sh:ConstraintComponent ; sh:parameter [ sh:path ex:p ] ;
      sh:validator [ sh:select \"SELECT $this ?value WHERE { $this $PATH ?value }\" ] .
    ex:S a sh:NodeShape ; sh:targetNode ex:a ; ex:p 1 .",
  )
  .err()
  .unwrap();
  assert!(matches!(e, ShaclError::InvalidShape { .. }), "{e:?}");
}

#[test]
fn custom_deactivated_component_validator_and_shape_are_skipped() {
  let s = shapes(
    "ex:D a sh:ConstraintComponent ; sh:deactivated true ; sh:parameter [ sh:path ex:p ] ;
      sh:nodeValidator [ sh:select \"SELECT $this WHERE { }\" ] .
    ex:E a sh:ConstraintComponent ; sh:parameter [ sh:path ex:p ] ;
      sh:nodeValidator [ sh:deactivated true ; sh:select \"SELECT $this WHERE { }\" ] .
    ex:S a sh:NodeShape ; sh:targetNode ex:a ; ex:p 1 .",
  )
  .unwrap();
  assert!(validate(&s, "ex:a ex:q 1 .").unwrap().results.is_empty());
  // A deactivated node shape: neither its $PATH validator nor its $PATH
  // sh:sparql is parsed.
  shapes(
    "ex:C a sh:ConstraintComponent ; sh:parameter [ sh:path ex:p ] ;
      sh:validator [ sh:select \"SELECT $this ?value WHERE { $this $PATH ?value }\" ] .
    ex:S a sh:NodeShape ; sh:deactivated true ; ex:p 1 ;
      sh:sparql [ sh:select \"SELECT $this WHERE { $this $PATH ?v }\" ] .",
  )
  .unwrap();
}

#[test]
fn custom_sparql_constraint_on_property_shape_uses_path() {
  let q = "sh:sparql [ sh:select \"SELECT $this ?value WHERE { $this $PATH ?value }\" ]";
  let s =
    shapes(&format!("ex:N a sh:NodeShape ; sh:targetNode ex:a ; sh:property ex:P . ex:P sh:path ex:name ; {q} ."))
      .unwrap();
  let r = validate(&s, "ex:a ex:name \"n\" .").unwrap();
  assert_eq!(values(&r, "P"), pairs(&[("a", "n")]));
  assert_eq!(r.results[0].result_path, Some(ex_path("name")));
  let e = shapes(&format!("ex:S a sh:NodeShape ; sh:targetNode ex:a ; {q} .")).err().unwrap();
  assert!(matches!(e, ShaclError::InvalidShape { .. }) && e.to_string().contains("PATH"), "{e:?}");
}

#[test]
fn custom_rules_still_reject_path() {
  let r = shapes(
    "ex:S a sh:NodeShape ; sh:targetNode ex:a ; sh:rule [ a sh:SPARQLRule ;
      sh:construct \"$Q CONSTRUCT { $this ex:q ?o } WHERE { $this $PATH ?o }\" ] .",
  );
  let e = r.err().unwrap();
  assert!(e.to_string().contains("$PATH"), "{e}");
}

#[test]
fn custom_sparql_message_prefers_untagged_or_en() {
  let msg = |messages: &str| {
    let s = shapes(&format!(
      "ex:S a sh:NodeShape ; sh:targetNode ex:a ; sh:sparql [ sh:message {messages} ; sh:select \"SELECT $this WHERE {{ }}\" ] ."
    ))
    .unwrap();
    validate(&s, "ex:a ex:q 1 .").unwrap().results[0].message.clone()
  };
  assert_eq!(msg("\"bonjour\"@fr, \"hello\"@en, \"plain\"").as_deref(), Some("plain"));
  assert_eq!(msg("\"bonjour\"@fr, \"hello\"@en").as_deref(), Some("hello"));
}
