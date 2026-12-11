//! One small Turtle case per constraint component, plus the pitfalls the
//! W3C suite does not pin down (term identity, recursion, the unknown-custom-target warning).

use shacl::{ShapesGraph, ValidationReport, parse_turtle};

const PREFIXES: &str = "@prefix sh: <http://www.w3.org/ns/shacl#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix ex: <http://ex/> .\n";

fn run(shapes: &str, data: &str) -> ValidationReport {
  let shapes = ShapesGraph::from_turtle(&format!("{PREFIXES}{shapes}")).unwrap();
  shapes.validate(&parse_turtle(&format!("{PREFIXES}{data}")).unwrap()).unwrap()
}

/// `(focus, component, value)` local names, sorted.
fn results(shapes: &str, data: &str) -> Vec<(String, String, String)> {
  let local = |s: String| s.rsplit(['/', '#']).next().unwrap_or("").trim_end_matches('>').to_owned();
  let mut v: Vec<_> = run(shapes, data)
    .results
    .into_iter()
    .map(|r| {
      (
        local(r.focus_node.to_string()),
        local(r.source_constraint_component.to_string()).replace("ConstraintComponent", ""),
        r.value.map_or("-".into(), |t| t.to_string()),
      )
    })
    .collect();
  v.sort();
  v
}

fn failing(shapes: &str, data: &str) -> Vec<String> {
  results(shapes, data).into_iter().map(|(f, c, _)| format!("{f}:{c}")).collect()
}

/// Property shape on `ex:p` targeting `ex:a` and `ex:b`, with `constraint`.
fn prop(constraint: &str) -> String {
  format!("ex:S sh:targetNode ex:a, ex:b ; sh:property [ sh:path ex:p ; {constraint} ] .")
}

#[test]
fn value_type_components() {
  let data = "ex:a ex:p ex:x . ex:x a ex:Sub . ex:Sub rdfs:subClassOf ex:C . ex:b ex:p \"lit\" .";
  assert_eq!(failing(&prop("sh:class ex:C"), data), ["b:Class"]);
  let data = r#"ex:a ex:p "1"^^xsd:integer . ex:b ex:p "abc"^^xsd:integer, "x"@en ."#;
  assert_eq!(failing(&prop("sh:datatype xsd:integer"), data), ["b:Datatype", "b:Datatype"]);
  assert_eq!(failing(&prop("sh:datatype xsd:string"), r#"ex:a ex:p "s" . ex:b ex:p "s"@en ."#), ["b:Datatype"]);
  assert_eq!(failing(&prop("sh:nodeKind sh:IRI"), r#"ex:a ex:p ex:x . ex:b ex:p [] ."#), ["b:NodeKind"]);
}

#[test]
fn cardinality_counts_distinct_values() {
  // Two paths reach ex:x, but the value set has one member.
  let shapes = "ex:S sh:targetNode ex:a ; sh:property [ sh:path [ sh:alternativePath ( ex:p ex:q ) ] ; sh:minCount 2 ] .";
  assert_eq!(failing(shapes, "ex:a ex:p ex:x ; ex:q ex:x ."), ["a:MinCount"]);
  assert_eq!(failing(&prop("sh:maxCount 1"), "ex:a ex:p ex:x . ex:b ex:p ex:x, ex:y ."), ["b:MaxCount"]);
}

#[test]
fn value_range_compares_by_value() {
  let data = r#"ex:a ex:p "0.5"^^xsd:decimal, "1"^^xsd:integer . ex:b ex:p "1.5e0"^^xsd:double, "x" ."#;
  let r = failing(&prop("sh:minInclusive 0 ; sh:maxInclusive 1"), data);
  // 1.5 is out of range; the string is incomparable, which is a violation.
  assert_eq!(r, ["b:MaxInclusive", "b:MaxInclusive", "b:MinInclusive"]);
  let data = r#"ex:a ex:p "2024-01-02"^^xsd:date . ex:b ex:p "2023-12-31"^^xsd:date ."#;
  assert_eq!(failing(&prop(r#"sh:minExclusive "2024-01-01"^^xsd:date"#), data), ["b:MinExclusive"]);
  let data = r#"ex:a ex:p 3 . ex:b ex:p 5 ."#;
  assert_eq!(failing(&prop("sh:maxExclusive 5"), data), ["b:MaxExclusive"]);
}

#[test]
fn string_components() {
  let data = r#"ex:a ex:p "abc" . ex:b ex:p "a" ."#;
  assert_eq!(failing(&prop("sh:minLength 2"), data), ["b:MinLength"]);
  assert_eq!(failing(&prop("sh:maxLength 2"), data), ["a:MaxLength"]);
  assert_eq!(failing(&prop(r#"sh:pattern "^AB" ; sh:flags "i""#), data), ["b:Pattern"]);
  let data = r#"ex:a ex:p "x"@en-GB . ex:b ex:p "x"@de ."#;
  assert_eq!(failing(&prop(r#"sh:languageIn ( "en" )"#), data), ["b:LanguageIn"]);
  let data = r#"ex:a ex:p "x"@en, "y"@fr . ex:b ex:p "x"@en, "y"@EN ."#;
  assert_eq!(failing(&prop("sh:uniqueLang true"), data), ["b:UniqueLang"]);
}

#[test]
fn property_pair_components() {
  let data = "ex:a ex:p ex:x ; ex:q ex:x . ex:b ex:p ex:x ; ex:q ex:y .";
  assert_eq!(failing(&prop("sh:equals ex:q"), data), ["b:Equals", "b:Equals"]);
  assert_eq!(failing(&prop("sh:disjoint ex:q"), data), ["a:Disjoint"]);
  let data = "ex:a ex:p 1 ; ex:q 2 . ex:b ex:p 2 ; ex:q 2 .";
  assert_eq!(failing(&prop("sh:lessThan ex:q"), data), ["b:LessThan"]);
  assert_eq!(failing(&prop("sh:lessThanOrEquals ex:q"), data), Vec::<String>::new());
}

#[test]
fn logical_components() {
  let shapes = "ex:Int sh:datatype xsd:integer . ex:Pos sh:minExclusive 0 .";
  let data = "ex:a ex:p 1 . ex:b ex:p -1 .";
  assert_eq!(failing(&format!("{shapes} {}", prop("sh:not ex:Pos")), data), ["a:Not"]);
  assert_eq!(failing(&format!("{shapes} {}", prop("sh:and ( ex:Int ex:Pos )")), data), ["b:And"]);
  assert_eq!(failing(&format!("{shapes} {}", prop("sh:or ( ex:Pos )")), data), ["b:Or"]);
  // a conforms to both shapes, b to exactly one.
  assert_eq!(failing(&format!("{shapes} {}", prop("sh:xone ( ex:Int ex:Pos )")), data), ["a:Xone"]);
}

#[test]
fn shape_based_components_apply_to_value_nodes() {
  let shapes = format!("ex:Named sh:property [ sh:path ex:name ; sh:minCount 1 ] . {}", prop("sh:node ex:Named"));
  let data = r#"ex:a ex:p ex:x . ex:x ex:name "x" . ex:b ex:p ex:y ."#;
  assert_eq!(failing(&shapes, data), ["b:Node"]);
  // A nested sh:property reports against the value node.
  let shapes = prop("sh:property [ sh:path ex:name ; sh:minCount 1 ]");
  assert_eq!(failing(&shapes, data), ["y:MinCount"]);
  let shapes = "ex:S sh:targetNode ex:a ; sh:property [ sh:path ex:p ; sh:qualifiedValueShape [ sh:class ex:C ] ; sh:qualifiedMinCount 2 ; sh:qualifiedMaxCount 2 ] .";
  assert_eq!(failing(shapes, "ex:a ex:p ex:x . ex:x a ex:C ."), ["a:QualifiedMinCount"]);
}

#[test]
fn qualified_value_shapes_disjoint_uses_siblings() {
  let shapes = "ex:S sh:targetNode ex:a ;
    sh:property [ sh:path ex:p ; sh:qualifiedValueShape [ sh:class ex:Hand ] ; sh:qualifiedMinCount 1 ; sh:qualifiedValueShapesDisjoint true ] ;
    sh:property [ sh:path ex:p ; sh:qualifiedValueShape [ sh:class ex:Left ] ; sh:qualifiedMinCount 1 ; sh:qualifiedValueShapesDisjoint true ] .";
  // The only hand is also a left hand, so it counts for neither shape.
  assert_eq!(failing(shapes, "ex:a ex:p ex:h . ex:h a ex:Hand, ex:Left ."), ["a:QualifiedMinCount", "a:QualifiedMinCount"]);
}

#[test]
fn other_components() {
  let shapes = "ex:S sh:targetNode ex:a, ex:b ; sh:closed true ; sh:ignoredProperties ( rdf:type ) ;
    sh:property [ sh:path ex:p ] .";
  let r = results(shapes, "ex:a a ex:T ; ex:p 1 . ex:b ex:p 1 ; ex:q 2 .");
  assert_eq!(r, [("b".into(), "Closed".into(), "\"2\"^^<http://www.w3.org/2001/XMLSchema#integer>".into())]);
  // rdf:type is not exempt unless listed.
  let shapes = "ex:S sh:targetNode ex:a ; sh:closed true .";
  assert_eq!(failing(shapes, "ex:a a ex:T ."), ["a:Closed"]);
  assert_eq!(failing(&prop("sh:hasValue ex:x"), "ex:a ex:p ex:x . ex:b ex:p ex:y ."), ["b:HasValue"]);
}

#[test]
fn identity_components_do_not_normalise_literals() {
  let data = r#"ex:a ex:p "1"^^xsd:integer . ex:b ex:p "01"^^xsd:integer ."#;
  assert_eq!(failing(&prop("sh:in ( 1 )"), data), ["b:In"]);
  assert_eq!(failing(&prop("sh:hasValue 1"), data), ["b:HasValue"]);
}

#[test]
fn targets() {
  let shapes = "ex:S sh:targetClass ex:C ; sh:nodeKind sh:BlankNode .
    ex:T sh:targetSubjectsOf ex:p ; sh:nodeKind sh:BlankNode .
    ex:U sh:targetObjectsOf ex:p ; sh:nodeKind sh:BlankNode .";
  // Subclass cycle must not loop.
  let data = "ex:D rdfs:subClassOf ex:C . ex:C rdfs:subClassOf ex:D . ex:x a ex:D . ex:s ex:p ex:o .";
  assert_eq!(failing(shapes, data), ["o:NodeKind", "s:NodeKind", "x:NodeKind"]);
  // Implicit class target: a shape that is also an rdfs:Class.
  let shapes = "ex:C a rdfs:Class ; sh:nodeKind sh:BlankNode .";
  assert_eq!(failing(shapes, "ex:x a ex:C ."), ["x:NodeKind"]);
}

#[test]
fn recursive_shapes_terminate() {
  let shapes = "ex:List sh:targetNode ex:n1 ; sh:property [ sh:path ex:next ; sh:node ex:List ] ;
    sh:property [ sh:path ex:label ; sh:minCount 1 ] .";
  let data = r#"ex:n1 ex:next ex:n2 ; ex:label "1" . ex:n2 ex:next ex:n1 ; ex:label "2" ."#;
  assert!(run(shapes, data).conforms);
  let data = r#"ex:n1 ex:next ex:n2 ; ex:label "1" . ex:n2 ex:next ex:n1 ."#;
  assert_eq!(failing(shapes, data), ["n1:Node"]);
}

fn list_data(n: usize, labelled: bool) -> String {
  let mut d = String::new();
  for i in 0..n {
    if i + 1 < n {
      d.push_str(&format!("ex:n{i} ex:next ex:n{} .\n", i + 1));
    }
    if labelled {
      d.push_str(&format!("ex:n{i} ex:label \"x\" .\n"));
    }
  }
  d
}

const LIST_SHAPE: &str = "ex:List sh:targetNode ex:n0 ; sh:property [ sh:path ex:next ; sh:node ex:List ] .";

/// A `sh:node` chain over a 10k-node list fails with "nesting too deep" on a
/// 2 MiB thread instead of overflowing the stack (or silently conforming).
#[test]
fn nest_node_chain_10k_errs() {
  let data = list_data(10_000, false);
  let r = std::thread::Builder::new()
    .stack_size(2 << 20)
    .spawn(move || {
      let shapes = ShapesGraph::from_turtle(&format!("{PREFIXES}{LIST_SHAPE}")).unwrap();
      shapes.validate(&parse_turtle(&format!("{PREFIXES}{data}")).unwrap()).map(|r| r.conforms).map_err(|e| e.to_string())
    })
    .unwrap()
    .join()
    .unwrap();
  let e = r.unwrap_err();
  assert!(e.contains("nesting too deep (max 256)"), "{e}");
}

#[test]
fn nest_node_chain_50_conforms() {
  let shapes = format!("{LIST_SHAPE}\nex:List sh:property [ sh:path ex:label ; sh:minCount 1 ] .");
  assert!(run(&shapes, &list_data(50, true)).conforms);
  // The last node lacks its label: one result, on the target.
  let data = list_data(50, true).replace("ex:n49 ex:label \"x\" .\n", "");
  assert_eq!(failing(&shapes, &data), ["n0:Node"]);
}

#[test]
fn deactivated_severity_and_message() {
  let shapes = r#"ex:S sh:targetNode ex:a ; sh:property [ sh:path ex:p ; sh:minCount 1 ; sh:severity sh:Warning ; sh:message "need p" ] .
    ex:D sh:targetNode ex:a ; sh:deactivated true ; sh:minCount 5 ."#;
  let report = run(shapes, "ex:a ex:q 1 .");
  assert!(!report.conforms);
  assert_eq!(report.results.len(), 1);
  let r = &report.results[0];
  assert_eq!(r.result_severity.as_str(), "http://www.w3.org/ns/shacl#Warning");
  assert_eq!(r.message.as_deref(), Some("need p"));
  assert_eq!(r.result_path.as_ref().map(|p| p.to_string()).as_deref(), Some("<http://ex/p>"));
}

#[test]
fn default_message_names_the_constraint() {
  let report = run(&prop("sh:minCount 1"), "ex:a ex:p 1 .");
  assert_eq!(report.results[0].message.as_deref(), Some("Fewer than 1 values"));
}

#[test]
fn sh_message_languages_kept() {
  let report = run(&prop(r#"sh:minCount 1 ; sh:message "Nom requis"@fr, "Name required"@en"#), "ex:a ex:q 1 .");
  let mut m = report.results[0].messages.clone();
  m.sort();
  assert_eq!(m, [(Some("en".into()), "Name required".into()), (Some("fr".into()), "Nom requis".into())]);
  // No sh:message: `messages` empty although `message` holds the default.
  let r = &run(&prop("sh:minCount 1"), "ex:a ex:q 1 .").results[0];
  assert!(r.messages.is_empty());
  assert_eq!(r.message.as_deref(), Some("Fewer than 1 values"));
}

#[test]
fn only_unknown_custom_targets_are_reported_as_unsupported() {
  // A SPARQL target is supported; a node of an unknown target type is not.
  let shapes = ShapesGraph::from_turtle(&format!(
    "{PREFIXES} ex:S sh:targetNode ex:a ; sh:target [ a ex:T ] ;
       sh:target [ a sh:SPARQLTarget ; sh:select \"SELECT ?this WHERE {{ ?this ?p ?o }}\" ] ;
       sh:sparql [ sh:select \"SELECT $this WHERE {{}}\" ] ."
  ))
  .unwrap();
  assert_eq!(shapes.warnings().len(), 1);
  assert!(shapes.warnings()[0].contains("shacl#target"));
  assert!(shapes.warnings()[0].contains("neither a sh:SPARQLTarget"));
}

#[test]
fn ill_formed_shapes_are_errors() {
  assert!(ShapesGraph::from_turtle(&format!("{PREFIXES} ex:S sh:minCount \"x\" .")).is_err());
  assert!(ShapesGraph::from_turtle(&format!("{PREFIXES} ex:S sh:pattern \"(\" .")).is_err());
}

#[test]
fn report_graph_round_trips_the_standard_vocabulary() {
  let report = run(&prop("sh:minCount 1"), "ex:a ex:p 1 .");
  let g = report.to_graph();
  let sh = |l: &str| oxrdf::NamedNode::new(format!("http://www.w3.org/ns/shacl#{l}")).unwrap();
  assert_eq!(g.triples_for_predicate(&sh("result")).count(), 1);
  assert_eq!(g.triples_for_predicate(&sh("focusNode")).next().unwrap().object.to_string(), "<http://ex/b>");
  let conforms = g.triples_for_predicate(&sh("conforms")).next().unwrap().object.to_string();
  assert_eq!(conforms, "\"false\"^^<http://www.w3.org/2001/XMLSchema#boolean>");
}

#[test]
fn messages_describe_nested_shapes() {
  let msgs = |shapes: &str, data: &str| {
    let mut m: Vec<String> = run(shapes, data).results.into_iter().filter_map(|r| r.message).collect();
    m.sort();
    m
  };
  // Nested or under not, datatype and node kind read as names; no `_:` ids.
  let shapes = r#"ex:S sh:targetNode ex:a ;
    sh:property [ sh:path ex:p ; sh:not [ sh:or ( [ sh:class ex:A ] [ sh:datatype xsd:string ] ) ] ] ;
    sh:property [ sh:path ex:q ; sh:or ( [ sh:nodeKind sh:Literal ] [ sh:in ( ex:x ex:y ) ] ) ] ."#;
  let data = r#"ex:a ex:p ex:b ; ex:q ex:z . ex:b a ex:A ."#;
  assert_eq!(
    msgs(shapes, data),
    ["Value is A or string, which it must not", "Value is not Literal or one of x, y"]
      .map(String::from)
  );
  // A self-referencing shape stays finite and falls back to its name.
  let shapes = r#"ex:S sh:targetNode ex:a ; sh:property [ sh:path ex:p ; sh:not ex:R ] .
    ex:R sh:node ex:R ."#;
  assert_eq!(msgs(shapes, "ex:a ex:p ex:b ."), ["Value is R, which it must not"]);
}
