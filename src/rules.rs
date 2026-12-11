//! SHACL-AF rules (`sh:rule` / `sh:SPARQLRule`), run to fixpoint before
//! validation.
//!
//! Strata come from retox's stratifier: each rule becomes a proxy retox
//! `Rule` whose conditions are the triples its `CONSTRUCT` reads (strict
//! reads wrapped in `log:notIncludes`) and whose conclusions are its
//! template. A rule negating on P thus runs after every rule writing P, and
//! a cycle through a negation is `ShaclError::Unstratifiable`. The proxies
//! carry the CONSTRUCT's top-level BGP atoms and its template with real
//! variables, so retox's echo check (`head_already_premise`, L1 only: no
//! schema here) drops harmless edges, as for dolfin rules.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use oxrdf::vocab::{rdf, rdfs};
use oxrdf::{Graph, GraphNameRef, NamedNode, NamedOrBlankNode, NamedOrBlankNodeRef, Term, TermRef, Triple, Variable};
use rdfs_hierarchy::SubsumptionIndex;
use retox::EngineError;
use retox::{Condition, PatternTerm, TriplePattern};
use retox::{Schema, stratify};
use spargebra::Query;
use spargebra::algebra::GraphPattern;
use spargebra::term::{NamedNodePattern, TermPattern};

use crate::ShaclError;
use crate::shapes::{ShapesGraph, Target};
use crate::sparql::{self, Engine, ParsedQuery, Reads, Sparql, SparqlFunction, wildcard};
use crate::validate::Validator;
use crate::vocab as sh;

/// One active `sh:SPARQLRule` of a shape.
#[derive(Debug)]
pub(crate) struct Rule {
  node: Term,
  /// Index of the owning shape (its targets give the focus nodes).
  shape: usize,
  order: f64,
  conditions: Vec<Term>,
  /// The CONSTRUCT run as a SELECT of `$this` and the template variables.
  /// spargebra parses the WHERE of a CONSTRUCT as `Project []`, which hides
  /// the pre-bound `$this` from `EXISTS`; this replaces that projection.
  select: ParsedQuery,
  template: Vec<spargebra::term::TriplePattern>,
  /// Top-level positive BGP triples of the WHERE (`sparql::premises`);
  /// stratification only (P_i of the harmless-cycle check).
  premises: Vec<spargebra::term::TriplePattern>,
}

/// Read the active rules of shape `shape` (node `s`).
pub(crate) fn parse(
  g: &Graph,
  s: NamedOrBlankNodeRef<'_>,
  shape: usize,
  out: &mut Vec<Rule>,
) -> Result<(), ShaclError> {
  for r in g.objects_for_subject_predicate(s, sh::RULE) {
    let err = |reason: String| ShaclError::Sparql { node: r.to_string(), reason };
    let Some(rs) = crate::path::as_subject(r) else { return Err(err("a rule cannot be a literal".into())) };
    if g
      .object_for_subject_predicate(rs, sh::DEACTIVATED)
      .is_some_and(|o| matches!(o, TermRef::Literal(l) if l.value() == "true"))
    {
      continue;
    }
    let Some(TermRef::Literal(text)) = g.object_for_subject_predicate(rs, sh::CONSTRUCT) else {
      return Err(err("only sh:SPARQLRule with a sh:construct string is supported".into()));
    };
    let ParsedQuery { query, reads } = sparql::parse(g, rs, text.value()).map_err(err)?;
    let Query::Construct { template, dataset, pattern, base_iri } = query else {
      return Err(err("sh:construct must be a CONSTRUCT query".into()));
    };
    // A blank node in the head is fresh per solution: no fixpoint, ever.
    if template
      .iter()
      .any(|t| matches!(t.subject, TermPattern::BlankNode(_)) || matches!(t.object, TermPattern::BlankNode(_)))
    {
      return Err(err("the CONSTRUCT template must not contain blank nodes (they never reach a fixpoint)".into()));
    }
    let order = match g.object_for_subject_predicate(rs, sh::ORDER) {
      Some(TermRef::Literal(l)) => l.value().parse::<f64>().map_err(|_| err(format!("bad sh:order {l}")))?,
      _ => 0.0,
    };
    let conditions = g.objects_for_subject_predicate(rs, sh::CONDITION).map(TermRef::into_owned).collect();
    let mut variables = vec![sparql::this_var()];
    for t in &template {
      let pred = match &t.predicate {
        NamedNodePattern::Variable(v) => Some(v),
        NamedNodePattern::NamedNode(_) => None,
      };
      for v in [term_var(&t.subject), pred, term_var(&t.object)].into_iter().flatten() {
        if !variables.contains(v) {
          variables.push(v.clone());
        }
      }
    }
    let inner = match pattern {
      GraphPattern::Project { inner, .. } => inner,
      other => Box::new(other),
    };
    let premises = sparql::premises(&inner);
    let query = Query::Select { dataset, pattern: GraphPattern::Project { inner, variables }, base_iri };
    let select = ParsedQuery { query, reads };
    out.push(Rule { node: r.into_owned(), shape, order, conditions, select, template, premises });
  }
  Ok(())
}

fn term_var(t: &TermPattern) -> Option<&Variable> {
  match t {
    TermPattern::Variable(v) => Some(v),
    _ => None,
  }
}

/// Template triples for one solution; a triple with an unbound or ill-placed
/// term is skipped (CONSTRUCT semantics).
fn instantiate(template: &[spargebra::term::TriplePattern], row: &spareval::QuerySolution, out: &mut Vec<Triple>) {
  let term = |t: &TermPattern| match t {
    TermPattern::NamedNode(n) => Some(n.clone().into()),
    TermPattern::Literal(l) => Some(l.clone().into()),
    TermPattern::Variable(v) => row.get(v).cloned(),
    _ => None,
  };
  for t in template {
    let subject = match term(&t.subject) {
      Some(Term::NamedNode(n)) => NamedOrBlankNode::from(n),
      Some(Term::BlankNode(b)) => b.into(),
      _ => continue,
    };
    let predicate = match &t.predicate {
      NamedNodePattern::NamedNode(n) => n.clone(),
      NamedNodePattern::Variable(v) => match row.get(v) {
        Some(Term::NamedNode(n)) => n.clone(),
        _ => continue,
      },
    };
    let Some(object) = term(&t.object) else { continue };
    out.push(Triple::new(subject, predicate, object));
  }
}

/// Rule indices grouped by stratum, each stratum sorted by `sh:order`.
pub(crate) fn strata(shapes: &ShapesGraph) -> Result<Vec<Vec<usize>>, ShaclError> {
  let rules = &shapes.rules;
  if rules.is_empty() {
    return Ok(Vec::new());
  }
  let mut proxies = Vec::with_capacity(rules.len());
  let mut by_name = HashMap::new();
  for (i, rule) in rules.iter().enumerate() {
    let conditions = proxy_conditions(shapes, rule);
    let name = format!("{} (sh:rule {})", shapes.shapes[rule.shape].id, rule.node);
    let name = if by_name.contains_key(&name) { format!("{name} #{i}") } else { name };
    by_name.insert(name.clone(), i);
    proxies.push(retox::Rule::new(name, conditions, rule.template.iter().map(sparql::to_atom).collect()));
  }
  // Keys only: SPARQL patterns match terms, not the subclass closure.
  let mut classes = SubsumptionIndex::new("subClassOf");
  classes.rebuild();
  let mut props = SubsumptionIndex::new("subPropertyOf");
  props.rebuild();
  let strata = stratify(&proxies, &Schema::default(), &classes, &props)?;
  Ok(
    strata
      .strata
      .iter()
      .map(|s| {
        let mut ids: Vec<usize> = s.iter().map(|r| by_name[&r.name]).collect();
        ids.sort_by(|&a, &b| rules[a].order.total_cmp(&rules[b].order).then(a.cmp(&b)));
        ids
      })
      .filter(|s| !s.is_empty())
      .collect(),
  )
}

/// The proxy conditions of `rule`, for [`strata`] only (`run` keeps
/// [`rule_reads`]). Premises become real atoms; the other non-strict reads
/// keep their keys with subject `_`; strict reads are `log:notIncludes`.
///
/// No atom contains `_`, and every non-premise read has subject `_`. So
/// retox takes those reads as writer premises but `entailed` never matches
/// them (it needs the same subject), and as reader atoms they bind only `_`,
/// leaving the reader's heads unbound: their edges stay. This holds only
/// because `Schema::default()` is empty: with ranges, `entailed` also
/// matches `p.object == atom.subject`. Wiring schema in (L2) must re-check
/// this or stop forcing the subject to `_`.
fn proxy_conditions(shapes: &ShapesGraph, rule: &Rule) -> Vec<Condition> {
  let mut reads = rule_reads(shapes, rule);
  let mut out = Vec::new();
  for p in &rule.premises {
    // Its wildcard copy would stay a fed non-echo read and keep the edge.
    let copy = (sparql::to_retox(p), false);
    if let Some(k) = reads.iter().position(|r| *r == copy) {
      reads.remove(k);
    }
    out.push(Condition::Pattern(sparql::to_atom(p)));
  }
  out.extend(reads.into_iter().map(|(t, strict)| match strict {
    false => Condition::Pattern(TriplePattern::new(wildcard(), t.predicate, t.object)),
    true => Condition::NotIncludes { formula: vec![Condition::Pattern(t)] },
  }));
  out
}

/// Every triple pattern rule `rule` reads: its shape's targets, a wildcard for
/// `sh:condition`, its CONSTRUCT body, and the functions it calls. `true` =
/// strict. Used to stratify and to skip rules whose inputs did not change.
fn rule_reads(shapes: &ShapesGraph, rule: &Rule) -> Vec<(TriplePattern, bool)> {
  let mut reads = Vec::new();
  for t in &shapes.shapes[rule.shape].targets {
    match t {
      Target::Node(_) => {}
      Target::Class(c) => {
        reads.push((TriplePattern::new(wildcard(), type_term(), PatternTerm::Concrete(c.clone())), false));
        reads.push((
          TriplePattern::new(wildcard(), PatternTerm::Concrete(rdfs::SUB_CLASS_OF.into_owned().into()), wildcard()),
          false,
        ));
      }
      Target::SubjectsOf(p) | Target::ObjectsOf(p) => {
        reads.push((TriplePattern::new(wildcard(), PatternTerm::Concrete(p.clone().into()), wildcard()), false))
      }
      Target::Sparql(t) => {
        reads.extend(t.select.reads.triples.iter().cloned());
        function_reads(&shapes.functions, &t.select.reads, &mut HashSet::new(), &mut reads);
      }
    }
  }
  // ponytail: sh:condition shapes read anything, non-strictly; a
  // non-monotone condition (sh:maxCount, sh:not) is re-checked each round
  // but not stratified.
  if !rule.conditions.is_empty() {
    reads.push((TriplePattern::new(wildcard(), wildcard(), wildcard()), false));
  }
  reads.extend(rule.select.reads.triples.iter().cloned());
  function_reads(&shapes.functions, &rule.select.reads, &mut HashSet::new(), &mut reads);
  reads
}

/// Bodies of the functions `reads` calls, transitively; always strict (a
/// function's value can change, not only appear, as data grows).
fn function_reads(
  functions: &HashMap<NamedNode, SparqlFunction>,
  reads: &Reads,
  seen: &mut HashSet<NamedNode>,
  out: &mut Vec<(TriplePattern, bool)>,
) {
  for iri in &reads.calls {
    if let Some(f) = functions.get(iri)
      && seen.insert(iri.clone())
    {
      out.extend(f.body.reads.triples.iter().map(|(t, _)| (t.clone(), true)));
      function_reads(functions, &f.body.reads, seen, out);
    }
  }
}

/// Run every stratum to fixpoint over `graph`, adding inferred triples to both
/// `graph` and the engine's dataset.
pub(crate) fn run(shapes: &ShapesGraph, graph: &mut Graph, engine: &mut Arc<Engine>) -> Result<(), ShaclError> {
  let reads: Vec<Vec<TriplePattern>> = shapes
    .rules
    .iter()
    .map(|r| {
      let mut reads: Vec<_> = rule_reads(shapes, r).into_iter().map(|(p, _)| p).collect();
      // Any class: a new `x a Sub` with `Sub ⊑ C` (data subClassOf) makes x a
      // C-target. Only for skipping: stratifying on it would make every
      // class-targeted negation that writes a type a negative cycle.
      if shapes.shapes[r.shape].targets.iter().any(|t| matches!(t, Target::Class(_))) {
        reads.push(TriplePattern::new(wildcard(), type_term(), wildcard()));
      }
      reads
    })
    .collect();
  // Every triple actually inserted, across all strata: earlier strata's
  // output is new input for later ones.
  let mut added: Vec<Triple> = Vec::new();
  // Per rule: length of `added` when its last pass started; None = never ran.
  let mut last_seen: Vec<Option<usize>> = vec![None; shapes.rules.len()];
  let mut rounds = 0;
  for stratum in &shapes.strata {
    loop {
      rounds += 1;
      if rounds > shapes.max_rounds {
        return Err(EngineError::NoFixpoint { rounds: shapes.max_rounds }.into());
      }
      let mut changed = false;
      for &i in stratum {
        // A rule's output depends only on triples matching its reads, and the
        // graph only grows: no new matching triple means the same solutions,
        // so nothing new to insert. Nondeterministic built-ins read `(_ _ _)`,
        // so they are never skipped. Skipping changes only the work done.
        // ponytail: linear scan of the log; index by predicate if rule sets
        // with many reads get slow.
        if let Some(from) = last_seen[i]
          && !added[from..].iter().any(|t| reads[i].iter().any(|p| may_match(p, t)))
        {
          continue;
        }
        // Mark at pass start, i.e. before this rule's own insertions (the
        // evaluation inserts nothing): next round it sees its own output, so
        // recursive rules still reach fixpoint. Inserts by later rules this
        // round land after the mark too, and are seen next round.
        last_seen[i] = Some(added.len());
        record_pass(i);
        let rule = &shapes.rules[i];
        let new = {
          // ponytail: rebuilds the subclass index per rule pass so targets see
          // inferred types; make it incremental if rule sets get large.
          let mut v = Validator::new(shapes, graph, Some(engine));
          let shape = &shapes.shapes[rule.shape];
          let mut new = Vec::new();
          for focus in v.focus_nodes(shape) {
            if !rule.conditions.iter().all(|c| v.conforms(&focus, c)) {
              continue;
            }
            let sparql: &Sparql = v.sparql.as_ref().expect("engine given");
            let rows = sparql
              .select(&rule.select.query, &focus)
              .map_err(|reason| ShaclError::Sparql { node: rule.node.to_string(), reason })?;
            for row in &rows {
              instantiate(&rule.template, row, &mut new);
            }
          }
          if let Some(e) = v.error.take() {
            return Err(e);
          }
          new
        };
        let engine = Arc::get_mut(engine).expect("no evaluator outlives a rule pass");
        for t in new {
          if graph.insert(&t) {
            engine.data.insert(t.as_ref().in_graph(GraphNameRef::DefaultGraph));
            changed = true;
            added.push(t);
          }
        }
      }
      if !changed {
        break;
      }
    }
  }
  Ok(())
}

fn type_term() -> PatternTerm {
  PatternTerm::Concrete(rdf::TYPE.into_owned().into())
}

/// Whether `t` may match `p`. Every variable is a wildcard: all reads share
/// the name `_`, so retox's binding `TriplePattern::matches` would wrongly
/// demand subject == object.
fn may_match(p: &TriplePattern, t: &Triple) -> bool {
  let eq = |pt: &PatternTerm, x: TermRef<'_>| match pt {
    PatternTerm::Variable(_) => true,
    PatternTerm::Concrete(c) => c.as_ref() == x,
  };
  eq(&p.subject, TermRef::from(t.subject.as_ref()))
    && eq(&p.predicate, TermRef::from(t.predicate.as_ref()))
    && eq(&p.object, t.object.as_ref())
}

#[cfg(test)]
thread_local! { static PASSES: std::cell::RefCell<Vec<usize>> = const { std::cell::RefCell::new(Vec::new()) }; }
#[cfg(test)]
fn record_pass(i: usize) {
  PASSES.with(|p| p.borrow_mut().push(i));
}
#[cfg(not(test))]
#[inline(always)]
fn record_pass(_: usize) {}

#[cfg(test)]
mod tests {
  use super::*;

  const SHAPES: &str = "@prefix sh: <http://www.w3.org/ns/shacl#> .
@prefix ex: <http://ex/> .
ex:R1 sh:targetSubjectsOf ex:seed ; sh:rule [ a sh:SPARQLRule ;
  sh:construct \"PREFIX ex: <http://ex/> CONSTRUCT { $this ex:p ex:o } WHERE { }\" ] .
ex:R2 sh:targetSubjectsOf ex:other ; sh:rule [ a sh:SPARQLRule ;
  sh:construct \"PREFIX ex: <http://ex/> CONSTRUCT { $this ex:q ex:o } WHERE { }\" ] .
";
  const DATA: &str = "@prefix ex: <http://ex/> .\nex:x ex:seed 1 .\nex:y ex:other 1 .\n";

  /// Index of the rule owned by shape `ex:{name}`.
  fn idx(s: &ShapesGraph, name: &str) -> usize {
    let iri = Term::from(NamedNode::new_unchecked(format!("http://ex/{name}")));
    s.rules.iter().position(|r| s.shapes[r.shape].id == iri).unwrap()
  }

  #[test]
  fn untouched_rule_is_not_rerun() {
    let s = ShapesGraph::from_turtle(SHAPES).unwrap();
    let (r1, r2) = (idx(&s, "R1"), idx(&s, "R2"));
    assert_eq!(s.strata.len(), 1, "both rules share one stratum");
    assert!(s.strata[0].contains(&r1) && s.strata[0].contains(&r2));
    PASSES.with(|p| p.borrow_mut().clear());
    s.validate(&crate::parse_turtle(DATA).unwrap()).unwrap();
    let passes = PASSES.with(|p| p.borrow().clone());
    // Round 1 runs both in stratum order. Round 2 skips both: ex:p / ex:q
    // match neither (_ seed _) nor (_ other _). The old code gave 4 passes.
    assert_eq!(passes, s.strata[0]);
  }

  #[test]
  fn premises_are_top_level_bgp_only() {
    let s = ShapesGraph::from_turtle(
      "@prefix sh: <http://www.w3.org/ns/shacl#> .
ex:R sh:targetNode ex:R ; sh:rule [ a sh:SPARQLRule ; sh:construct \"\"\"PREFIX ex: <http://ex/>
  CONSTRUCT { ?x ex:out ?y } WHERE {
    ?x ex:a ?y . OPTIONAL { ?x ex:b ?z } { ?x ex:c ?y } UNION { ?x ex:d ?y }
    FILTER EXISTS { ?x ex:e ?y } MINUS { ?x ex:f ?y } ?x ?p ?y . ?x ex:g/ex:h ?y .
    { SELECT ?x (COUNT(?w) AS ?n) WHERE { ?x ex:i ?w } GROUP BY ?x } }\"\"\" ] .
"
      .replace("ex:R", "<http://ex/R>")
      .as_str(),
    )
    .unwrap();
    let rule = &s.rules[0];
    let text: Vec<String> = rule.premises.iter().map(ToString::to_string).collect();
    assert_eq!(text, ["?x <http://ex/a> ?y"]);
    let var = |t: &PatternTerm| match t {
      PatternTerm::Variable(v) => v.0.clone(),
      PatternTerm::Concrete(_) => String::new(),
    };
    let atom = sparql::to_atom(&rule.premises[0]);
    assert_eq!((var(&atom.subject), var(&atom.object)), ("?x".to_owned(), "?y".to_owned()));
    // Variable predicate and triple-term object: the `?` sentinel, never `_`.
    let x = TermPattern::Variable(Variable::new_unchecked("x"));
    let inner = spargebra::term::TriplePattern {
      subject: x.clone(),
      predicate: NamedNode::new_unchecked("http://ex/a").into(),
      object: x.clone(),
    };
    let odd = spargebra::term::TriplePattern {
      subject: x,
      predicate: Variable::new_unchecked("p").into(),
      object: TermPattern::Triple(Box::new(inner)),
    };
    let odd = sparql::to_atom(&odd);
    assert_eq!((var(&odd.predicate), var(&odd.object)), ("?".to_owned(), "?".to_owned()));
  }
}
