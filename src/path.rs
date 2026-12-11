//! SHACL property paths: parsing from a shapes graph, evaluation over a data
//! graph, and serialisation back to RDF for validation reports.

use std::collections::HashSet;
use std::fmt;

use oxrdf::vocab::rdf;
use oxrdf::{BlankNode, Graph, NamedNode, NamedOrBlankNodeRef, Term, TermRef, Triple};

use crate::ShaclError;
use crate::vocab as sh;

/// A SHACL property path (SHACL 2.3.1).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Path {
  Predicate(NamedNode),
  Inverse(Box<Path>),
  Sequence(Vec<Path>),
  Alternative(Vec<Path>),
  ZeroOrMore(Box<Path>),
  OneOrMore(Box<Path>),
  ZeroOrOne(Box<Path>),
}

/// Caps for [`Path::from_graph_bounded`].
#[derive(Debug, Clone, Copy)]
pub struct PathLimits {
  /// Max nesting depth of blank path nodes.
  pub max_depth: usize,
  /// Max blank nodes reached in total. Counted on every visit, not once per
  /// node, so a DAG of shared sub-paths trips it instead of going exponential.
  pub max_visits: usize,
}

struct Budget {
  visits_left: usize,
  max_depth: usize,
}

impl Path {
  /// Parse the path rooted at `node` in `graph`.
  pub fn from_graph(graph: &Graph, node: TermRef<'_>) -> Result<Self, ShaclError> {
    parse(graph, node, &mut Vec::new(), &mut Budget { visits_left: usize::MAX, max_depth: usize::MAX })
  }

  /// Same grammar as [`Path::from_graph`], but returns
  /// [`ShaclError::PathTooComplex`] once a cap of `limits` is hit. For
  /// untrusted shapes graphs (the form deriver): unbounded, a deep path
  /// overflows the stack and a DAG of shared sub-paths parses in exponential time.
  pub fn from_graph_bounded(graph: &Graph, node: TermRef<'_>, limits: PathLimits) -> Result<Self, ShaclError> {
    parse(graph, node, &mut Vec::new(), &mut Budget { visits_left: limits.max_visits, max_depth: limits.max_depth })
  }

  /// The same path as a SPARQL property path, for `$PATH` substitution.
  /// Sequences and alternatives fold left; `parse` guarantees two members.
  pub(crate) fn to_sparql(&self) -> spargebra::algebra::PropertyPathExpression {
    use spargebra::algebra::PropertyPathExpression as P;
    let fold = |ps: &[Path], f: fn(Box<P>, Box<P>) -> P| {
      ps.iter()
        .map(Path::to_sparql)
        .reduce(|a, b| f(Box::new(a), Box::new(b)))
        .expect("parse rejects sequences and alternatives under two members")
    };
    match self {
      Path::Predicate(n) => P::NamedNode(n.clone()),
      Path::Inverse(p) => P::Reverse(Box::new(p.to_sparql())),
      Path::Sequence(ps) => fold(ps, P::Sequence),
      Path::Alternative(ps) => fold(ps, P::Alternative),
      Path::ZeroOrMore(p) => P::ZeroOrMore(Box::new(p.to_sparql())),
      Path::OneOrMore(p) => P::OneOrMore(Box::new(p.to_sparql())),
      Path::ZeroOrOne(p) => P::ZeroOrOne(Box::new(p.to_sparql())),
    }
  }

  /// Value nodes reached from `focus`, deduplicated, in discovery order.
  pub fn evaluate(&self, data: &Graph, focus: &Term) -> Vec<Term> {
    self.step(data, std::slice::from_ref(focus), false)
  }

  /// One application of the path (or its inverse) to a set of start nodes.
  fn step(&self, g: &Graph, nodes: &[Term], inverse: bool) -> Vec<Term> {
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    match self {
      Path::Predicate(p) => {
        for n in nodes {
          if inverse {
            for s in g.subjects_for_predicate_object(p, n) {
              add(&mut seen, &mut out, s.into());
            }
          } else if let Some(s) = as_subject(n.as_ref()) {
            for o in g.objects_for_subject_predicate(s, p) {
              add(&mut seen, &mut out, o.into_owned());
            }
          }
        }
      }
      Path::Inverse(p) => return p.step(g, nodes, !inverse),
      Path::Sequence(parts) => {
        let mut current = nodes.to_vec();
        let ordered: Box<dyn Iterator<Item = &Path>> =
          if inverse { Box::new(parts.iter().rev()) } else { Box::new(parts.iter()) };
        for part in ordered {
          current = part.step(g, &current, inverse);
        }
        return current;
      }
      Path::Alternative(alts) => {
        for t in alts.iter().flat_map(|alt| alt.step(g, nodes, inverse)) {
          add(&mut seen, &mut out, t);
        }
      }
      Path::ZeroOrOne(p) => {
        for t in nodes.iter().cloned().chain(p.step(g, nodes, inverse)) {
          add(&mut seen, &mut out, t);
        }
      }
      Path::ZeroOrMore(p) | Path::OneOrMore(p) => {
        let mut frontier =
          if matches!(self, Path::ZeroOrMore(_)) { nodes.to_vec() } else { p.step(g, nodes, inverse) };
        // Breadth-first closure; `seen` makes it terminate on data cycles.
        while !frontier.is_empty() {
          let fresh: Vec<Term> = frontier.into_iter().filter(|t| seen.insert(t.clone())).collect();
          out.extend(fresh.iter().cloned());
          frontier = p.step(g, &fresh, inverse);
        }
      }
    }
    out
  }

  /// Write this path into `graph` and return the term that denotes it.
  pub fn to_graph(&self, graph: &mut Graph) -> Term {
    let (pred, inner): (_, &Path) = match self {
      Path::Predicate(p) => return p.clone().into(),
      Path::Sequence(parts) => {
        let items = parts.iter().map(|p| p.to_graph(graph)).collect::<Vec<_>>();
        return write_list(graph, items);
      }
      Path::Alternative(alts) => {
        let items = alts.iter().map(|p| p.to_graph(graph)).collect::<Vec<_>>();
        let list = write_list(graph, items);
        let node = BlankNode::default();
        graph.insert(&Triple::new(node.clone(), sh::ALTERNATIVE_PATH, list));
        return node.into();
      }
      Path::Inverse(p) => (sh::INVERSE_PATH, p),
      Path::ZeroOrMore(p) => (sh::ZERO_OR_MORE_PATH, p),
      Path::OneOrMore(p) => (sh::ONE_OR_MORE_PATH, p),
      Path::ZeroOrOne(p) => (sh::ZERO_OR_ONE_PATH, p),
    };
    let value = inner.to_graph(graph);
    let node = BlankNode::default();
    graph.insert(&Triple::new(node.clone(), pred, value));
    node.into()
  }
}

impl fmt::Display for Path {
  /// SPARQL property-path syntax.
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let join = |f: &mut fmt::Formatter<'_>, parts: &[Path], sep: &str| {
      write!(f, "(")?;
      for (i, p) in parts.iter().enumerate() {
        if i > 0 {
          write!(f, "{sep}")?;
        }
        write!(f, "{p}")?;
      }
      write!(f, ")")
    };
    match self {
      Path::Predicate(p) => write!(f, "{p}"),
      Path::Inverse(p) => write!(f, "^{p}"),
      Path::Sequence(parts) => join(f, parts, "/"),
      Path::Alternative(alts) => join(f, alts, "|"),
      Path::ZeroOrMore(p) => write!(f, "({p})*"),
      Path::OneOrMore(p) => write!(f, "({p})+"),
      Path::ZeroOrOne(p) => write!(f, "({p})?"),
    }
  }
}

fn parse(g: &Graph, node: TermRef<'_>, stack: &mut Vec<Term>, budget: &mut Budget) -> Result<Path, ShaclError> {
  let bad = |reason: &str| ShaclError::InvalidPath { node: node.to_string(), reason: reason.into() };
  let subject = match node {
    TermRef::NamedNode(n) => return Ok(Path::Predicate(n.into_owned())),
    TermRef::BlankNode(b) => NamedOrBlankNodeRef::from(b),
    _ => return Err(bad("a path must be an IRI or a blank node")),
  };
  if stack.iter().any(|t| t.as_ref() == node) {
    return Err(bad("the path refers to itself"));
  }
  // After the cycle check, so a short cycle keeps its InvalidPath error.
  if stack.len() >= budget.max_depth || budget.visits_left == 0 {
    return Err(ShaclError::PathTooComplex { node: node.to_string() });
  }
  budget.visits_left -= 1;
  stack.push(node.into_owned());
  let one = |pred| g.object_for_subject_predicate(subject, pred);
  let result = if one(rdf::FIRST).is_some() {
    let parts = read_list(g, node)?
      .iter()
      .map(|p| parse(g, p.as_ref(), stack, budget))
      .collect::<Result<Vec<_>, _>>()?;
    if parts.len() < 2 {
      return Err(bad("a sequence path needs at least two members"));
    }
    Ok(Path::Sequence(parts))
  } else if let Some(alts) = one(sh::ALTERNATIVE_PATH) {
    let alts = read_list(g, alts)?
      .iter()
      .map(|p| parse(g, p.as_ref(), stack, budget))
      .collect::<Result<Vec<_>, _>>()?;
    if alts.len() < 2 {
      return Err(bad("an alternative path needs at least two members"));
    }
    Ok(Path::Alternative(alts))
  } else if let Some(p) = one(sh::INVERSE_PATH) {
    Ok(Path::Inverse(Box::new(parse(g, p, stack, budget)?)))
  } else if let Some(p) = one(sh::ZERO_OR_MORE_PATH) {
    Ok(Path::ZeroOrMore(Box::new(parse(g, p, stack, budget)?)))
  } else if let Some(p) = one(sh::ONE_OR_MORE_PATH) {
    Ok(Path::OneOrMore(Box::new(parse(g, p, stack, budget)?)))
  } else if let Some(p) = one(sh::ZERO_OR_ONE_PATH) {
    Ok(Path::ZeroOrOne(Box::new(parse(g, p, stack, budget)?)))
  } else {
    Err(bad("not a recognised SHACL path"))
  };
  stack.pop();
  result
}

/// Read an RDF list starting at `head`.
pub(crate) fn read_list(g: &Graph, head: TermRef<'_>) -> Result<Vec<Term>, ShaclError> {
  let bad = |reason: &str| ShaclError::InvalidList { node: head.to_string(), reason: reason.into() };
  let mut items = Vec::new();
  let mut seen = HashSet::new();
  let mut cur = head;
  while cur != rdf::NIL.into() {
    let s = as_subject(cur).ok_or_else(|| bad("list node is a literal"))?;
    if !seen.insert(cur) {
      return Err(bad("cyclic list"));
    }
    let first = g.object_for_subject_predicate(s, rdf::FIRST).ok_or_else(|| bad("missing rdf:first"))?;
    items.push(first.into_owned());
    cur = g.object_for_subject_predicate(s, rdf::REST).ok_or_else(|| bad("missing rdf:rest"))?;
  }
  Ok(items)
}

fn add(seen: &mut HashSet<Term>, out: &mut Vec<Term>, t: Term) {
  if seen.insert(t.clone()) {
    out.push(t);
  }
}

fn write_list(graph: &mut Graph, items: Vec<Term>) -> Term {
  let mut rest: Term = rdf::NIL.into_owned().into();
  for item in items.into_iter().rev() {
    let node = BlankNode::default();
    graph.insert(&Triple::new(node.clone(), rdf::FIRST, item));
    graph.insert(&Triple::new(node.clone(), rdf::REST, rest));
    rest = node.into();
  }
  rest
}

pub(crate) fn as_subject(t: TermRef<'_>) -> Option<NamedOrBlankNodeRef<'_>> {
  match t {
    TermRef::NamedNode(n) => Some(n.into()),
    TermRef::BlankNode(b) => Some(b.into()),
    _ => None,
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::parse_turtle;

  fn eval(ttl: &str, path_subject: &str, focus: &str) -> Vec<String> {
    let g = parse_turtle(&format!("@prefix ex: <http://ex/> . @prefix sh: <http://www.w3.org/ns/shacl#> . {ttl}")).unwrap();
    let s = NamedNode::new(path_subject).unwrap();
    let p = g.object_for_subject_predicate(&s, sh::PATH).unwrap();
    let path = Path::from_graph(&g, p).unwrap();
    let mut v: Vec<String> =
      path.evaluate(&g, &NamedNode::new(focus).unwrap().into()).iter().map(|t| t.to_string()).collect();
    v.sort();
    v
  }

  #[test]
  fn zero_or_more_includes_focus_and_terminates_on_cycles() {
    let ttl = "ex:s sh:path [ sh:zeroOrMorePath ex:p ] . ex:a ex:p ex:b . ex:b ex:p ex:a .";
    assert_eq!(eval(ttl, "http://ex/s", "http://ex/a"), ["<http://ex/a>", "<http://ex/b>"]);
  }

  #[test]
  fn inverse_of_sequence() {
    let ttl = "ex:s sh:path [ sh:inversePath ( ex:p ex:q ) ] . ex:x ex:p ex:y . ex:y ex:q ex:z .";
    assert_eq!(eval(ttl, "http://ex/s", "http://ex/z"), ["<http://ex/x>"]);
  }

  #[test]
  fn one_or_more_excludes_focus_without_cycle() {
    let ttl = "ex:s sh:path [ sh:oneOrMorePath ex:p ] . ex:a ex:p ex:b . ex:b ex:p ex:c .";
    assert_eq!(eval(ttl, "http://ex/s", "http://ex/a"), ["<http://ex/b>", "<http://ex/c>"]);
  }

  #[test]
  fn self_referencing_path_is_an_error() {
    let g = parse_turtle("@prefix sh: <http://www.w3.org/ns/shacl#> . _:p sh:zeroOrMorePath _:p .").unwrap();
    let p = g.iter().next().unwrap().subject;
    assert!(Path::from_graph(&g, p.into()).is_err());
  }

  #[test]
  fn bounded_rejects_deep_and_shared() {
    let pre = "@prefix ex: <http://ex/> . @prefix sh: <http://www.w3.org/ns/shacl#> . \
      @prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> . ";
    let s = NamedNode::new("http://ex/s").unwrap();
    let lim = PathLimits { max_depth: 32, max_visits: 256 };
    // Deep: 40 nested inversePath.
    let mut ttl = String::from("ex:s sh:path ");
    for _ in 0..40 {
      ttl.push_str("[ sh:inversePath ");
    }
    ttl.push_str("ex:p");
    for _ in 0..40 {
      ttl.push_str(" ]");
    }
    ttl.push_str(" .");
    let g = parse_turtle(&format!("{pre}{ttl}")).unwrap();
    let p = g.object_for_subject_predicate(&s, sh::PATH).unwrap();
    assert!(matches!(Path::from_graph_bounded(&g, p, lim), Err(ShaclError::PathTooComplex { .. })));
    // The unbounded entry point still parses it.
    assert!(Path::from_graph(&g, p).is_ok());
    // Shared DAG: each level's two sequence members are the same next-level node.
    let mut ttl = String::from("ex:s sh:path _:l0 .");
    for i in 0..20 {
      ttl.push_str(&format!("_:l{i} rdf:first _:l{n} ; rdf:rest [ rdf:first _:l{n} ; rdf:rest rdf:nil ] .", n = i + 1));
    }
    ttl.push_str("_:l20 sh:inversePath ex:p .");
    let g = parse_turtle(&format!("{pre}{ttl}")).unwrap();
    let p = g.object_for_subject_predicate(&s, sh::PATH).unwrap();
    assert!(matches!(Path::from_graph_bounded(&g, p, lim), Err(ShaclError::PathTooComplex { .. })));
  }

  #[test]
  fn bounded_accepts_raft_list_path_and_keeps_cycle_error() {
    let ok = "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> . @prefix ex: <http://ex/> . \
      @prefix sh: <http://www.w3.org/ns/shacl#> . ex:s sh:path ( [ sh:zeroOrMorePath rdf:rest ] rdf:first ) .";
    let g = parse_turtle(ok).unwrap();
    let s = NamedNode::new("http://ex/s").unwrap();
    let p = g.object_for_subject_predicate(&s, sh::PATH).unwrap();
    let lim = PathLimits { max_depth: 32, max_visits: 256 };
    assert!(matches!(Path::from_graph_bounded(&g, p, lim), Ok(Path::Sequence(_))));
    let cyc = "@prefix ex: <http://ex/> . @prefix sh: <http://www.w3.org/ns/shacl#> . ex:s sh:path _:a . _:a sh:inversePath _:a .";
    let g = parse_turtle(cyc).unwrap();
    let p = g.object_for_subject_predicate(&s, sh::PATH).unwrap();
    assert!(matches!(Path::from_graph_bounded(&g, p, lim), Err(ShaclError::InvalidPath { .. })));
  }
}
