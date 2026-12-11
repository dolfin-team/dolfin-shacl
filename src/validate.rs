//! Validation traversal: targets, value nodes, and shape references.

use std::collections::HashSet;
use std::sync::Arc;

use oxrdf::vocab::{rdf, rdfs};
use oxrdf::{Graph, Term};
use rdfs_hierarchy::SubsumptionIndex;

use crate::ShaclError;
use crate::path::as_subject;
use crate::report::{ValidationReport, ValidationResult};
use crate::shapes::{Shape, ShapesGraph, Target};
use crate::sparql::{Engine, Sparql};

/// Shape-nesting cap: `validate_shape` calls deep at most. Keep in step with
/// rowl::nesting::MAX_NESTING (used by irukame and mekarui); shacl does not
/// depend on rowl.
pub(crate) const MAX_NESTING: usize = 256;

/// Validation state over one data graph.
pub(crate) struct Validator<'a> {
  pub(crate) shapes: &'a ShapesGraph,
  pub(crate) data: &'a Graph,
  /// `rdfs:subClassOf` closure of the data and shapes graphs (cycle-safe).
  classes: SubsumptionIndex,
  /// `(shape, focus)` pairs being validated; a revisit conforms, so recursive
  /// shapes terminate.
  in_progress: HashSet<(usize, Term)>,
  /// SPARQL evaluation, when the shapes use `sh:sparql` or rules.
  pub(crate) sparql: Option<Sparql>,
  /// First SPARQL failure; constraint evaluation cannot return errors.
  pub(crate) error: Option<ShaclError>,
  /// Nested `validate_shape` calls (capped at `MAX_NESTING`).
  depth: usize,
}

pub(crate) fn validate(
  shapes: &ShapesGraph,
  data: &Graph,
  engine: Option<&Arc<Engine>>,
) -> Result<ValidationReport, ShaclError> {
  let mut v = Validator::new(shapes, data, engine);
  let mut results = Vec::new();
  for shape in &shapes.shapes {
    if shape.deactivated {
      continue;
    }
    for focus in v.focus_nodes(shape) {
      v.validate_shape(&shape.id, &focus, &mut results);
    }
  }
  if let Some(e) = v.error.take() {
    return Err(e);
  }
  Ok(ValidationReport { conforms: results.is_empty(), results })
}

impl<'a> Validator<'a> {
  pub(crate) fn new(shapes: &'a ShapesGraph, data: &'a Graph, engine: Option<&Arc<Engine>>) -> Self {
    let mut classes = SubsumptionIndex::new("subClassOf");
    for t in data.triples_for_predicate(rdfs::SUB_CLASS_OF) {
      classes.add_direct(t.subject.into(), t.object);
    }
    for (child, parent) in &shapes.subclass_of {
      classes.add_direct(child.as_ref(), parent.as_ref());
    }
    classes.rebuild();
    let sparql = engine.map(Sparql::new);
    Validator { shapes, data, classes, in_progress: HashSet::new(), sparql, error: None, depth: 0 }
  }
}

impl Validator<'_> {
  /// Focus nodes of `shape`'s targets, deduplicated. A failing SPARQL target
  /// sets `error` and contributes nothing.
  pub(crate) fn focus_nodes(&mut self, shape: &Shape) -> Vec<Term> {
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    let mut add = |t: Term| {
      if seen.insert(t.clone()) {
        out.push(t);
      }
    };
    for target in &shape.targets {
      match target {
        Target::Node(n) => add(n.clone()),
        Target::Class(c) => {
          let subclasses = self.classes.descendants(c).into_iter().flatten();
          for class in std::iter::once(c).chain(subclasses) {
            for s in self.data.subjects_for_predicate_object(rdf::TYPE, class) {
              add(s.into());
            }
          }
        }
        Target::SubjectsOf(p) => {
          for t in self.data.triples_for_predicate(p) {
            add(t.subject.into());
          }
        }
        Target::ObjectsOf(p) => {
          for t in self.data.triples_for_predicate(p) {
            add(t.object.into_owned());
          }
        }
        Target::Sparql(t) => {
          let sparql = self.sparql.as_ref().expect("engine built for SPARQL targets");
          match sparql.select_with(&t.select.query, &t.bindings) {
            Ok(rows) => rows.iter().filter_map(|r| r.get("this").cloned()).for_each(&mut add),
            Err(reason) => {
              self.error.get_or_insert(ShaclError::Sparql { node: t.node.to_string(), reason });
            }
          }
        }
      }
    }
    out
  }

  /// Whether `node` is a SHACL instance of `class` (`rdf:type/rdfs:subClassOf*`).
  pub(crate) fn is_instance(&self, node: &Term, class: &Term) -> bool {
    let Some(s) = as_subject(node.as_ref()) else { return false };
    self.data.objects_for_subject_predicate(s, rdf::TYPE).any(|t| self.classes.is_sub_of(&t.into_owned(), class))
  }

  /// Whether `node` conforms to `shape` (no results of any severity).
  pub(crate) fn conforms(&mut self, node: &Term, shape: &Term) -> bool {
    let mut out = Vec::new();
    self.validate_shape(shape, node, &mut out);
    out.is_empty()
  }

  /// Validate `focus` against `shape`, ignoring the shape's targets.
  // Depth is capped at MAX_NESTING calls (one sh:node hop through a property
  // shape is two); past it validation fails with NestingTooDeep.
  pub(crate) fn validate_shape(&mut self, shape: &Term, focus: &Term, out: &mut Vec<ValidationResult>) {
    let shapes = self.shapes;
    let Some(&idx) = shapes.index.get(shape) else { return };
    let shape = &shapes.shapes[idx];
    if shape.deactivated {
      return;
    }
    let key = (idx, focus.clone());
    if !self.in_progress.insert(key.clone()) {
      return;
    }
    if self.depth >= MAX_NESTING {
      // Never conform silently: the whole validation fails.
      self.error.get_or_insert(ShaclError::NestingTooDeep { shape: shape.id.to_string(), focus: focus.to_string() });
      self.in_progress.remove(&key);
      return;
    }
    self.depth += 1;
    let values = match &shape.path {
      Some(p) => p.evaluate(self.data, focus),
      None => vec![focus.clone()],
    };
    for c in &shape.constraints {
      c.evaluate(self, shape, focus, &values, out);
    }
    self.depth -= 1;
    self.in_progress.remove(&key);
  }
}
