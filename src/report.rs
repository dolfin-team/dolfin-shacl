//! Validation report (SHACL 3.6).

use oxrdf::vocab::{rdf, xsd};
use oxrdf::{BlankNode, Graph, Literal, NamedNode, Term, Triple};

use crate::path::Path;
use crate::vocab as sh;

/// Outcome of validating a data graph.
#[derive(Debug, Clone, PartialEq)]
pub struct ValidationReport {
  /// True when there is no result of any severity.
  pub conforms: bool,
  pub results: Vec<ValidationResult>,
}

/// One constraint violation (or warning/info, per `result_severity`).
#[derive(Debug, Clone, PartialEq)]
pub struct ValidationResult {
  pub focus_node: Term,
  pub result_path: Option<Path>,
  pub value: Option<Term>,
  pub source_shape: Term,
  /// E.g. `sh:MinCountConstraintComponent`.
  pub source_constraint_component: NamedNode,
  /// `sh:Violation` unless the shape sets `sh:severity`.
  pub result_severity: NamedNode,
  /// The shape's `sh:message` (authored) or an English default naming the
  /// constraint; see `messages` to tell them apart.
  pub message: Option<String>,
  /// The shape's `sh:message` literals (language, text), or the substituted
  /// `sh:sparql` message; empty when `message` is the default from `describe()`.
  pub messages: Vec<(Option<String>, String)>,
}

impl ValidationReport {
  /// The report as standard `sh:ValidationReport` RDF.
  pub fn to_graph(&self) -> Graph {
    let mut g = Graph::new();
    let report = BlankNode::default();
    g.insert(&Triple::new(report.clone(), rdf::TYPE, sh::VALIDATION_REPORT));
    g.insert(&Triple::new(
      report.clone(),
      sh::CONFORMS,
      Literal::new_typed_literal(self.conforms.to_string(), xsd::BOOLEAN),
    ));
    for r in &self.results {
      let node = BlankNode::default();
      g.insert(&Triple::new(report.clone(), sh::RESULT, node.clone()));
      g.insert(&Triple::new(node.clone(), rdf::TYPE, sh::VALIDATION_RESULT));
      g.insert(&Triple::new(node.clone(), sh::FOCUS_NODE, r.focus_node.clone()));
      if let Some(path) = &r.result_path {
        let path = path.to_graph(&mut g);
        g.insert(&Triple::new(node.clone(), sh::RESULT_PATH, path));
      }
      if let Some(value) = &r.value {
        g.insert(&Triple::new(node.clone(), sh::VALUE, value.clone()));
      }
      g.insert(&Triple::new(node.clone(), sh::SOURCE_SHAPE, r.source_shape.clone()));
      g.insert(&Triple::new(node.clone(), sh::SOURCE_CONSTRAINT_COMPONENT, r.source_constraint_component.clone()));
      g.insert(&Triple::new(node.clone(), sh::RESULT_SEVERITY, r.result_severity.clone()));
      if let Some(m) = &r.message {
        g.insert(&Triple::new(node.clone(), sh::RESULT_MESSAGE, Literal::new_simple_literal(m)));
      }
    }
    g
  }
}
