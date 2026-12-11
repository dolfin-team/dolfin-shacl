//! SHACL Core and SHACL-AF (SPARQL constraints, functions, rules) validation.
//!
//! Load a shapes graph with [`ShapesGraph::from_graph`] or
//! [`ShapesGraph::from_turtle`], then validate any [`DataGraph`] with
//! [`ShapesGraph::validate`]. The data graph is a plain `oxrdf::Graph`, a
//! `Vec<Quad>`, or a materialized
//! `retox::model::reasoning_dataset::ReasoningDataset`, so shapes see inferred
//! triples too.
//!
//! SHACL-AF: `sh:sparql` constraints (`sh:select`, `$this` pre-bound),
//! `sh:SPARQLFunction`s callable from every query, and `sh:rule` /
//! `sh:SPARQLRule`s run to fixpoint, stratified on negation and aggregates, before
//! validation ([`ShapesGraph::pin_clock`], [`ShapesGraph::with_max_rounds`]).
//! Custom targets (`sh:target`): `sh:SPARQLTarget` and instances of a
//! `sh:SPARQLTargetType`, evaluated after the rules; other `sh:target`
//! values are reported in [`ShapesGraph::warnings`] and select nothing.
//!
//! SHACL-SPARQL custom constraint components (`sh:ConstraintComponent` with
//! `sh:parameter`, and `sh:validator` / `sh:nodeValidator` /
//! `sh:propertyValidator` holding a `sh:select` or `sh:ask` body): `$this`,
//! `$value`, `$PATH` and the parameters are pre-bound, there is one
//! evaluation per combination of parameter values, and
//! `sh:sourceConstraintComponent` is the component IRI. `$PATH` is also
//! substituted in `sh:sparql` on property shapes.

mod constraint;
mod data;
mod path;
mod report;
mod rules;
mod shapes;
mod sparql;
mod validate;
mod value;
pub mod vocab;

pub use constraint::{Component, declared, is_true, reaches_sparql, sibling_shapes};
pub use data::DataGraph;
/// The instant type of [`ShapesGraph::pin_clock`].
pub use oxsdatatypes::DateTime;
pub use path::{Path, PathLimits};
pub use report::{ValidationReport, ValidationResult};
pub use shapes::{ShapesGraph, class_target_index, class_target_shapes, instances_of, is_active_node_shape, is_deactivated};

/// Errors raised while loading a shapes graph or reading a data graph.
#[derive(Debug, thiserror::Error)]
pub enum ShaclError {
  #[error("Turtle parse error: {0}")]
  Parse(String),
  #[error("invalid shape {shape}: {reason}")]
  InvalidShape { shape: String, reason: String },
  #[error("invalid path {node}: {reason}")]
  InvalidPath { node: String, reason: String },
  #[error("invalid RDF list {node}: {reason}")]
  InvalidList { node: String, reason: String },
  #[error("data graph error: {0}")]
  Data(String),
  /// A SPARQL constraint, function or rule failed to parse or evaluate.
  #[error("SPARQL error in {node}: {reason}")]
  Sparql { node: String, reason: String },
  /// Rules form a cycle through `NOT EXISTS` / `MINUS` / `OPTIONAL` / an aggregate.
  #[error("sh:rule set cannot be stratified: {0}")]
  Unstratifiable(#[from] retox::StratifyError),
  /// Rules still derive new triples after `max_rounds` rounds.
  #[error("sh:rule: {0}")]
  NoFixpoint(#[from] retox::EngineError),
  /// Shapes nest over the data deeper than `MAX_NESTING` `validate_shape` calls.
  /// A path is nested or shared beyond the caps of [`Path::from_graph_bounded`].
  #[error("path at {node} is nested or shared beyond the caller's limits")]
  PathTooComplex { node: String },
  #[error("nesting too deep (max {}) at shape {shape}, focus {focus}", crate::validate::MAX_NESTING)]
  NestingTooDeep { shape: String, focus: String },
}

/// Parse a Turtle document into a graph (named graphs are not allowed).
pub fn parse_turtle(turtle: &str) -> Result<oxrdf::Graph, ShaclError> {
  parse_turtle_with_base(turtle, None)
}

/// Parse a Turtle document, resolving relative IRIs against `base_iri`.
pub fn parse_turtle_with_base(turtle: &str, base_iri: Option<&str>) -> Result<oxrdf::Graph, ShaclError> {
  use oxigraph::io::{RdfFormat, RdfParser};
  let mut parser = RdfParser::from_format(RdfFormat::Turtle).without_named_graphs();
  if let Some(base) = base_iri {
    parser = parser.with_base_iri(base).map_err(|e| ShaclError::Parse(e.to_string()))?;
  }
  let mut graph = oxrdf::Graph::new();
  for quad in parser.for_slice(turtle) {
    let quad = quad.map_err(|e| ShaclError::Parse(e.to_string()))?;
    graph.insert(quad.as_ref());
  }
  Ok(graph)
}
