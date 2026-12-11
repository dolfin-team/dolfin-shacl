//! Data-access port: where the validator reads the data graph from.
//!
//! The validator needs subject- and object-indexed lookups, so every source is
//! turned into one in-memory `oxrdf::Graph` (indexed once) before validation.
//! Quads from all graph names are merged.

use std::borrow::Cow;

use oxrdf::{Graph, Quad};

use crate::ShaclError;

/// A read-only source of data triples.
pub trait DataGraph {
  /// The data as an indexed graph, borrowed when the source already is one.
  fn graph(&self) -> Result<Cow<'_, Graph>, ShaclError>;
}

impl DataGraph for Graph {
  fn graph(&self) -> Result<Cow<'_, Graph>, ShaclError> {
    Ok(Cow::Borrowed(self))
  }
}

impl DataGraph for [Quad] {
  fn graph(&self) -> Result<Cow<'_, Graph>, ShaclError> {
    let mut g = Graph::new();
    for q in self {
      g.insert(q.as_ref());
    }
    Ok(Cow::Owned(g))
  }
}

impl DataGraph for Vec<Quad> {
  fn graph(&self) -> Result<Cow<'_, Graph>, ShaclError> {
    self.as_slice().graph()
  }
}

/// Every quad of a retox [`Dataset`](retox::model::dataset::Dataset) view,
/// read errors surfaced.
fn graph_of<D: retox::model::dataset::Dataset + ?Sized>(d: &D) -> Result<Cow<'static, Graph>, ShaclError> {
  let mut g = Graph::new();
  for q in d.quads_matching(None, None, None, None) {
    let q = q.map_err(|e| ShaclError::Data(e.to_string()))?;
    g.insert(q.as_ref());
  }
  Ok(Cow::Owned(g))
}

/// Adapter for retox: asserted, inferred and index-derived triples, i.e. what
/// `ReasoningDataset::all_triples` returns, but with read errors surfaced.
impl<D: retox::model::dataset::Dataset> DataGraph for retox::model::reasoning_dataset::ReasoningDataset<D> {
  fn graph(&self) -> Result<Cow<'_, Graph>, ShaclError> {
    graph_of(self)
  }
}

/// Overlay: base + clock layer (+ mirror), read from its `Dataset` view, no
/// `Vec<Quad>` copy.
impl<D: retox::model::dataset::Dataset> DataGraph for retox::Overlay<'_, D> {
  fn graph(&self) -> Result<Cow<'_, Graph>, ShaclError> {
    graph_of(self)
  }
}

#[cfg(test)]
mod overlay_tests {
  use oxrdf::GraphName;
  use retox::model::{dataset::InMemoryDataset, reasoning_dataset::ReasoningDataset};

  use crate::ShapesGraph;

  #[test]
  fn overlay_validates_like_quads() {
    let n3 = "@prefix : <http://ex/> .\n\
      @prefix math: <http://www.w3.org/2000/10/swap/math#> .\n\
      @prefix time: <http://www.w3.org/2000/10/swap/time#> .\n\
      @prefix xsd: <http://www.w3.org/2001/XMLSchema#> .\n\
      { ?p :birth ?b . \"\" time:currentTime ?now . ?b math:lessThan ?now . } => { ?p a :Adult } .\n\
      :p :birth \"2000-01-01T00:00:00Z\"^^xsd:dateTime .\n";
    let (rules, facts) = retox::load_n3_rules_from_str(n3).unwrap();
    let facts = facts.into_iter().map(|t| t.in_graph(GraphName::DefaultGraph)).collect();
    let mut ds = ReasoningDataset::new(InMemoryDataset::from_quads(facts)).unwrap();
    ds.add_rules(rules).unwrap();
    let cf = retox::ClockFree::new(ds).unwrap();
    let o = cf.at("2030-01-01T00:00:00Z".parse().unwrap()).unwrap();
    let shapes = ShapesGraph::from_turtle(
      "@prefix : <http://ex/> . @prefix sh: <http://www.w3.org/ns/shacl#> .\n\
       :S a sh:NodeShape ; sh:targetClass :Adult ; sh:property [ sh:path :name ; sh:minCount 1 ] .",
    )
    .unwrap();
    let via_overlay = shapes.validate(&o).unwrap();
    assert_eq!(via_overlay, shapes.validate(&o.all_triples()).unwrap());
    assert!(!via_overlay.conforms, "`:p` is Adult at 2030 with no `:name`");
  }
}
