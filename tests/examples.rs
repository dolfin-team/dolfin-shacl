//! End-to-end examples: validation through retox inference, and the
//! `shacl-plan.md` Person/Color example translated to SHACL by hand.

use oxrdf::Quad;
use shacl::{ShapesGraph, parse_turtle};

const PREFIXES: &str = "@prefix sh: <http://www.w3.org/ns/shacl#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix ex: <http://ex/> .\n";

fn quads(ttl: &str) -> Vec<Quad> {
  parse_turtle(&format!("{PREFIXES}{ttl}")).unwrap().iter().map(|t| t.into_owned().in_graph(oxrdf::GraphName::DefaultGraph)).collect()
}

#[test]
fn target_class_sees_types_inferred_by_retox() {
  use retox::model::dataset::InMemoryDataset;
  // alice is a Citizen only through rdfs:domain (rdfs2), and a Person through
  // rdfs:subClassOf (rdfs9).
  let data = quads(
    "ex:Citizen rdfs:subClassOf ex:Person .
     ex:ofCountry rdfs:domain ex:Citizen .
     ex:alice ex:ofCountry ex:fr .
     ex:bob a ex:Person ; ex:birthdate \"2000-01-01\"^^xsd:date .",
  );
  let shapes = ShapesGraph::from_turtle(&format!(
    "{PREFIXES} ex:PersonShape sh:targetClass ex:Person ; sh:property [ sh:path ex:birthdate ; sh:minCount 1 ] ."
  ))
  .unwrap();

  // Without inference, alice has no type and is not a focus node.
  assert!(shapes.validate(&data).unwrap().conforms);

  let reasoner = retox::rdfs_reasoner(InMemoryDataset::from_quads(data)).unwrap();
  let report = shapes.validate(&reasoner).unwrap();
  let focus: Vec<String> = report.results.iter().map(|r| r.focus_node.to_string()).collect();
  assert_eq!(focus, ["<http://ex/alice>"]);
}

const PERSON_COLOR_SHAPES: &str = r#"
ex:PersonShape a sh:NodeShape ;
  sh:targetClass ex:Person ;
  sh:property [ sh:path ex:birthdate ; sh:datatype xsd:date ; sh:minCount 1 ; sh:maxCount 1 ] .

ex:ColorShape a sh:NodeShape ;
  sh:targetClass ex:Color ;
  sh:in ( ex:Color_black ex:Color_red ex:Color_light_yellow ) ;
  sh:property [ sh:path ex:red ; sh:datatype xsd:float ; sh:minCount 1 ; sh:maxCount 1 ;
                sh:minInclusive 0 ; sh:maxInclusive 1 ] ,
              [ sh:path ex:green ; sh:datatype xsd:float ; sh:minCount 1 ; sh:maxCount 1 ;
                sh:minInclusive 0 ; sh:maxInclusive 1 ] ,
              [ sh:path ex:blue ; sh:datatype xsd:float ; sh:minCount 1 ; sh:maxCount 1 ;
                sh:minInclusive 0 ; sh:maxInclusive 1 ] .
"#;

#[test]
fn person_color_example() {
  let shapes = ShapesGraph::from_turtle(&format!("{PREFIXES}{PERSON_COLOR_SHAPES}")).unwrap();
  let good = quads(
    r#"ex:ann a ex:Person ; ex:birthdate "1990-05-17"^^xsd:date .
       ex:Color_red a ex:Color ; ex:red "1.0"^^xsd:float ; ex:green "0.0"^^xsd:float ; ex:blue "0.0"^^xsd:float .
       ex:Color_light_yellow a ex:Color ; ex:red "1.0"^^xsd:float ; ex:green "1.0"^^xsd:float ; ex:blue "0.5"^^xsd:float ."#,
  );
  let report = shapes.validate(&good).unwrap();
  assert!(report.conforms, "{:#?}", report.results);

  let bad = quads(
    r#"ex:ann a ex:Person ; ex:birthdate "1990-05-17"^^xsd:date, "1991-05-17"^^xsd:date .
       ex:joe a ex:Person .
       ex:Color_red a ex:Color ; ex:red "1.5"^^xsd:float ; ex:green "0.0"^^xsd:float ; ex:blue "0.0"^^xsd:float .
       ex:Color_pink a ex:Color ; ex:red "1.0"^^xsd:float ; ex:green "0.7"^^xsd:float ; ex:blue "0.8"^^xsd:float ."#,
  );
  let report = shapes.validate(&bad).unwrap();
  let mut got: Vec<String> = report
    .results
    .iter()
    .map(|r| {
      let c = r.source_constraint_component.as_str().trim_start_matches("http://www.w3.org/ns/shacl#");
      format!("{} {c}", r.focus_node)
    })
    .collect();
  got.sort();
  assert_eq!(
    got,
    [
      "<http://ex/Color_pink> InConstraintComponent",
      "<http://ex/Color_red> MaxInclusiveConstraintComponent",
      "<http://ex/ann> MaxCountConstraintComponent",
      "<http://ex/joe> MinCountConstraintComponent",
    ]
  );
}
