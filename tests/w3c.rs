//! Runs the vendored W3C SHACL test-suite subset (`tests/w3c`): Core and
//! the SHACL-SPARQL suites that apply.
//!
//! Each case is validated and its report compared with `mf:result` as a set of
//! (focus node, path, value, source shape, component, severity) tuples. Blank
//! nodes match any blank node; `sh:resultMessage` is ignored.

use std::collections::{BTreeSet, HashMap};
use std::path::{Path as FsPath, PathBuf};

use oxrdf::vocab::rdf;
use oxrdf::{Graph, NamedNode, NamedNodeRef, NamedOrBlankNodeRef, Term, TermRef};
use shacl::{Path, ShapesGraph, ValidationReport, parse_turtle_with_base, vocab as sh};

const SUITES: &[&str] = &[
  "core/node",
  "core/property",
  "core/path",
  "core/targets",
  "core/misc",
  "core/complex",
  "core/validation-reports",
  "sparql/component",
  "sparql/node",
  "sparql/property",
  "sparql/pre-binding",
];

/// Cases that are expected to fail, with the reason. A listed case that
/// passes fails the run, so this list stays accurate.
const SKIPPED: &[(&str, &str)] = &[
  ("sparql/node/prefixes-001", "sh:prefixes does not follow owl:imports of the prefixes node"),
  (
    "sparql/pre-binding/pre-binding-006",
    "SHACL-SPARQL 5.3.1 syntax restrictions are not enforced; spareval pre-binding is a real substitution, and rejecting them would break existing project sh:sparql queries (sub-SELECT without $this)",
  ),
  (
    "sparql/pre-binding/shapesGraph-001",
    "$shapesGraph / $currentShape are not pre-bound (no shapes-graph dataset in spareval)",
  ),
  (
    "sparql/pre-binding/unsupported-sparql-001",
    "SHACL-SPARQL 5.3.1 syntax restrictions are not enforced; spareval pre-binding is a real substitution, and rejecting them would break existing project sh:sparql queries (MINUS)",
  ),
  (
    "sparql/pre-binding/unsupported-sparql-002",
    "SHACL-SPARQL 5.3.1 syntax restrictions are not enforced; spareval pre-binding is a real substitution, and rejecting them would break existing project sh:sparql queries (VALUES)",
  ),
  (
    "sparql/pre-binding/unsupported-sparql-003",
    "SHACL-SPARQL 5.3.1 syntax restrictions are not enforced; spareval pre-binding is a real substitution, and rejecting them would break existing project sh:sparql queries (SERVICE)",
  ),
  (
    "sparql/pre-binding/unsupported-sparql-004",
    "SHACL-SPARQL 5.3.1 syntax restrictions are not enforced; spareval pre-binding is a real substitution, and rejecting them would break existing project sh:sparql queries (sub-SELECT without $this)",
  ),
  (
    "sparql/pre-binding/unsupported-sparql-005",
    "SHACL-SPARQL 5.3.1 syntax restrictions are not enforced; spareval pre-binding is a real substitution, and rejecting them would break existing project sh:sparql queries (AS ?prebound)",
  ),
  (
    "sparql/pre-binding/unsupported-sparql-006",
    "SHACL-SPARQL 5.3.1 syntax restrictions are not enforced; spareval pre-binding is a real substitution, and rejecting them would break existing project sh:sparql queries (BIND AS ?value in a validator)",
  ),
];

const MF: &str = "http://www.w3.org/2001/sw/DataAccess/tests/test-manifest#";
const SHT: &str = "http://www.w3.org/ns/shacl-test#";

fn mf(local: &str) -> NamedNode {
  NamedNode::new(format!("{MF}{local}")).unwrap()
}

fn sht(local: &str) -> NamedNode {
  NamedNode::new(format!("{SHT}{local}")).unwrap()
}

fn root() -> PathBuf {
  FsPath::new(env!("CARGO_MANIFEST_DIR")).join("tests/w3c")
}

fn load(iri: &str) -> Graph {
  let file = iri.strip_prefix("file://").expect("file IRI");
  let text = std::fs::read_to_string(file).unwrap_or_else(|e| panic!("{file}: {e}"));
  parse_turtle_with_base(&text, Some(iri)).unwrap_or_else(|e| panic!("{file}: {e}"))
}

fn file_iri(p: &FsPath) -> String {
  format!("file://{}", p.display())
}

fn obj<'a, 'b>(g: &'a Graph, s: impl Into<NamedOrBlankNodeRef<'b>>, p: &'b NamedNode) -> Option<TermRef<'a>> {
  g.object_for_subject_predicate(s, p)
}

fn subject(t: TermRef<'_>) -> NamedOrBlankNodeRef<'_> {
  match t {
    TermRef::NamedNode(n) => n.into(),
    TermRef::BlankNode(b) => b.into(),
    other => panic!("not a node: {other}"),
  }
}

fn list<'a>(g: &'a Graph, mut head: TermRef<'a>) -> Vec<Term> {
  let mut out = Vec::new();
  while head != rdf::NIL.into() {
    let s = subject(head);
    out.push(g.object_for_subject_predicate(s, rdf::FIRST).unwrap().into_owned());
    head = g.object_for_subject_predicate(s, rdf::REST).unwrap();
  }
  out
}

fn norm(t: &Term) -> String {
  match t {
    Term::BlankNode(_) => "_:*".into(),
    t => t.to_string(),
  }
}

/// One comparable result tuple.
fn key(
  focus: &Term,
  path: Option<&Path>,
  value: Option<&Term>,
  shape: &Term,
  component: NamedNodeRef<'_>,
  severity: NamedNodeRef<'_>,
) -> String {
  format!(
    "focus={} path={} value={} shape={} component={} severity={}",
    norm(focus),
    path.map_or("-".into(), |p| p.to_string()),
    value.map_or("-".into(), norm),
    norm(shape),
    component,
    severity
  )
}

fn actual_keys(report: &ValidationReport) -> BTreeSet<String> {
  report
    .results
    .iter()
    .map(|r| {
      key(
        &r.focus_node,
        r.result_path.as_ref(),
        r.value.as_ref(),
        &r.source_shape,
        r.source_constraint_component.as_ref(),
        r.result_severity.as_ref(),
      )
    })
    .collect()
}

fn expected_keys(g: &Graph, report: TermRef<'_>) -> BTreeSet<String> {
  let p = |local: NamedNodeRef<'_>| local.into_owned();
  g.objects_for_subject_predicate(subject(report), sh::RESULT)
    .map(|r| {
      let r = subject(r);
      let get = |pred: NamedNodeRef<'_>| obj(g, r, &p(pred)).map(TermRef::into_owned);
      let path = obj(g, r, &p(sh::RESULT_PATH)).map(|t| Path::from_graph(g, t).unwrap());
      let iri = |t: Option<Term>| match t {
        Some(Term::NamedNode(n)) => n,
        other => panic!("expected IRI, got {other:?}"),
      };
      key(
        &get(sh::FOCUS_NODE).unwrap(),
        path.as_ref(),
        get(sh::VALUE).as_ref(),
        &get(sh::SOURCE_SHAPE).unwrap(),
        iri(get(sh::SOURCE_CONSTRAINT_COMPONENT)).as_ref(),
        iri(get(sh::RESULT_SEVERITY)).as_ref(),
      )
    })
    .collect()
}

/// Run one case; `Err` describes the mismatch.
fn run_case(manifest: &Graph, entry: TermRef<'_>) -> Result<(), String> {
  let entry = subject(entry);
  let action = subject(obj(manifest, entry, &mf("action")).ok_or("no mf:action")?);
  let data_iri = obj(manifest, action, &sht("dataGraph")).ok_or("no sht:dataGraph")?;
  let shapes_iri = obj(manifest, action, &sht("shapesGraph")).ok_or("no sht:shapesGraph")?;
  let iri_str = |t: TermRef<'_>| match t {
    TermRef::NamedNode(n) => n.as_str().to_owned(),
    other => panic!("graph reference is not an IRI: {other}"),
  };
  let mut cache: HashMap<String, Graph> = HashMap::new();
  for iri in [iri_str(data_iri), iri_str(shapes_iri)] {
    cache.entry(iri.clone()).or_insert_with(|| load(&iri));
  }
  let data = &cache[&iri_str(data_iri)];
  let report = ShapesGraph::from_graph(&cache[&iri_str(shapes_iri)])
    .map_err(|e| format!("shapes: {e}"))
    .and_then(|shapes| shapes.validate(data).map_err(|e| format!("validate: {e}")));

  let expected = obj(manifest, entry, &mf("result")).ok_or("no mf:result")?;
  // `sht:Failure`: the engine must reject the shapes or the data.
  if expected == sht("Failure").as_ref().into() {
    return match report {
      Err(_) => Ok(()),
      Ok(_) => Err("expected a failure".into()),
    };
  }
  let report = report?;
  let conforms = obj(manifest, subject(expected), &sh::CONFORMS.into_owned())
    .is_some_and(|t| matches!(t, TermRef::Literal(l) if l.value() == "true"));
  let (want, got) = (expected_keys(manifest, expected), actual_keys(&report));
  if conforms != report.conforms || want != got {
    let missing: Vec<_> = want.difference(&got).collect();
    let extra: Vec<_> = got.difference(&want).collect();
    return Err(format!(
      "conforms: expected {conforms}, got {}\n  missing: {missing:#?}\n  unexpected: {extra:#?}",
      report.conforms
    ));
  }
  Ok(())
}

#[test]
fn w3c_subset() {
  let mut passed = Vec::new();
  let mut failed = Vec::new();
  let mut skipped_ok = Vec::new();
  for suite in SUITES {
    let suite_manifest = root().join(suite).join("manifest.ttl");
    let g = load(&file_iri(&suite_manifest));
    for include in g.triples_for_predicate(&mf("include")) {
      let TermRef::NamedNode(file) = include.object else { panic!("bad mf:include") };
      let manifest = load(file.as_str());
      let node = manifest.subject_for_predicate_object(rdf::TYPE, &mf("Manifest")).expect("mf:Manifest");
      let entries = obj(&manifest, node, &mf("entries")).expect("mf:entries");
      for entry in list(&manifest, entries) {
        let name = format!("{suite}/{}", entry.to_string().trim_end_matches('>').rsplit('/').next().unwrap_or(""));
        let skip = SKIPPED.iter().find(|(n, _)| *n == name);
        match (run_case(&manifest, entry.as_ref()), skip) {
          (Ok(()), None) => passed.push(name),
          (Ok(()), Some(_)) => failed.push(format!("{name}: listed in SKIPPED but passes; remove it")),
          (Err(_), Some((_, reason))) => skipped_ok.push(format!("{name}: {reason}")),
          (Err(e), None) => failed.push(format!("{name}: {e}")),
        }
      }
    }
  }
  println!("passed {}:", passed.len());
  for p in &passed {
    println!("  {p}");
  }
  println!("skipped {}:", skipped_ok.len());
  for s in &skipped_ok {
    println!("  {s}");
  }
  assert!(failed.is_empty(), "{} failing W3C cases:\n{}", failed.len(), failed.join("\n"));
}
