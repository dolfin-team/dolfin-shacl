//! Shapes graph loading (SHACL 2): shape discovery, targets, shape-level
//! properties, and per-shape constraint parsing.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use oxrdf::vocab::{rdf, rdfs};
use oxrdf::{Graph, NamedNode, NamedNodeRef, NamedOrBlankNodeRef, Term, TermRef};

use crate::constraint::{self, Constraint};
use crate::data::DataGraph;
use crate::path::{Path, as_subject, read_list};
use crate::report::ValidationReport;
use crate::sparql::{ComponentDef, Engine, SparqlFunction};
use crate::vocab as sh;
use crate::{ShaclError, rules, sparql, validate};

/// A node shape (`path == None`) or a property shape.
#[derive(Debug)]
pub(crate) struct Shape {
  pub(crate) id: Term,
  pub(crate) path: Option<Path>,
  pub(crate) targets: Vec<Target>,
  pub(crate) constraints: Vec<Constraint>,
  pub(crate) deactivated: bool,
  pub(crate) severity: NamedNode,
  pub(crate) message: Option<String>,
  /// Every `sh:message` literal as (language, text); `message` keeps one.
  pub(crate) messages: Vec<(Option<String>, String)>,
}

#[derive(Debug)]
pub(crate) enum Target {
  Node(Term),
  Class(Term),
  SubjectsOf(NamedNode),
  ObjectsOf(NamedNode),
  /// SHACL-AF `sh:SPARQLTarget` or an instance of a `sh:SPARQLTargetType`.
  Sparql(Box<SparqlTarget>),
}

/// A SPARQL-based custom target: each `?this` of `select` is a focus node.
#[derive(Debug)]
pub(crate) struct SparqlTarget {
  /// The `sh:target` node, for errors.
  pub(crate) node: Term,
  pub(crate) select: sparql::ParsedQuery,
  /// Target-type parameter values (`$name` = the target node's value).
  pub(crate) bindings: Vec<(oxrdf::Variable, Term)>,
}

/// A parsed SHACL shapes graph, ready to validate data graphs.
#[derive(Debug)]
pub struct ShapesGraph {
  pub(crate) shapes: Vec<Shape>,
  pub(crate) index: HashMap<Term, usize>,
  /// `rdfs:subClassOf` edges found in the shapes graph, merged with the data
  /// graph's for `sh:targetClass` and `sh:class`.
  pub(crate) subclass_of: Vec<(Term, Term)>,
  /// `sh:SPARQLFunction`s, callable from every query the crate runs.
  pub(crate) functions: Arc<HashMap<NamedNode, SparqlFunction>>,
  pub(crate) rules: Vec<rules::Rule>,
  /// Indices into `rules`, one vector per stratum, run in order.
  pub(crate) strata: Vec<Vec<usize>>,
  /// Whether validation needs the SPARQL engine (`sh:sparql`, custom
  /// components, SPARQL targets, or rules).
  uses_sparql: bool,
  pinned_now: Option<oxsdatatypes::DateTime>,
  pub(crate) max_rounds: usize,
  warnings: Vec<String>,
}

impl ShapesGraph {
  /// Load every shape of `graph`.
  pub fn from_graph(graph: &Graph) -> Result<Self, ShaclError> {
    let ids = discover_shapes(graph)?;
    let classes = rdfs_classes(graph);
    let components = sparql::parse_components(graph)?;
    let mut shapes = Vec::with_capacity(ids.len());
    let mut index = HashMap::new();
    let mut rules = Vec::new();
    let mut warnings = Vec::new();
    for id in ids {
      let shape = parse_shape(graph, id.clone(), &classes, &components, &mut warnings)?;
      if !shape.deactivated
        && let Some(s) = as_subject(id.as_ref())
      {
        rules::parse(graph, s, shapes.len(), &mut rules)?;
      }
      index.insert(id, shapes.len());
      shapes.push(shape);
    }
    let subclass_of = graph
      .triples_for_predicate(rdfs::SUB_CLASS_OF)
      .map(|t| (t.subject.into_owned().into(), t.object.into_owned()))
      .collect();
    let uses_sparql = !rules.is_empty()
      || shapes.iter().any(|s| {
        s.constraints.iter().any(|c| matches!(c, Constraint::Sparql(_) | Constraint::Custom(_)))
          || s.targets.iter().any(|t| matches!(t, Target::Sparql(_)))
      });
    let mut out = Self {
      shapes,
      index,
      subclass_of,
      functions: Arc::new(sparql::parse_functions(graph)?),
      rules,
      strata: Vec::new(),
      uses_sparql,
      pinned_now: None,
      max_rounds: retox::DEFAULT_MAX_ROUNDS,
      warnings,
    };
    out.strata = rules::strata(&out)?;
    Ok(out)
  }

  /// Pin the instant every `NOW()` returns, in every rule round and function
  /// call (`None`: the system clock, read once per `validate`). Mirrors
  /// retox's `ReasoningDataset::pin_clock`.
  pub fn pin_clock(&mut self, at: Option<oxsdatatypes::DateTime>) {
    self.pinned_now = at;
  }

  /// Cap rule fixpoint rounds (default retox's `DEFAULT_MAX_ROUNDS`); past it
  /// `validate` fails with [`ShaclError::NoFixpoint`].
  pub fn with_max_rounds(mut self, max_rounds: usize) -> Self {
    self.max_rounds = max_rounds;
    self
  }

  /// Parse a Turtle shapes graph.
  pub fn from_turtle(turtle: &str) -> Result<Self, ShaclError> {
    Self::from_graph(&crate::parse_turtle(turtle)?)
  }

  /// Unsupported features found while loading (`sh:target` values that are
  /// neither a `sh:SPARQLTarget` nor an instance of a `sh:SPARQLTargetType`;
  /// they select no focus node).
  pub fn warnings(&self) -> &[String] {
    &self.warnings
  }

  /// Run the rules to fixpoint, then validate `data` against every shape
  /// with a target. Inferred triples live in a working copy; `data` is never
  /// modified.
  pub fn validate<D: DataGraph + ?Sized>(&self, data: &D) -> Result<ValidationReport, ShaclError> {
    let graph = data.graph()?;
    if !self.uses_sparql {
      return validate::validate(self, &graph, None);
    }
    let now = self.pinned_now.unwrap_or_else(oxsdatatypes::DateTime::now);
    // ponytail: the working data is held twice (Graph for the core
    // validator, Dataset for spareval); one store if memory matters.
    let mut graph = graph.into_owned();
    let mut engine = Arc::new(Engine::new(Arc::clone(&self.functions), now, &graph));
    rules::run(self, &mut graph, &mut engine)?;
    validate::validate(self, &graph, Some(&engine))
  }
}

/// SHACL 2.1 shape discovery, in graph order, without duplicates.
fn discover_shapes(g: &Graph) -> Result<Vec<Term>, ShaclError> {
  let mut found = Vec::new();
  let mut seen = HashSet::new();
  let mut add = |t: Term| -> Result<(), ShaclError> {
    if matches!(t, Term::Literal(_)) {
      return Err(ShaclError::InvalidShape { shape: t.to_string(), reason: "a shape cannot be a literal".into() });
    }
    if seen.insert(t.clone()) {
      found.push(t);
    }
    Ok(())
  };
  for class in [sh::NODE_SHAPE, sh::PROPERTY_SHAPE] {
    for s in g.subjects_for_predicate_object(rdf::TYPE, class) {
      add(s.into())?;
    }
  }
  for &pred in sh::SHAPE_INDICATORS {
    for t in g.triples_for_predicate(pred) {
      add(t.subject.into())?;
    }
  }
  for &pred in sh::SHAPE_VALUED {
    for t in g.triples_for_predicate(pred) {
      add(t.object.into_owned())?;
    }
  }
  for &pred in sh::SHAPE_LIST_VALUED {
    for t in g.triples_for_predicate(pred) {
      for member in read_list(g, t.object)? {
        add(member)?;
      }
    }
  }
  Ok(found)
}

/// SHACL instances of `rdfs:Class` in the shapes graph (implicit class targets).
fn rdfs_classes(g: &Graph) -> HashSet<Term> {
  instances_of(g, rdfs::CLASS).into_iter().collect()
}

/// SHACL instances of `class` in `g` (`rdf:type/rdfs:subClassOf*`), in graph
/// order, without duplicates. Blank nodes included: callers needing IRIs filter.
pub fn instances_of(g: &Graph, class: NamedNodeRef<'_>) -> Vec<Term> {
  // Subclasses of `class` (e.g. owl:Class for rdfs:Class), then their instances.
  let mut metas: Vec<Term> = vec![class.into_owned().into()];
  let mut i = 0;
  while let Some(m) = metas.get(i).cloned() {
    for s in g.subjects_for_predicate_object(rdfs::SUB_CLASS_OF, &m) {
      let s: Term = s.into();
      if !metas.contains(&s) {
        metas.push(s);
      }
    }
    i += 1;
  }
  let mut seen = HashSet::new();
  metas
    .iter()
    .flat_map(|m| g.subjects_for_predicate_object(rdf::TYPE, m).map(Term::from))
    .filter(|t| seen.insert(t.clone()))
    .collect()
}

/// `sh:targetClass` values, then the implicit class target (SHACL 2.1.3.1):
/// `id` itself when it is an `rdfs:Class` instance (`classes`, see `rdfs_classes`).
fn class_targets<'g>(
  g: &'g Graph,
  s: NamedOrBlankNodeRef<'g>,
  id: &'g Term,
  classes: &HashSet<Term>,
) -> impl Iterator<Item = TermRef<'g>> {
  g.objects_for_subject_predicate(s, sh::TARGET_CLASS).chain(classes.contains(id).then(|| id.as_ref()))
}

/// `sh:deactivated true` on `s` (only the lexical form `"true"`). Single
/// source of truth for the validator and the form deriver.
pub fn is_deactivated(g: &Graph, s: NamedOrBlankNodeRef<'_>) -> bool {
  g.object_for_subject_predicate(s, sh::DEACTIVATED)
    .is_some_and(crate::constraint::is_true)
}

/// A node shape in force: no `sh:path` (not a property shape) and not
/// `sh:deactivated`.
pub fn is_active_node_shape(g: &Graph, s: NamedOrBlankNodeRef<'_>) -> bool {
  g.object_for_subject_predicate(s, sh::PATH).is_none() && !is_deactivated(g, s)
}

/// Active node shapes ([`is_active_node_shape`]) whose class targets
/// (`sh:targetClass`, or the implicit target of a shape that is an
/// `rdfs:Class` instance, including instances of subclasses of `rdfs:Class`
/// declared in the graph such as `owl:Class`) include exactly `class`. Each
/// shape once, in discovery order (sort for a stable order). Other target
/// kinds and subclass expansion are ignored. Same target rules as
/// [`ShapesGraph::validate`], without loading the shapes (no SPARQL parsing).
/// Errors like shape discovery on a malformed shape list or a literal shape
/// anywhere in the graph.
/// One scan per call: callers deriving many classes use [`class_target_index`].
pub fn class_target_shapes(g: &Graph, class: NamedNodeRef<'_>) -> Result<Vec<Term>, ShaclError> {
  Ok(class_target_index(g)?.remove(&Term::from(class.into_owned())).unwrap_or_default())
}

/// [`class_target_shapes`] of every class at once, built in one scan of `g`:
/// target class → its shapes, each once, in discovery order.
pub fn class_target_index(g: &Graph) -> Result<HashMap<Term, Vec<Term>>, ShaclError> {
  let classes = rdfs_classes(g);
  let mut out: HashMap<Term, Vec<Term>> = HashMap::new();
  for id in discover_shapes(g)? {
    let Some(s) = as_subject(id.as_ref()).filter(|s| is_active_node_shape(g, *s)) else { continue };
    for t in class_targets(g, s, &id, &classes) {
      let shapes = out.entry(t.into_owned()).or_default();
      if shapes.last() != Some(&id) {
        shapes.push(id.clone());
      }
    }
  }
  Ok(out)
}

fn parse_shape(
  g: &Graph,
  id: Term,
  classes: &HashSet<Term>,
  components: &[ComponentDef],
  warnings: &mut Vec<String>,
) -> Result<Shape, ShaclError> {
  let invalid = |reason: String| ShaclError::InvalidShape { shape: id.to_string(), reason };
  let Some(s) = as_subject(id.as_ref()) else {
    return Err(invalid("a shape cannot be a literal".into()));
  };
  let iri_of = |t: TermRef<'_>, what: NamedNodeRef<'_>| match t {
    TermRef::NamedNode(n) => Ok(n.into_owned()),
    other => Err(invalid(format!("{what} expects an IRI, got {other}"))),
  };

  let path = g.object_for_subject_predicate(s, sh::PATH).map(|p| Path::from_graph(g, p)).transpose()?;

  let mut targets = Vec::new();
  for o in g.objects_for_subject_predicate(s, sh::TARGET_NODE) {
    targets.push(Target::Node(o.into_owned()));
  }
  for o in class_targets(g, s, &id, classes) {
    targets.push(Target::Class(o.into_owned()));
  }
  for o in g.objects_for_subject_predicate(s, sh::TARGET_SUBJECTS_OF) {
    targets.push(Target::SubjectsOf(iri_of(o, sh::TARGET_SUBJECTS_OF)?));
  }
  for o in g.objects_for_subject_predicate(s, sh::TARGET_OBJECTS_OF) {
    targets.push(Target::ObjectsOf(iri_of(o, sh::TARGET_OBJECTS_OF)?));
  }
  for o in g.objects_for_subject_predicate(s, sh::TARGET) {
    match sparql_target(g, o)? {
      Some(t) => targets.push(Target::Sparql(Box::new(t))),
      None => warnings.push(format!(
        "{} {o} on {id} is neither a sh:SPARQLTarget nor a sh:SPARQLTargetType instance; ignored",
        sh::TARGET
      )),
    }
  }

  let deactivated = is_deactivated(g, s);
  let severity = match g.object_for_subject_predicate(s, sh::SEVERITY) {
    Some(o) => iri_of(o, sh::SEVERITY)?,
    None => sh::VIOLATION.into_owned(),
  };
  let (message, messages) = preferred_message(g, s);

  let constraints = constraint::parse(g, s, path.as_ref(), components).map_err(invalid)?;
  Ok(Shape { id, path, targets, constraints, deactivated, severity, message, messages })
}

/// The `sh:message` literals of `node` as (language, text), and the one to
/// show: untagged or `en`, else the first.
pub(crate) fn preferred_message(
  g: &Graph,
  node: NamedOrBlankNodeRef<'_>,
) -> (Option<String>, Vec<(Option<String>, String)>) {
  let messages: Vec<_> = g
    .objects_for_subject_predicate(node, sh::MESSAGE)
    .filter_map(|o| match o {
      TermRef::Literal(l) => Some(l),
      _ => None,
    })
    .collect();
  let message = messages
    .iter()
    .find(|l| matches!(l.language(), None | Some("en")))
    .or(messages.first())
    .map(|l| l.value().to_owned());
  (message, messages.iter().map(|l| (l.language().map(str::to_owned), l.value().to_owned())).collect())
}

/// A `sh:target` value: a `sh:SPARQLTarget` (any node with `sh:select`), or
/// an instance of a `sh:SPARQLTargetType` whose parameters it supplies.
/// `None`: an unknown kind of target.
fn sparql_target(g: &Graph, o: TermRef<'_>) -> Result<Option<SparqlTarget>, ShaclError> {
  let err = |reason: String| ShaclError::Sparql { node: o.to_string(), reason };
  let Some(t) = as_subject(o) else { return Err(err("a sh:target cannot be a literal".into())) };
  let target_type = g
    .objects_for_subject_predicate(t, rdf::TYPE)
    .filter_map(as_subject)
    .find(|ty| g.contains(oxrdf::TripleRef::new(*ty, rdf::TYPE, sh::SPARQL_TARGET_TYPE)));
  // The node holding sh:select / sh:prefixes / sh:parameter.
  let (def, mut bindings) = match target_type {
    Some(ty) => (ty, Vec::new()),
    None if g.object_for_subject_predicate(t, sh::SELECT).is_some() => (t, Vec::new()),
    None => return Ok(None),
  };
  let mut params = Vec::new();
  if target_type.is_some() {
    for p in g.objects_for_subject_predicate(def, sh::PARAMETER).filter_map(as_subject) {
      let param = sparql::parse_param(g, p.into()).map_err(err)?;
      params.push(param.var.clone());
      match g.object_for_subject_predicate(t, &param.path) {
        Some(v) => bindings.push((param.var, v.into_owned())),
        None if param.optional => {}
        None => {
          return Err(err(format!("missing value for required parameter {}", param.path)));
        }
      }
    }
  }
  let Some(TermRef::Literal(text)) = g.object_for_subject_predicate(def, sh::SELECT) else {
    return Err(err(format!("{def}: needs a sh:select string")));
  };
  let mut select = sparql::parse(g, def, text.value()).map_err(err)?;
  if !sparql::projection(&select.query).contains(&sparql::this_var()) {
    return Err(err("sh:select must be a SELECT projecting ?this".into()));
  }
  sparql::project_params(&mut select.query, &params);
  Ok(Some(SparqlTarget { node: o.into_owned(), select, bindings }))
}
