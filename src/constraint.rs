//! Constraint components: SHACL Core (SHACL 4), SPARQL-based constraints
//! (`sh:sparql`, SHACL 5), and SHACL-SPARQL custom constraint components
//! (`sh:ConstraintComponent`, SHACL 6, [`Constraint::Custom`]).
//!
//! Every component is one [`Constraint`] variant with a parse arm in [`parse`]
//! and an evaluation arm in [`Constraint::evaluate`]. The traversal in
//! `validate.rs` only sees the enum, so a new component (e.g. `sh:sparql`)
//! is a variant plus these two arms.

use std::collections::{HashMap, HashSet};

use dolfin_units::vocab::iri_local_or_self;
use oxrdf::{Graph, NamedNode, NamedNodeRef, NamedOrBlankNodeRef, Term, TermRef, Variable};
use regex::Regex;

use crate::path::{Path, as_subject, read_list};
use crate::report::ValidationResult;
use crate::shapes::{Shape, ShapesGraph, is_deactivated, preferred_message};
use crate::sparql::{self, ComponentDef, ParsedQuery};
use crate::validate::Validator;
use crate::value::{NodeKind, compare, is_well_formed};
use crate::vocab as sh;

#[derive(Debug, Clone, Copy)]
pub(crate) enum RangeKind {
  MinExclusive,
  MinInclusive,
  MaxExclusive,
  MaxInclusive,
}

#[derive(Debug)]
pub(crate) enum Constraint {
  Class(Term),
  Datatype(NamedNode),
  NodeKind(NodeKind),
  MinCount(u64),
  MaxCount(u64),
  Range(RangeKind, Term),
  MinLength(u64),
  MaxLength(u64),
  Pattern(Regex),
  LanguageIn(Vec<String>),
  UniqueLang,
  Equals(NamedNode),
  Disjoint(NamedNode),
  LessThan(NamedNode),
  LessThanOrEquals(NamedNode),
  Not(Term),
  And(Vec<Term>),
  Or(Vec<Term>),
  Xone(Vec<Term>),
  Node(Term),
  Property(Term),
  Qualified { shape: Term, min: Option<u64>, max: Option<u64>, siblings: Vec<Term> },
  Closed { allowed: HashSet<NamedNode> },
  HasValue(Term),
  In(Vec<Term>),
  Sparql(Box<SparqlConstraint>),
  Custom(Box<CustomConstraint>),
}

/// One instantiation of a SHACL-SPARQL custom component on a shape (SHACL 6):
/// one combination of its parameter values.
#[derive(Debug)]
pub(crate) struct CustomConstraint {
  component: NamedNode,
  /// The validator node, for errors.
  validator: Term,
  /// `$PATH` already substituted for this shape.
  query: spargebra::Query,
  ask: bool,
  bindings: Vec<(Variable, Term)>,
  /// The validator's `sh:message`, else the component's.
  message: Option<String>,
}

/// A `sh:sparql` constraint: one result per solution of `select`.
#[derive(Debug)]
pub(crate) struct SparqlConstraint {
  node: Term,
  select: ParsedQuery,
  message: Option<String>,
}

/// Read the constraints declared on shape `s` (`path`: its `sh:path`), with
/// the custom `components` of the shapes graph.
pub(crate) fn parse(
  g: &Graph,
  s: NamedOrBlankNodeRef<'_>,
  path: Option<&Path>,
  components: &[ComponentDef],
) -> Result<Vec<Constraint>, String> {
  let objects = |p: NamedNodeRef<'_>| g.objects_for_subject_predicate(s, p).collect::<Vec<_>>();
  let first = |p: NamedNodeRef<'_>| g.object_for_subject_predicate(s, p);
  let iri = |p: NamedNodeRef<'_>, t: TermRef<'_>| match t {
    TermRef::NamedNode(n) => Ok(n.into_owned()),
    other => Err(format!("{p} expects an IRI, got {other}")),
  };
  let count = |p: NamedNodeRef<'_>, t: TermRef<'_>| match t {
    TermRef::Literal(l) => l.value().parse::<u64>().map_err(|_| format!("{p} expects a non-negative integer, got {l}")),
    other => Err(format!("{p} expects a non-negative integer, got {other}")),
  };
  let list = |t: TermRef<'_>| read_list(g, t).map_err(|e| e.to_string());

  let mut out = Vec::new();
  for o in objects(sh::CLASS) {
    out.push(Constraint::Class(o.into_owned()));
  }
  for o in objects(sh::DATATYPE) {
    out.push(Constraint::Datatype(iri(sh::DATATYPE, o)?));
  }
  for o in objects(sh::NODE_KIND) {
    let kind = iri(sh::NODE_KIND, o)?;
    out.push(Constraint::NodeKind(NodeKind::from_iri(kind.as_ref()).ok_or(format!("unknown node kind {kind}"))?));
  }
  for o in objects(sh::MIN_COUNT) {
    out.push(Constraint::MinCount(count(sh::MIN_COUNT, o)?));
  }
  for o in objects(sh::MAX_COUNT) {
    out.push(Constraint::MaxCount(count(sh::MAX_COUNT, o)?));
  }
  for (p, kind) in [
    (sh::MIN_EXCLUSIVE, RangeKind::MinExclusive),
    (sh::MIN_INCLUSIVE, RangeKind::MinInclusive),
    (sh::MAX_EXCLUSIVE, RangeKind::MaxExclusive),
    (sh::MAX_INCLUSIVE, RangeKind::MaxInclusive),
  ] {
    for o in objects(p) {
      out.push(Constraint::Range(kind, o.into_owned()));
    }
  }
  for o in objects(sh::MIN_LENGTH) {
    out.push(Constraint::MinLength(count(sh::MIN_LENGTH, o)?));
  }
  for o in objects(sh::MAX_LENGTH) {
    out.push(Constraint::MaxLength(count(sh::MAX_LENGTH, o)?));
  }
  let flags = match first(sh::FLAGS) {
    Some(TermRef::Literal(l)) => l.value().to_owned(),
    _ => String::new(),
  };
  for o in objects(sh::PATTERN) {
    let TermRef::Literal(l) = o else { return Err(format!("sh:pattern expects a string, got {o}")) };
    out.push(Constraint::Pattern(build_regex(l.value(), &flags)?));
  }
  for o in objects(sh::LANGUAGE_IN) {
    let tags = list(o)?
      .into_iter()
      .map(|t| match t {
        Term::Literal(l) => Ok(l.value().to_owned()),
        other => Err(format!("sh:languageIn expects strings, got {other}")),
      })
      .collect::<Result<_, _>>()?;
    out.push(Constraint::LanguageIn(tags));
  }
  if objects(sh::UNIQUE_LANG).into_iter().any(is_true) {
    out.push(Constraint::UniqueLang);
  }
  for (p, make) in [
    (sh::EQUALS, Constraint::Equals as fn(NamedNode) -> Constraint),
    (sh::DISJOINT, Constraint::Disjoint),
    (sh::LESS_THAN, Constraint::LessThan),
    (sh::LESS_THAN_OR_EQUALS, Constraint::LessThanOrEquals),
  ] {
    for o in objects(p) {
      out.push(make(iri(p, o)?));
    }
  }
  for o in objects(sh::NOT) {
    out.push(Constraint::Not(o.into_owned()));
  }
  for (p, make) in [
    (sh::AND, Constraint::And as fn(Vec<Term>) -> Constraint),
    (sh::OR, Constraint::Or),
    (sh::XONE, Constraint::Xone),
  ] {
    for o in objects(p) {
      out.push(make(list(o)?));
    }
  }
  for o in objects(sh::NODE) {
    out.push(Constraint::Node(o.into_owned()));
  }
  for o in objects(sh::PROPERTY) {
    out.push(Constraint::Property(o.into_owned()));
  }
  let qualified_min = first(sh::QUALIFIED_MIN_COUNT).map(|o| count(sh::QUALIFIED_MIN_COUNT, o)).transpose()?;
  let qualified_max = first(sh::QUALIFIED_MAX_COUNT).map(|o| count(sh::QUALIFIED_MAX_COUNT, o)).transpose()?;
  if qualified_min.is_some() || qualified_max.is_some() {
    let disjoint = first(sh::QUALIFIED_VALUE_SHAPES_DISJOINT).is_some_and(is_true);
    for o in objects(sh::QUALIFIED_VALUE_SHAPE) {
      let siblings = if disjoint { sibling_shapes(g, s, o) } else { Vec::new() };
      out.push(Constraint::Qualified { shape: o.into_owned(), min: qualified_min, max: qualified_max, siblings });
    }
  }
  if objects(sh::CLOSED).into_iter().any(is_true) {
    // Only direct predicate paths of the shape's own property shapes count.
    let mut allowed: HashSet<NamedNode> = objects(sh::PROPERTY)
      .into_iter()
      .filter_map(as_subject)
      .filter_map(|ps| match g.object_for_subject_predicate(ps, sh::PATH) {
        Some(TermRef::NamedNode(p)) => Some(p.into_owned()),
        _ => None,
      })
      .collect();
    if let Some(ignored) = first(sh::IGNORED_PROPERTIES) {
      for t in list(ignored)? {
        allowed.insert(iri(sh::IGNORED_PROPERTIES, t.as_ref())?);
      }
    }
    out.push(Constraint::Closed { allowed });
  }
  for o in objects(sh::HAS_VALUE) {
    out.push(Constraint::HasValue(o.into_owned()));
  }
  for o in objects(sh::IN) {
    out.push(Constraint::In(list(o)?));
  }
  // A deactivated shape is never evaluated: its SPARQL (a `$PATH` on a node
  // shape included) is not parsed either.
  if !is_deactivated(g, s) {
    parse_sparql(g, s, path, &mut out)?;
    parse_custom(g, s, path, components, &mut out)?;
  }
  Ok(out)
}

/// The active `sh:sparql` constraints of `s`, `$PATH` substituted.
fn parse_sparql(
  g: &Graph,
  s: NamedOrBlankNodeRef<'_>,
  path: Option<&Path>,
  out: &mut Vec<Constraint>,
) -> Result<(), String> {
  for o in g.objects_for_subject_predicate(s, sh::SPARQL) {
    let Some(c) = as_subject(o) else {
      return Err(format!("sh:sparql expects a node, got {o}"));
    };
    if is_deactivated(g, c) {
      continue;
    }
    let Some(TermRef::Literal(text)) = g.object_for_subject_predicate(c, sh::SELECT) else {
      return Err(format!("sh:sparql {o}: needs a sh:select string"));
    };
    let mut select = sparql::parse_query(g, c, text.value()).map_err(|e| format!("sh:sparql {o}: {e}"))?;
    select.query = sparql::with_path(&select, path).map_err(|e| format!("sh:sparql {o}: {e}"))?;
    if !sparql::projection(&select.query).contains(&sparql::this_var()) {
      return Err(format!("sh:sparql {o}: sh:select must project $this"));
    }
    let message = preferred_message(g, c).0;
    out.push(Constraint::Sparql(Box::new(SparqlConstraint { node: o.into_owned(), select, message })));
  }
  Ok(())
}

/// The custom components `s` uses (SHACL 6.2): a value for every mandatory
/// parameter, and a validator for its kind (property shapes:
/// `sh:propertyValidator`, node shapes: `sh:nodeValidator`, else
/// `sh:validator`). One constraint per combination of parameter values.
fn parse_custom(
  g: &Graph,
  s: NamedOrBlankNodeRef<'_>,
  path: Option<&Path>,
  components: &[ComponentDef],
  out: &mut Vec<Constraint>,
) -> Result<(), String> {
  'cc: for cc in components {
    let specific = if path.is_some() { &cc.property_validator } else { &cc.node_validator };
    let Some(v) = specific.as_ref().or(cc.validator.as_ref()) else {
      continue;
    };
    // ponytail: cross product, exponential in multi-valued params; cap if shapes ever carry many.
    let mut combos: Vec<Vec<(Variable, Term)>> = vec![Vec::new()];
    for p in &cc.params {
      let values: Vec<Term> = g.objects_for_subject_predicate(s, &p.path).map(TermRef::into_owned).collect();
      match (values.is_empty(), p.optional) {
        (true, true) => continue,
        (true, false) => continue 'cc,
        _ => {}
      }
      combos = combos
        .into_iter()
        .flat_map(|c| {
          values.iter().map(move |x| {
            let mut c = c.clone();
            c.push((p.var.clone(), x.clone()));
            c
          })
        })
        .collect();
    }
    let query = sparql::with_path(&v.body, path).map_err(|e| format!("{}: {e}", cc.iri))?;
    let message = v.message.clone().or_else(|| cc.message.clone());
    for bindings in combos {
      out.push(Constraint::Custom(Box::new(CustomConstraint {
        component: cc.iri.clone(),
        validator: v.node.clone(),
        query: query.clone(),
        ask: v.ask,
        bindings,
        message: message.clone(),
      })));
    }
  }
  Ok(())
}

/// The lexical `"true"` rule of SHACL boolean parameters (`sh:closed`,
/// `sh:uniqueLang`, `sh:deactivated`, ...): the one place it is written.
pub fn is_true(t: TermRef<'_>) -> bool {
  matches!(t, TermRef::Literal(l) if l.value() == "true")
}

/// One list, three products: the enum, `ALL` and `predicate()`. A component
/// is added in exactly one place, so `ALL` cannot miss a variant and
/// `predicate()` cannot lack an arm.
macro_rules! components {
  ($($v:ident => $p:ident),* $(,)?) => {
    /// One constraint component without its parameters: the public view of
    /// [`Constraint`], for form derivers that classify components without
    /// parsing them. A new `Constraint` variant fails the exhaustive
    /// `Constraint::kind` under `cargo test`; a new `Component` fails every
    /// exhaustive consumer (dolfin-form-ir `capability::treatment`).
    #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
    pub enum Component { $($v),* }
    impl Component {
      /// Every component, in `parse` order.
      pub const ALL: &'static [Component] = &[$(Component::$v),*];
      /// The parameter predicate `parse` keys the component on.
      pub fn predicate(self) -> NamedNodeRef<'static> {
        match self { $(Component::$v => sh::$p),* }
      }
    }
  };
}

components! {
  Class => CLASS, Datatype => DATATYPE, NodeKind => NODE_KIND, MinCount => MIN_COUNT, MaxCount => MAX_COUNT,
  MinExclusive => MIN_EXCLUSIVE, MinInclusive => MIN_INCLUSIVE, MaxExclusive => MAX_EXCLUSIVE,
  MaxInclusive => MAX_INCLUSIVE, MinLength => MIN_LENGTH, MaxLength => MAX_LENGTH, Pattern => PATTERN,
  LanguageIn => LANGUAGE_IN, UniqueLang => UNIQUE_LANG, Equals => EQUALS, Disjoint => DISJOINT,
  LessThan => LESS_THAN, LessThanOrEquals => LESS_THAN_OR_EQUALS, Not => NOT, And => AND, Or => OR,
  Xone => XONE, Node => NODE, Property => PROPERTY, QualifiedValueShape => QUALIFIED_VALUE_SHAPE,
  Closed => CLOSED, HasValue => HAS_VALUE, In => IN, Sparql => SPARQL,
}

/// Does shape `s` declare component `c`? The presence rules of [`parse`],
/// without value parsing, so it never fails on a malformed value (a form
/// deriver reports those instead of refusing them).
/// - `Closed`, `UniqueLang`: some object is the literal "true".
/// - `Sparql`: some object is not a deactivated node; a literal object counts
///   (`parse` rejects it).
///
/// Custom components (SHACL 6) are not a `Component`: a form deriver finds
/// them from the `sh:ConstraintComponent` parameters itself.
/// - `QualifiedValueShape`: the predicate alone, counts not required
///   (conservative: `parse` ignores a qualified shape without counts).
/// - otherwise: the predicate has an object.
pub fn declared(g: &Graph, s: NamedOrBlankNodeRef<'_>, c: Component) -> bool {
  let mut objs = g.objects_for_subject_predicate(s, c.predicate());
  match c {
    Component::Closed | Component::UniqueLang => objs.any(is_true),
    Component::Sparql => objs.any(|o| as_subject(o).is_none_or(|n| !is_deactivated(g, n))),
    _ => objs.next().is_some(),
  }
}

/// First active SPARQL feature among the shapes reachable from `s` (not `s`
/// itself) through [`sh::SHAPE_VALUED`] objects and [`sh::SHAPE_LIST_VALUED`]
/// members: `Some(sh::SPARQL)` for an active `sh:sparql`, `Some(sh::RULE)` for
/// an `sh:rule`. `skip`: predicates not followed out of `s` (the caller
/// derives those shapes itself). Deactivated shapes are skipped with their
/// subtrees; an unreadable list counts as empty. Past `limit` visited nodes it
/// answers `Some(sh::SPARQL)` (conservative).
///
/// Custom constraint components are not detected: there is no graph-wide
/// component list here, and the return type names only `sh:` terms.
/// dolfin-form-ir reports them one level deep (`custom_params`).
// ponytail: return sh:ConstraintComponent for a reached shape with a custom
// parameter value if nested custom use must be reported.
pub fn reaches_sparql(
  g: &Graph,
  s: NamedOrBlankNodeRef<'_>,
  skip: &[NamedNodeRef<'_>],
  limit: usize,
) -> Option<NamedNodeRef<'static>> {
  let children = |s: NamedOrBlankNodeRef<'_>, skip: &[NamedNodeRef<'_>]| {
    let mut out: Vec<Term> = Vec::new();
    for &p in sh::SHAPE_VALUED.iter().filter(|p| !skip.contains(p)) {
      out.extend(g.objects_for_subject_predicate(s, p).map(TermRef::into_owned));
    }
    for &p in sh::SHAPE_LIST_VALUED.iter().filter(|p| !skip.contains(p)) {
      for head in g.objects_for_subject_predicate(s, p) {
        out.extend(read_list(g, head).unwrap_or_default());
      }
    }
    out
  };
  let mut seen = HashSet::new();
  let mut work = children(s, skip);
  while let Some(t) = work.pop() {
    let Some(n) = as_subject(t.as_ref()) else { continue };
    if is_deactivated(g, n) || !seen.insert(t.clone()) {
      continue;
    }
    if seen.len() > limit || declared(g, n, Component::Sparql) {
      return Some(sh::SPARQL);
    }
    if g.object_for_subject_predicate(n, sh::RULE).is_some() {
      return Some(sh::RULE);
    }
    work.extend(children(n, &[]));
  }
  None
}

/// `sh:property/sh:qualifiedValueShape` of every parent of `s`, minus `own`
/// (SHACL 4.7.3).
pub fn sibling_shapes(g: &Graph, s: NamedOrBlankNodeRef<'_>, own: TermRef<'_>) -> Vec<Term> {
  let mut out = Vec::new();
  for parent in g.subjects_for_predicate_object(sh::PROPERTY, s) {
    for ps in g.objects_for_subject_predicate(parent, sh::PROPERTY).filter_map(as_subject) {
      for q in g.objects_for_subject_predicate(ps, sh::QUALIFIED_VALUE_SHAPE) {
        if q != own && !out.iter().any(|t: &Term| t.as_ref() == q) {
          out.push(q.into_owned());
        }
      }
    }
  }
  out
}

/// XPath-style regex with SHACL flags (`i`, `m`, `s`, `x`, `q`).
fn build_regex(pattern: &str, flags: &str) -> Result<Regex, String> {
  let mut inline: String = flags.chars().filter(|c| "imsx".contains(*c)).collect();
  let pattern = if flags.contains('q') { regex::escape(pattern) } else { pattern.to_owned() };
  if !inline.is_empty() {
    inline = format!("(?{inline})");
  }
  Regex::new(&format!("{inline}{pattern}")).map_err(|e| format!("invalid sh:pattern {pattern:?}: {e}"))
}

/// `langMatches` with a basic language range (RFC 4647).
fn lang_matches(tag: &str, range: &str) -> bool {
  range == "*"
    || tag.eq_ignore_ascii_case(range)
    || (tag.len() > range.len()
      && tag.as_bytes()[range.len()] == b'-'
      && tag[..range.len()].eq_ignore_ascii_case(range))
}

fn lexical(t: &Term) -> Option<&str> {
  match t {
    Term::NamedNode(n) => Some(n.as_str()),
    Term::Literal(l) => Some(l.value()),
    _ => None,
  }
}

macro_rules! c {
  ($local:literal) => {
    NamedNodeRef::new_unchecked(concat!("http://www.w3.org/ns/shacl#", $local))
  };
}

impl Constraint {
  fn component(&self) -> NamedNodeRef<'_> {
    match self {
      Constraint::Class(_) => c!("ClassConstraintComponent"),
      Constraint::Datatype(_) => c!("DatatypeConstraintComponent"),
      Constraint::NodeKind(_) => c!("NodeKindConstraintComponent"),
      Constraint::MinCount(_) => c!("MinCountConstraintComponent"),
      Constraint::MaxCount(_) => c!("MaxCountConstraintComponent"),
      Constraint::Range(RangeKind::MinExclusive, _) => c!("MinExclusiveConstraintComponent"),
      Constraint::Range(RangeKind::MinInclusive, _) => c!("MinInclusiveConstraintComponent"),
      Constraint::Range(RangeKind::MaxExclusive, _) => c!("MaxExclusiveConstraintComponent"),
      Constraint::Range(RangeKind::MaxInclusive, _) => c!("MaxInclusiveConstraintComponent"),
      Constraint::MinLength(_) => c!("MinLengthConstraintComponent"),
      Constraint::MaxLength(_) => c!("MaxLengthConstraintComponent"),
      Constraint::Pattern(_) => c!("PatternConstraintComponent"),
      Constraint::LanguageIn(_) => c!("LanguageInConstraintComponent"),
      Constraint::UniqueLang => c!("UniqueLangConstraintComponent"),
      Constraint::Equals(_) => c!("EqualsConstraintComponent"),
      Constraint::Disjoint(_) => c!("DisjointConstraintComponent"),
      Constraint::LessThan(_) => c!("LessThanConstraintComponent"),
      Constraint::LessThanOrEquals(_) => c!("LessThanOrEqualsConstraintComponent"),
      Constraint::Not(_) => c!("NotConstraintComponent"),
      Constraint::And(_) => c!("AndConstraintComponent"),
      Constraint::Or(_) => c!("OrConstraintComponent"),
      Constraint::Xone(_) => c!("XoneConstraintComponent"),
      Constraint::Node(_) => c!("NodeConstraintComponent"),
      Constraint::Property(_) => c!("PropertyConstraintComponent"),
      Constraint::Qualified { min: Some(_), .. } => c!("QualifiedMinCountConstraintComponent"),
      Constraint::Qualified { .. } => c!("QualifiedMaxCountConstraintComponent"),
      Constraint::Closed { .. } => c!("ClosedConstraintComponent"),
      Constraint::HasValue(_) => c!("HasValueConstraintComponent"),
      Constraint::In(_) => c!("InConstraintComponent"),
      Constraint::Sparql(_) => c!("SPARQLConstraintComponent"),
      Constraint::Custom(c) => c.component.as_ref(),
    }
  }

  /// Exhaustive, no `_` arm: a new variant is a compile error here (under
  /// `cargo test`), which forces its `components!` entry. `None`: a custom
  /// component, which is not a `Component`.
  #[cfg(test)]
  fn kind(&self) -> Option<Component> {
    use Component as C;
    match self {
      Constraint::Class(_) => Some(C::Class),
      Constraint::Datatype(_) => Some(C::Datatype),
      Constraint::NodeKind(_) => Some(C::NodeKind),
      Constraint::MinCount(_) => Some(C::MinCount),
      Constraint::MaxCount(_) => Some(C::MaxCount),
      Constraint::Range(RangeKind::MinExclusive, _) => Some(C::MinExclusive),
      Constraint::Range(RangeKind::MinInclusive, _) => Some(C::MinInclusive),
      Constraint::Range(RangeKind::MaxExclusive, _) => Some(C::MaxExclusive),
      Constraint::Range(RangeKind::MaxInclusive, _) => Some(C::MaxInclusive),
      Constraint::MinLength(_) => Some(C::MinLength),
      Constraint::MaxLength(_) => Some(C::MaxLength),
      Constraint::Pattern(_) => Some(C::Pattern),
      Constraint::LanguageIn(_) => Some(C::LanguageIn),
      Constraint::UniqueLang => Some(C::UniqueLang),
      Constraint::Equals(_) => Some(C::Equals),
      Constraint::Disjoint(_) => Some(C::Disjoint),
      Constraint::LessThan(_) => Some(C::LessThan),
      Constraint::LessThanOrEquals(_) => Some(C::LessThanOrEquals),
      Constraint::Not(_) => Some(C::Not),
      Constraint::And(_) => Some(C::And),
      Constraint::Or(_) => Some(C::Or),
      Constraint::Xone(_) => Some(C::Xone),
      Constraint::Node(_) => Some(C::Node),
      Constraint::Property(_) => Some(C::Property),
      Constraint::Qualified { .. } => Some(C::QualifiedValueShape),
      Constraint::Closed { .. } => Some(C::Closed),
      Constraint::HasValue(_) => Some(C::HasValue),
      Constraint::In(_) => Some(C::In),
      Constraint::Sparql(_) => Some(C::Sparql),
      Constraint::Custom(_) => None,
    }
  }

  /// Readable default message, used when the shape has no `sh:message`.
  /// `name` renders a referenced shape (see [`shape_name`]).
  fn describe(&self, name: &dyn Fn(&Term) -> String) -> String {
    let terms = |ts: &[Term]| ts.iter().map(term_name).collect::<Vec<_>>().join(", ");
    let names = |ts: &[Term], sep: &str| ts.iter().map(|s| group(name(s))).collect::<Vec<_>>().join(sep);
    match self {
      Constraint::Class(c) => format!("Value is not an instance of {}", term_name(c)),
      Constraint::Datatype(d) => {
        format!("Value is not a well-formed literal of datatype {}", iri_local_or_self(d.as_str()))
      }
      Constraint::NodeKind(k) => format!("Value does not have node kind {k:?}"),
      Constraint::MinCount(n) => format!("Fewer than {n} values"),
      Constraint::MaxCount(n) => format!("More than {n} values"),
      Constraint::Range(kind, b) => {
        let op = match kind {
          RangeKind::MinExclusive => ">",
          RangeKind::MinInclusive => ">=",
          RangeKind::MaxExclusive => "<",
          RangeKind::MaxInclusive => "<=",
        };
        format!("Value is not {op} {b}")
      }
      Constraint::MinLength(n) => format!("Value is shorter than {n} characters"),
      Constraint::MaxLength(n) => format!("Value is longer than {n} characters"),
      Constraint::Pattern(r) => format!("Value does not match pattern {:?}", r.as_str()),
      Constraint::LanguageIn(tags) => format!("Language tag is not one of {}", tags.join(", ")),
      Constraint::UniqueLang => "Language tag used more than once".into(),
      Constraint::Equals(p) => format!("Value sets differ from those of {p}"),
      Constraint::Disjoint(p) => format!("Value also occurs as a value of {p}"),
      Constraint::LessThan(p) => format!("Value is not < the values of {p}"),
      Constraint::LessThanOrEquals(p) => format!("Value is not <= the values of {p}"),
      Constraint::Not(s) => format!("Value is {}, which it must not", name(s)),
      Constraint::And(ss) => format!("Value does not conform to {}", names(ss, " and ")),
      Constraint::Or(ss) => format!("Value is not {}", names(ss, " or ")),
      Constraint::Xone(ss) => format!("Value does not conform to exactly one of {}", names(ss, ", ")),
      Constraint::Node(s) | Constraint::Property(s) => {
        format!("Value does not conform to {}", name(s))
      }
      Constraint::Qualified { shape, .. } => {
        format!("Wrong number of values conforming to {}", name(shape))
      }
      Constraint::Closed { .. } => "Predicate is not allowed (closed shape)".into(),
      Constraint::HasValue(v) => format!("Missing expected value {}", term_name(v)),
      Constraint::In(vs) => format!("Value is not one of {}", terms(vs)),
      Constraint::Sparql(c) => format!("SPARQL constraint {} has a solution", c.node),
      Constraint::Custom(c) => {
        format!("Value violates {}", iri_local_or_self(c.component.as_str()))
      }
    }
  }

  /// Noun phrase for what this constraint accepts ("Person", "not Intern"),
  /// or `None` when it has no short reading (counts, paths, SPARQL...).
  fn phrase(&self, shapes: &ShapesGraph, depth: usize) -> Option<String> {
    let all = |ts: &[Term], sep: &str| {
      ts.iter().map(|s| shape_phrase(shapes, s, depth).map(group)).collect::<Option<Vec<_>>>().map(|v| v.join(sep))
    };
    Some(match self {
      Constraint::Class(c) => term_name(c),
      Constraint::Datatype(d) => iri_local_or_self(d.as_str()).to_owned(),
      Constraint::NodeKind(k) => format!("{k:?}"),
      Constraint::Not(s) => format!("not {}", group(shape_phrase(shapes, s, depth)?)),
      Constraint::And(ss) => all(ss, " and ")?,
      Constraint::Or(ss) => all(ss, " or ")?,
      Constraint::Xone(ss) => format!("exactly one of {}", all(ss, ", ")?),
      Constraint::Node(s) => shape_phrase(shapes, s, depth)?,
      Constraint::HasValue(v) => term_name(v),
      Constraint::In(vs) => format!("one of {}", vs.iter().map(term_name).collect::<Vec<_>>().join(", ")),
      // Its `sh:message`, unless a `{?var}` template that needs a solution.
      Constraint::Sparql(c) => c.message.clone().filter(|m| !m.contains('{'))?,
      _ => return None,
    })
  }

  /// Validate `values` (the value nodes of `focus` for `shape`) and push one
  /// result per failure into `out`.
  pub(crate) fn evaluate(
    &self,
    v: &mut Validator<'_>,
    shape: &Shape,
    focus: &Term,
    values: &[Term],
    out: &mut Vec<ValidationResult>,
  ) {
    let shapes = v.shapes;
    let default = std::cell::OnceCell::new();
    let default = || default.get_or_init(|| self.describe(&|s| shape_name(shapes, s))).clone();
    let result = |component: NamedNodeRef<'_>, path: Option<Path>, value: Option<Term>| ValidationResult {
      focus_node: focus.clone(),
      result_path: path,
      value,
      source_shape: shape.id.clone(),
      source_constraint_component: component.into_owned(),
      result_severity: shape.severity.clone(),
      message: Some(shape.message.clone().unwrap_or_else(default)),
      messages: shape.messages.clone(),
    };
    let fail = |value: Option<&Term>| result(self.component(), shape.path.clone(), value.cloned());
    // A SPARQL result; `filled`: its message template, substituted.
    let solution = |path: Option<Path>, value: Option<Term>, filled: Option<String>| {
      // ponytail: the substituted template is untagged, so the tag of a tagged
      // sh:sparql message is lost; keep one entry per tagged template if that matters.
      let messages = filled.iter().map(|m| (None, m.clone())).collect();
      ValidationResult {
        messages,
        message: Some(filled.unwrap_or_else(default)),
        ..result(self.component(), path, value)
      }
    };
    // One result per solution of a SELECT: `?path` overrides the shape's
    // path, `?value` is the value (the focus node on a node shape).
    let select_results = |sparql: &sparql::Sparql,
                          out: &mut Vec<ValidationResult>,
                          query: &spargebra::Query,
                          bindings: &[(Variable, Term)],
                          template: Option<&String>|
     -> Result<(), String> {
      for row in sparql.select_with(query, bindings)? {
        let path = match row.get("path") {
          Some(Term::NamedNode(p)) => Some(Path::Predicate(p.clone())),
          _ => shape.path.clone(),
        };
        let value = row.get("value").cloned().or_else(|| shape.path.is_none().then(|| focus.clone()));
        out.push(solution(path, value, template.map(|t| fill(t, row.iter()))));
      }
      Ok(())
    };
    // Pushes a result for every value node failing `ok`.
    let each = |out: &mut Vec<ValidationResult>, ok: &mut dyn FnMut(&Term) -> bool| {
      for value in values {
        if !ok(value) {
          out.push(fail(Some(value)));
        }
      }
    };
    let data = v.data;
    let others = |p: &NamedNode| -> Vec<Term> {
      match as_subject(focus.as_ref()) {
        Some(s) => data.objects_for_subject_predicate(s, p).map(TermRef::into_owned).collect(),
        None => Vec::new(),
      }
    };

    match self {
      Constraint::Class(c) => each(out, &mut |t| v.is_instance(t, c)),
      Constraint::Datatype(dt) => {
        each(out, &mut |t| matches!(t, Term::Literal(l) if l.datatype() == dt.as_ref() && is_well_formed(l)))
      }
      Constraint::NodeKind(k) => each(out, &mut |t| k.matches(t)),
      Constraint::MinCount(n) => {
        if (values.len() as u64) < *n {
          out.push(fail(None));
        }
      }
      Constraint::MaxCount(n) => {
        if (values.len() as u64) > *n {
          out.push(fail(None));
        }
      }
      Constraint::Range(kind, bound) => each(out, &mut |t| {
        use std::cmp::Ordering::*;
        matches!(
          (kind, compare(t, bound)),
          (RangeKind::MinExclusive, Some(Greater))
            | (RangeKind::MinInclusive, Some(Greater | Equal))
            | (RangeKind::MaxExclusive, Some(Less))
            | (RangeKind::MaxInclusive, Some(Less | Equal))
        )
      }),
      Constraint::MinLength(n) => each(out, &mut |t| lexical(t).is_some_and(|s| s.chars().count() as u64 >= *n)),
      Constraint::MaxLength(n) => each(out, &mut |t| lexical(t).is_some_and(|s| s.chars().count() as u64 <= *n)),
      Constraint::Pattern(re) => each(out, &mut |t| lexical(t).is_some_and(|s| re.is_match(s))),
      Constraint::LanguageIn(ranges) => each(
        out,
        &mut |t| matches!(t, Term::Literal(l) if l.language().is_some_and(|tag| ranges.iter().any(|r| lang_matches(tag, r)))),
      ),
      Constraint::UniqueLang => {
        let mut counts: HashMap<String, usize> = HashMap::new();
        let mut order = Vec::new();
        for t in values {
          if let Term::Literal(l) = t
            && let Some(tag) = l.language()
          {
            let n = counts.entry(tag.to_ascii_lowercase()).or_insert_with(|| {
              order.push(tag.to_ascii_lowercase());
              0
            });
            *n += 1;
          }
        }
        for tag in order {
          if counts[&tag] > 1 {
            out.push(fail(None));
          }
        }
      }
      Constraint::Equals(p) => {
        let others = others(p);
        each(out, &mut |t| others.contains(t));
        for o in &others {
          if !values.contains(o) {
            out.push(fail(Some(o)));
          }
        }
      }
      Constraint::Disjoint(p) => {
        let others = others(p);
        each(out, &mut |t| !others.contains(t));
      }
      Constraint::LessThan(p) | Constraint::LessThanOrEquals(p) => {
        use std::cmp::Ordering::*;
        let strict = matches!(self, Constraint::LessThan(_));
        let others = others(p);
        for value in values {
          for o in &others {
            let ok = matches!(compare(value, o), Some(Less)) || (!strict && matches!(compare(value, o), Some(Equal)));
            if !ok {
              out.push(fail(Some(value)));
            }
          }
        }
      }
      Constraint::Not(s) => each(out, &mut |t| !v.conforms(t, s)),
      Constraint::And(ss) => each(out, &mut |t| ss.iter().all(|s| v.conforms(t, s))),
      Constraint::Or(ss) => each(out, &mut |t| ss.iter().any(|s| v.conforms(t, s))),
      Constraint::Xone(ss) => each(out, &mut |t| ss.iter().filter(|s| v.conforms(t, s)).count() == 1),
      Constraint::Node(s) => each(out, &mut |t| v.conforms(t, s)),
      Constraint::Property(s) => {
        for value in values {
          v.validate_shape(s, value, out);
        }
      }
      Constraint::Qualified { shape: q, min, max, siblings } => {
        let n = values
          .iter()
          .filter(|t| v.conforms(t, q) && !siblings.iter().any(|s| v.conforms(t, s)))
          .count() as u64;
        if min.is_some_and(|m| n < m) {
          out.push(result(c!("QualifiedMinCountConstraintComponent"), shape.path.clone(), None));
        }
        if max.is_some_and(|m| n > m) {
          out.push(result(c!("QualifiedMaxCountConstraintComponent"), shape.path.clone(), None));
        }
      }
      Constraint::Closed { allowed } => {
        for value in values {
          let Some(s) = as_subject(value.as_ref()) else { continue };
          for t in data.triples_for_subject(s) {
            if !allowed.contains(&t.predicate.into_owned()) {
              let path = Some(Path::Predicate(t.predicate.into_owned()));
              out.push(result(self.component(), path, Some(t.object.into_owned())));
            }
          }
        }
      }
      Constraint::HasValue(x) => {
        if !values.contains(x) {
          out.push(fail(None));
        }
      }
      Constraint::In(list) => each(out, &mut |t| list.contains(t)),
      Constraint::Sparql(c) => {
        let sparql = v.sparql.as_ref().expect("engine built for sh:sparql");
        let template = c.message.as_ref().or(shape.message.as_ref());
        let this = [(sparql::this_var(), focus.clone())];
        if let Err(reason) = select_results(sparql, out, &c.select.query, &this, template) {
          v.error.get_or_insert(crate::ShaclError::Sparql { node: c.node.to_string(), reason });
        }
      }
      Constraint::Custom(c) => {
        let sparql = v.sparql.as_ref().expect("engine built for custom components");
        let template = c.message.as_ref().or(shape.message.as_ref());
        let mut bindings = c.bindings.clone();
        bindings.push((sparql::this_var(), focus.clone()));
        let run = if c.ask {
          // One ASK per value node (the focus node on a node shape).
          values.iter().try_for_each(|x| {
            let mut b = bindings.clone();
            b.push((sparql::value_var(), x.clone()));
            if !sparql.ask_with(&c.query, &b)? {
              let filled = template.map(|t| fill(t, b.iter().map(|(v, t)| (v, t))));
              out.push(solution(shape.path.clone(), Some(x.clone()), filled));
            }
            Ok(())
          })
        } else {
          select_results(sparql, out, &c.query, &bindings, template)
        };
        if let Err(reason) = run {
          v.error.get_or_insert(crate::ShaclError::Sparql { node: c.validator.to_string(), reason });
        }
      }
    }
  }
}

/// `t` with its `{?var}` / `{$var}` placeholders replaced by `bindings`.
fn fill<'a>(t: &str, bindings: impl IntoIterator<Item = (&'a Variable, &'a Term)>) -> String {
  bindings.into_iter().fold(t.to_owned(), |m, (var, term)| {
    let text = match term {
      Term::NamedNode(n) => n.as_str().to_owned(),
      Term::Literal(l) => l.value().to_owned(),
      other => other.to_string(),
    };
    m.replace(&format!("{{?{}}}", var.as_str()), &text).replace(&format!("{{${}}}", var.as_str()), &text)
  })
}

/// Max nesting rendered by [`shape_phrase`]; deeper (or cyclic) shapes fall
/// back to their id.
const MAX_PHRASE_DEPTH: usize = 4;

/// How a message names the shape `s`: its constraints read as a phrase
/// ("Person or Company"), else its local name, else "a nested shape": a
/// blank node's id means nothing to a reader and changes on every load.
pub(crate) fn shape_name(shapes: &ShapesGraph, s: &Term) -> String {
  shape_phrase(shapes, s, 0).unwrap_or_else(|| match s {
    Term::NamedNode(n) => iri_local_or_self(n.as_str()).to_owned(),
    _ => "a nested shape".to_owned(),
  })
}

/// Phrase for a node shape all of whose constraints have one, joined by "and".
// ponytail: local names only, two classes sharing one in different namespaces
// read the same; qualify with a prefix if that ever matters.
fn shape_phrase(shapes: &ShapesGraph, s: &Term, depth: usize) -> Option<String> {
  if depth >= MAX_PHRASE_DEPTH {
    return None;
  }
  let shape = &shapes.shapes[*shapes.index.get(s)?];
  if shape.path.is_some() || shape.constraints.is_empty() {
    return None;
  }
  let parts = shape.constraints.iter().map(|c| c.phrase(shapes, depth + 1)).collect::<Option<Vec<_>>>()?;
  Some(if parts.len() == 1 { parts.concat() } else { parts.into_iter().map(group).collect::<Vec<_>>().join(" and ") })
}

/// Parenthesize a compound phrase nested in another.
fn group(p: String) -> String {
  if p.contains(" or ") || p.contains(" and ") { format!("({p})") } else { p }
}

fn term_name(t: &Term) -> String {
  match t {
    Term::NamedNode(n) => iri_local_or_self(n.as_str()).to_owned(),
    Term::Literal(l) => format!("{:?}", l.value()),
    other => other.to_string(),
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  const PFX: &str = "@prefix ex: <http://ex/> . @prefix sh: <http://www.w3.org/ns/shacl#> . ";
  const SELECT: &str = r#"[ sh:select "SELECT $this WHERE { }" ]"#;

  /// One minimal valid object (plus any extra triples) per component.
  fn table() -> Vec<(Component, String)> {
    use Component as C;
    let t = [
      (C::Class, "ex:A"),
      (C::Datatype, "ex:D"),
      (C::NodeKind, "sh:IRI"),
      (C::MinCount, "1"),
      (C::MaxCount, "1"),
      (C::MinExclusive, "1"),
      (C::MinInclusive, "1"),
      (C::MaxExclusive, "1"),
      (C::MaxInclusive, "1"),
      (C::MinLength, "3"),
      (C::MaxLength, "3"),
      (C::Pattern, "\"^a\""),
      (C::LanguageIn, "( \"en\" )"),
      (C::UniqueLang, "true"),
      (C::Equals, "ex:p"),
      (C::Disjoint, "ex:p"),
      (C::LessThan, "ex:p"),
      (C::LessThanOrEquals, "ex:p"),
      (C::Not, "ex:N"),
      (C::And, "( ex:N )"),
      (C::Or, "( ex:N )"),
      (C::Xone, "( ex:N )"),
      (C::Node, "ex:N"),
      (C::Property, "[ sh:path ex:p ]"),
      (C::QualifiedValueShape, "[ sh:class ex:A ] ; sh:qualifiedMinCount 1"),
      (C::Closed, "true"),
      (C::HasValue, "ex:v"),
      (C::In, "( ex:v )"),
      (C::Sparql, SELECT),
    ];
    t.into_iter().map(|(c, o)| (c, o.to_owned())).collect()
  }

  fn shape(body: &str) -> Graph {
    crate::parse_turtle(&format!("{PFX} ex:S a sh:NodeShape ; {body} .")).unwrap()
  }

  fn s() -> NamedOrBlankNodeRef<'static> {
    NamedNodeRef::new_unchecked("http://ex/S").into()
  }

  fn with(c: Component, obj: &str) -> Graph {
    shape(&format!("<{}> {obj}", c.predicate().as_str()))
  }

  #[test]
  fn component_predicate_keys_match_parse() {
    for (c, obj) in table() {
      let g = with(c, &obj);
      let got: Vec<_> = parse(&g, s(), None, &[]).unwrap().iter().map(Constraint::kind).collect();
      assert_eq!(got, [Some(c)], "{c:?}");
    }
    let listed: HashSet<_> = table().into_iter().map(|x| x.0).collect();
    let all: HashSet<_> = Component::ALL.iter().copied().collect();
    assert_eq!(listed, all);
    assert_eq!(all.len(), Component::ALL.len(), "duplicate in components!");
  }

  #[test]
  fn declared_follows_parse_rules() {
    for (c, obj) in table() {
      let g = with(c, &obj);
      assert!(declared(&g, s(), c), "{c:?}");
      assert!(!parse(&g, s(), None, &[]).unwrap().is_empty());
    }
    assert!(!declared(&shape("sh:closed false"), s(), Component::Closed));
    assert!(!declared(&shape("sh:uniqueLang \"false\""), s(), Component::UniqueLang));
    let g = shape(r#"sh:sparql [ sh:deactivated true ; sh:select "SELECT $this WHERE { }" ]"#);
    assert!(!declared(&g, s(), Component::Sparql));
    assert!(parse(&g, s(), None, &[]).unwrap().is_empty());
    let g = shape("sh:sparql \"x\"");
    assert!(declared(&g, s(), Component::Sparql));
    assert!(parse(&g, s(), None, &[]).is_err());
    let g = shape("sh:qualifiedValueShape [ sh:class ex:A ]");
    assert!(declared(&g, s(), Component::QualifiedValueShape));
    assert!(parse(&g, s(), None, &[]).unwrap().is_empty());
  }

  #[test]
  fn reaches_sparql_walks_and_terminates() {
    let r = |body: &str| reaches_sparql(&shape(body), s(), &[], 100);
    let g = format!("sh:node [ sh:node [ sh:sparql {SELECT} ] ]");
    assert_eq!(r(&g), Some(sh::SPARQL));
    assert_eq!(r("sh:or ( [ sh:rule [ ] ] )"), Some(sh::RULE));
    assert_eq!(r("sh:node ex:S"), None);
    assert_eq!(r("sh:node _:b . _:b sh:node _:b"), None);
    assert_eq!(r("sh:and ( _:b ) . _:b sh:or ( ex:S _:b )"), None);
    let off = format!("sh:node [ sh:deactivated true ; sh:sparql {SELECT} ]");
    assert_eq!(r(&off), None);
    let skipped = format!("sh:node [ sh:sparql {SELECT} ]");
    assert_eq!(reaches_sparql(&shape(&skipped), s(), &[sh::NODE], 100), None);
    assert_eq!(reaches_sparql(&shape("sh:node [ sh:node [ ] ]"), s(), &[], 1), Some(sh::SPARQL));
  }
}
