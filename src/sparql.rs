//! SPARQL support for SHACL-AF: query parsing (`sh:prefixes`, `NOW()`
//! pinning, read analysis for stratification), `sh:SPARQLFunction`, and
//! evaluation through `spareval` with `$this` (or target parameters) pre-bound,
//! and SHACL-SPARQL custom constraint components (`sh:ConstraintComponent`,
//! SHACL 6) with `$PATH` substitution.

use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use oxrdf::vocab::{rdf, xsd};
use oxrdf::{Dataset, Graph, Literal, NamedNode, NamedOrBlankNodeRef, Term, TermRef, Variable};
use retox::{PatternTerm, TriplePattern};
use spareval::{QueryEvaluator, QueryResults, QuerySolution};
use spargebra::algebra::{
  AggregateExpression, Expression, Function, GraphPattern, OrderExpression, PropertyPathExpression,
};
use spargebra::term::{NamedNodePattern, TermPattern};
use spargebra::{Query, SparqlParser};

use crate::vocab as sh;

/// `NOW()` is rewritten to a call of this function, which returns the run's
/// pinned instant: SPARQL fixes `NOW()` per query, not across rule rounds.
const NOW: &str = "urn:x-shacl:now";

/// Nested function calls past this depth fail (recursive functions).
const MAX_DEPTH: usize = 32;

const THIS: &str = "this";
const VALUE: &str = "value";
const PATH: &str = "PATH";
const CURRENT_SHAPE: &str = "currentShape";
/// Not in SHACL 6's list of reserved parameter names, but SHACL-SPARQL 5.3
/// pre-binds `$shapesGraph` next to `$currentShape`, so a parameter of that
/// name would clash too.
const SHAPES_GRAPH: &str = "shapesGraph";
/// Names a custom component parameter may not take (pre-bound variables).
const RESERVED: [&str; 5] = [THIS, VALUE, PATH, CURRENT_SHAPE, SHAPES_GRAPH];

pub(crate) fn this_var() -> Variable {
  Variable::new_unchecked(THIS)
}

pub(crate) fn value_var() -> Variable {
  Variable::new_unchecked(VALUE)
}

fn path_var() -> Variable {
  Variable::new_unchecked(PATH)
}

/// What a query reads, for rule stratification. `true` = strict (under
/// `NOT EXISTS`, `MINUS`, `OPTIONAL`, an aggregate, or any non-monotone
/// position).
#[derive(Debug, Default, Clone)]
pub(crate) struct Reads {
  pub(crate) triples: Vec<(TriplePattern, bool)>,
  /// `sh:SPARQLFunction`s called (their bodies are read too, always strict).
  pub(crate) calls: Vec<NamedNode>,
  /// Whether `$PATH` occurs in a predicate position.
  uses_path: bool,
  /// Whether `$PATH` occurs anywhere else (subject, object, BIND, expression).
  bad_path: bool,
}

impl Reads {
  fn any(&mut self, strict: bool) {
    self.triples.push((TriplePattern::new(wildcard(), wildcard(), wildcard()), strict));
  }
}

/// One wildcard term. Every unconstrained read slot uses this same `_` variable.
pub(crate) fn wildcard() -> PatternTerm {
  PatternTerm::Variable(retox::Variable::new("_"))
}

/// A parsed query and what it reads.
#[derive(Debug)]
pub(crate) struct ParsedQuery {
  pub(crate) query: Query,
  pub(crate) reads: Reads,
}

/// Parse `text` for a rule, target or function: [`parse_query`] without `$PATH`.
pub(crate) fn parse(g: &Graph, node: NamedOrBlankNodeRef<'_>, text: &str) -> Result<ParsedQuery, String> {
  let q = parse_query(g, node, text)?;
  if q.reads.uses_path {
    return Err("$PATH is only supported in sh:sparql constraints and SPARQL validators".into());
  }
  Ok(q)
}

/// Parse `text` with the `sh:prefixes` declarations of `node`, pinning `NOW()`.
/// `$PATH` is allowed as a predicate only; [`with_path`] substitutes it.
pub(crate) fn parse_query(g: &Graph, node: NamedOrBlankNodeRef<'_>, text: &str) -> Result<ParsedQuery, String> {
  let mut parser = SparqlParser::new();
  for decls in g.objects_for_subject_predicate(node, sh::PREFIXES) {
    let Some(decls) = crate::path::as_subject(decls) else { continue };
    for d in g.objects_for_subject_predicate(decls, sh::DECLARE).filter_map(crate::path::as_subject) {
      let get = |p| match g.object_for_subject_predicate(d, p) {
        Some(TermRef::Literal(l)) => Ok(l.value().to_owned()),
        other => Err(format!("sh:declare expects a literal {p}, got {other:?}")),
      };
      parser = parser.with_prefix(get(sh::PREFIX)?, get(sh::NAMESPACE)?).map_err(|e| e.to_string())?;
    }
  }
  let mut query = parser.parse_query(text).map_err(|e| e.to_string())?;
  let mut reads = Reads::default();
  let pattern = match &mut query {
    Query::Select { pattern, .. } | Query::Ask { pattern, .. } | Query::Construct { pattern, .. } => pattern,
    Query::Describe { .. } => return Err("DESCRIBE is not supported".into()),
  };
  Walk { reads: &mut reads, subst: None }.pattern(pattern, false);
  if reads.bad_path {
    return Err("$PATH may only be used as a predicate".into());
  }
  Ok(ParsedQuery { query, reads })
}

/// `q` with `$PATH` replaced by `path`: a fresh copy, the parsed query is
/// shared by every shape using it. `$PATH` without a path (a node shape) fails.
pub(crate) fn with_path(q: &ParsedQuery, path: Option<&crate::Path>) -> Result<Query, String> {
  if !q.reads.uses_path {
    return Ok(q.query.clone());
  }
  let Some(path) = path else {
    return Err("$PATH needs a property shape (sh:path)".into());
  };
  let (pp, mut query) = (path.to_sparql(), q.query.clone());
  let pattern = match &mut query {
    Query::Select { pattern, .. } | Query::Ask { pattern, .. } | Query::Construct { pattern, .. } => pattern,
    Query::Describe { .. } => return Err("DESCRIBE is not supported".into()),
  };
  // `false`: the top level is not a strict (non-monotone) read; the reads
  // collected here are thrown away, only the rewrite matters.
  Walk { reads: &mut Reads::default(), subst: Some(&pp) }.pattern(pattern, false);
  Ok(query)
}

/// One `sh:parameter` (SHACL 6.1): its IRI `sh:path`, the variable named
/// after the path's local name, and `sh:optional`.
#[derive(Debug)]
pub(crate) struct Param {
  pub(crate) path: NamedNode,
  pub(crate) var: Variable,
  pub(crate) optional: bool,
}

/// Read the `sh:parameter` value `p`. No reserved-name check: functions and
/// targets may name a parameter `this`.
pub(crate) fn parse_param(g: &Graph, p: TermRef<'_>) -> Result<Param, String> {
  let Some(n) = crate::path::as_subject(p) else {
    return Err(format!("sh:parameter cannot be a literal: {p}"));
  };
  let Some(TermRef::NamedNode(path)) = g.object_for_subject_predicate(n, sh::PATH) else {
    return Err("sh:parameter needs an IRI sh:path".into());
  };
  let var = Variable::new(param_name(path)).map_err(|e| e.to_string())?;
  let optional = g.object_for_subject_predicate(n, sh::OPTIONAL).is_some_and(crate::constraint::is_true);
  Ok(Param { path: path.into_owned(), var, optional })
}

/// Variables projected by a SELECT.
pub(crate) fn projection(q: &Query) -> &[Variable] {
  fn go(p: &GraphPattern) -> &[Variable] {
    match p {
      GraphPattern::Project { variables, .. } => variables,
      GraphPattern::Distinct { inner }
      | GraphPattern::Reduced { inner }
      | GraphPattern::Slice { inner, .. }
      | GraphPattern::OrderBy { inner, .. } => go(inner),
      _ => &[],
    }
  }
  match q {
    Query::Select { pattern, .. } => go(pattern),
    _ => &[],
  }
}

/// The variable name of a `sh:parameter` with `sh:path` `path` (its local name).
pub(crate) fn param_name(path: oxrdf::NamedNodeRef<'_>) -> String {
  rdfs_hierarchy::local_name(path.as_str()).to_owned()
}

/// spareval only pre-binds projected variables of a SELECT: project the
/// parameters too (constant per call, so the solutions do not change).
pub(crate) fn project_params(q: &mut Query, params: &[Variable]) {
  fn go(p: &mut GraphPattern, params: &[Variable]) {
    match p {
      GraphPattern::Project { variables, .. } => {
        variables.extend(params.iter().filter(|v| !variables.contains(v)).cloned().collect::<Vec<_>>())
      }
      GraphPattern::Distinct { inner }
      | GraphPattern::Reduced { inner }
      | GraphPattern::Slice { inner, .. }
      | GraphPattern::OrderBy { inner, .. } => go(inner, params),
      _ => {}
    }
  }
  if let Query::Select { pattern, .. } = q {
    go(pattern, params);
  }
}

/// Algebra walk: rewrites `NOW()` (and `$PATH` predicates to `subst`) and
/// collects reads.
struct Walk<'a> {
  reads: &'a mut Reads,
  subst: Option<&'a PropertyPathExpression>,
}

fn is_path_var(t: &TermPattern) -> bool {
  matches!(t, TermPattern::Variable(v) if *v == path_var())
}

fn has_path_predicate(t: &spargebra::term::TriplePattern) -> bool {
  matches!(&t.predicate, NamedNodePattern::Variable(v) if *v == path_var())
}

fn pattern_term(t: &TermPattern) -> PatternTerm {
  match t {
    TermPattern::NamedNode(n) => PatternTerm::Concrete(n.clone().into()),
    TermPattern::Literal(l) => PatternTerm::Concrete(l.clone().into()),
    _ => wildcard(),
  }
}

/// A template or BGP triple as a retox pattern (only constants matter).
pub(crate) fn to_retox(t: &spargebra::term::TriplePattern) -> TriplePattern {
  let predicate = match &t.predicate {
    NamedNodePattern::NamedNode(n) => PatternTerm::Concrete(n.clone().into()),
    NamedNodePattern::Variable(_) => wildcard(),
  };
  TriplePattern::new(pattern_term(&t.subject), predicate, pattern_term(&t.object))
}

/// Sentinel for a position retox's theta must never bind: a bare `?` is not a
/// SPARQL variable name and is never the shared wildcard `_`. `pattern_keys`
/// still sees a variable, so a variable predicate stays `Key::Any`. All
/// sentinels deliberately share the name `?`: theta is keyed by reader
/// variables only, and a sentinel is never one (premises never contain it).
/// Do not turn it into per-position fresh variables. Invariant: no atom
/// built by [`to_atom`] contains `_`.
fn unbindable() -> PatternTerm {
  PatternTerm::Variable(retox::Variable::new("?"))
}

/// A real variable as `?<name>`: the prefix keeps it disjoint from `_`.
/// `$this` becomes `?this`, shared by the body and head of one rule.
fn atom_var(v: &Variable) -> PatternTerm {
  PatternTerm::Variable(retox::Variable::new(format!("?{}", v.as_str())))
}

/// A premise or template triple as a retox atom with real variables (for
/// the harmless-cycle check in `rules::strata`). [`to_retox`] keeps its
/// wildcards: `Walk` and `rules::run` depend on them.
pub(crate) fn to_atom(t: &spargebra::term::TriplePattern) -> TriplePattern {
  let term = |t: &TermPattern| match t {
    TermPattern::Variable(v) => atom_var(v),
    TermPattern::NamedNode(n) => PatternTerm::Concrete(n.clone().into()),
    TermPattern::Literal(l) => PatternTerm::Concrete(l.clone().into()),
    _ => unbindable(),
  };
  let predicate = match &t.predicate {
    NamedNodePattern::NamedNode(n) => PatternTerm::Concrete(n.clone().into()),
    NamedNodePattern::Variable(_) => unbindable(),
  };
  TriplePattern::new(term(&t.subject), predicate, term(&t.object))
}

/// Triples of `p` that bind in every solution: the top-level positive BGP
/// triples (P_i of the harmless-cycle criterion). `p` is a CONSTRUCT's WHERE
/// with the outer `Project` stripped. UNION branches, OPTIONAL / MINUS right
/// sides, filter expressions (EXISTS), sub-selects and paths give nothing.
/// Mirrors the algebra match of `Walk::pattern`: a new variant updates both.
pub(crate) fn premises(p: &GraphPattern) -> Vec<spargebra::term::TriplePattern> {
  fn go(p: &GraphPattern, out: &mut Vec<spargebra::term::TriplePattern>) {
    use GraphPattern as G;
    let plain = |t: &TermPattern| matches!(t, TermPattern::Variable(_) | TermPattern::NamedNode(_) | TermPattern::Literal(_));
    match p {
      G::Bgp { patterns } => out.extend(
        patterns
          .iter()
          .filter(|t| matches!(t.predicate, NamedNodePattern::NamedNode(_)) && plain(&t.subject) && plain(&t.object))
          .cloned(),
      ),
      G::Join { left, right } => {
        go(left, out);
        go(right, out);
      }
      G::Filter { inner, .. }
      | G::Extend { inner, .. }
      | G::OrderBy { inner, .. }
      | G::Distinct { inner }
      | G::Reduced { inner }
      | G::Slice { inner, .. }
      | G::LeftJoin { left: inner, .. }
      | G::Minus { left: inner, .. } => go(inner, out),
      _ => {}
    }
  }
  let mut out = Vec::new();
  go(p, &mut out);
  out
}

impl Walk<'_> {
  fn pattern(&mut self, p: &mut GraphPattern, strict: bool) {
    use GraphPattern as G;
    if let Some(pp) = self.subst
      && let Some(rewritten) = substitute_path(p, pp)
    {
      *p = rewritten;
    }
    match p {
      G::Bgp { patterns } => {
        for t in patterns {
          self.reads.uses_path |= has_path_predicate(t);
          self.reads.bad_path |= is_path_var(&t.subject) || is_path_var(&t.object);
          self.reads.triples.push((to_retox(t), strict));
        }
      }
      G::Path { path, subject, object } => {
        self.reads.bad_path |= is_path_var(subject) || is_path_var(object);
        self.path(path, strict)
      }
      G::Join { left, right } | G::Union { left, right } => {
        self.pattern(left, strict);
        self.pattern(right, strict);
      }
      G::LeftJoin { left, right, expression } => {
        self.pattern(left, strict);
        self.pattern(right, true);
        if let Some(e) = expression {
          self.expr(e, true, false);
        }
      }
      G::Minus { left, right } => {
        self.pattern(left, strict);
        self.pattern(right, true);
      }
      G::Filter { expr, inner } => {
        self.expr(expr, strict, true);
        self.pattern(inner, strict);
      }
      G::Extend { inner, expression, variable } => {
        self.reads.bad_path |= *variable == path_var();
        self.pattern(inner, strict);
        self.expr(expression, strict, false);
      }
      G::OrderBy { inner, expression } => {
        self.pattern(inner, strict);
        for o in expression {
          let (OrderExpression::Asc(e) | OrderExpression::Desc(e)) = o;
          self.expr(e, strict, false);
        }
      }
      G::Group { inner, aggregates, .. } => {
        let strict = strict || !aggregates.is_empty();
        self.pattern(inner, strict);
        for (_, a) in aggregates {
          if let AggregateExpression::FunctionCall { expr, .. } = a {
            self.expr(expr, strict, false);
          }
        }
      }
      G::Graph { inner, .. }
      | G::Project { inner, .. }
      | G::Distinct { inner }
      | G::Reduced { inner }
      | G::Slice { inner, .. }
      | G::Service { inner, .. } => self.pattern(inner, strict),
      G::Values { .. } => {}
      // LATERAL (sep-0006): read anything, strictly.
      #[allow(unreachable_patterns)]
      _ => self.reads.any(true),
    }
  }

  fn path(&mut self, p: &PropertyPathExpression, strict: bool) {
    use PropertyPathExpression as P;
    match p {
      P::NamedNode(n) => {
        self.reads.triples.push((TriplePattern::new(wildcard(), PatternTerm::Concrete(n.clone().into()), wildcard()), strict));
      }
      P::Reverse(a) | P::ZeroOrMore(a) | P::OneOrMore(a) | P::ZeroOrOne(a) => self.path(a, strict),
      P::Sequence(a, b) | P::Alternative(a, b) => {
        self.path(a, strict);
        self.path(b, strict);
      }
      P::NegatedPropertySet(_) => self.reads.any(strict),
    }
  }

  /// `positive`: the truth of `e` grows with the data (filter top level,
  /// `&&`/`||` operands), so a plain `EXISTS` there is monotone.
  fn expr(&mut self, e: &mut Expression, strict: bool, positive: bool) {
    use Expression as E;
    match e {
      E::Exists(p) => self.pattern(p, strict || !positive),
      E::Not(a) => self.expr(a, strict, false),
      E::And(a, b) | E::Or(a, b) => {
        self.expr(a, strict, positive);
        self.expr(b, strict, positive);
      }
      E::Equal(a, b)
      | E::SameTerm(a, b)
      | E::Greater(a, b)
      | E::GreaterOrEqual(a, b)
      | E::Less(a, b)
      | E::LessOrEqual(a, b)
      | E::Add(a, b)
      | E::Subtract(a, b)
      | E::Multiply(a, b)
      | E::Divide(a, b) => {
        self.expr(a, strict, false);
        self.expr(b, strict, false);
      }
      E::UnaryPlus(a) | E::UnaryMinus(a) => self.expr(a, strict, false),
      E::In(a, list) => {
        self.expr(a, strict, false);
        for x in list {
          self.expr(x, strict, false);
        }
      }
      E::If(a, b, c) => {
        for x in [a, b, c] {
          self.expr(x, strict, false);
        }
      }
      E::Coalesce(list) => {
        for x in list {
          self.expr(x, strict, false);
        }
      }
      E::FunctionCall(f, args) => {
        match f {
          Function::Now => *f = Function::Custom(NamedNode::new_unchecked(NOW)),
          Function::Custom(iri) => self.reads.calls.push(iri.clone()),
          // ponytail: nondeterministic: same reads can give new solutions, so
          // never skip the rule. `strict`, not `false`: inside NOT EXISTS this
          // must stay a strict read for stratification.
          Function::Rand | Function::Uuid | Function::StrUuid | Function::BNode => self.reads.any(strict),
          _ => {}
        }
        for x in args {
          self.expr(x, strict, false);
        }
      }
      E::Variable(v) | E::Bound(v) => self.reads.bad_path |= *v == path_var(),
      E::NamedNode(_) | E::Literal(_) => {}
    }
  }
}

/// `p` with its `$PATH`-predicate triples replaced by `pp`, or `None` when
/// `p` is not a BGP with one. A plain predicate stays in the BGP (it plans
/// better and `bind_constants` reaches it); another path becomes a join of
/// the remaining BGP with one path pattern per triple.
fn substitute_path(p: &mut GraphPattern, pp: &PropertyPathExpression) -> Option<GraphPattern> {
  use GraphPattern as G;
  let G::Bgp { patterns } = p else { return None };
  if !patterns.iter().any(has_path_predicate) {
    return None;
  }
  if let PropertyPathExpression::NamedNode(n) = pp {
    for t in patterns.iter_mut().filter(|t| has_path_predicate(t)) {
      t.predicate = NamedNodePattern::NamedNode(n.clone());
    }
    return None;
  }
  let (paths, rest): (Vec<_>, Vec<_>) = std::mem::take(patterns).into_iter().partition(has_path_predicate);
  let paths = paths.into_iter().map(|t| G::Path { subject: t.subject, path: pp.clone(), object: t.object });
  let start = (!rest.is_empty()).then_some(G::Bgp { patterns: rest });
  start.into_iter().chain(paths).reduce(|left, right| G::Join { left: Box::new(left), right: Box::new(right) })
}

/// A `sh:SPARQLFunction` (`sh:select` or `sh:ask` body).
#[derive(Debug)]
pub(crate) struct SparqlFunction {
  pub(crate) body: ParsedQuery,
  /// Parameter variables in call order (`sh:order`, then local name).
  params: Vec<Variable>,
  /// First projected variable of a `sh:select` body; `None` for `sh:ask`.
  result: Option<Variable>,
}

/// Load every `sh:SPARQLFunction` of `g`.
pub(crate) fn parse_functions(g: &Graph) -> Result<HashMap<NamedNode, SparqlFunction>, crate::ShaclError> {
  let mut out = HashMap::new();
  for f in g.subjects_for_predicate_object(rdf::TYPE, sh::SPARQL_FUNCTION) {
    let err = |reason: String| crate::ShaclError::Sparql { node: f.to_string(), reason };
    let NamedOrBlankNodeRef::NamedNode(iri) = f else {
      return Err(err("a SPARQL function must be an IRI".into()));
    };
    let mut params = Vec::new();
    for p in g.objects_for_subject_predicate(f, sh::PARAMETER).filter_map(crate::path::as_subject) {
      let param = parse_param(g, p.into()).map_err(err)?;
      let order = match g.object_for_subject_predicate(p, sh::ORDER) {
        Some(TermRef::Literal(l)) => l.value().parse::<f64>().map_err(|_| err(format!("bad sh:order {l}")))?,
        _ => 0.0,
      };
      params.push((order, param.var));
    }
    params.sort_by(|a, b| a.0.total_cmp(&b.0).then_with(|| a.1.as_str().cmp(b.1.as_str())));
    let params: Vec<Variable> = params.into_iter().map(|(_, v)| v).collect();
    let text = |p| match g.object_for_subject_predicate(f, p) {
      Some(TermRef::Literal(l)) => Some(l.value().to_owned()),
      _ => None,
    };
    let (body, ask) = match (text(sh::SELECT), text(sh::ASK)) {
      (Some(s), _) => (s, false),
      (None, Some(a)) => (a, true),
      (None, None) => return Err(err("needs sh:select or sh:ask".into())),
    };
    let mut body = parse(g, f, &body).map_err(err)?;
    project_params(&mut body.query, &params);
    let result = if ask {
      None
    } else {
      Some(projection(&body.query).first().cloned().ok_or_else(|| err("sh:select projects no variable".into()))?)
    };
    out.insert(iri.into_owned(), SparqlFunction { body, params, result });
  }
  Ok(out)
}

/// Shared evaluation state of one validation run: the working data, the
/// functions, and the pinned clock. Errors raised inside function calls
/// (which spareval cannot propagate) are parked in `error`.
pub(crate) struct Engine {
  functions: Arc<HashMap<NamedNode, SparqlFunction>>,
  now: Term,
  pub(crate) data: Dataset,
  depth: AtomicUsize,
  error: Mutex<Option<String>>,
}

impl Engine {
  pub(crate) fn new(
    functions: Arc<HashMap<NamedNode, SparqlFunction>>,
    now: oxsdatatypes::DateTime,
    graph: &Graph,
  ) -> Self {
    let data = graph.iter().map(|t| t.in_graph(oxrdf::GraphNameRef::DefaultGraph)).collect();
    let now = Literal::new_typed_literal(now.to_string(), xsd::DATE_TIME).into();
    Self { functions, now, data, depth: AtomicUsize::new(0), error: Mutex::new(None) }
  }

  fn fail(&self, msg: String) {
    self.error.lock().unwrap().get_or_insert(msg);
  }

  /// An evaluator with `NOW` and every function registered. It holds clones
  /// of `self`, so drop it before mutating `data`.
  fn evaluator(self: &Arc<Self>) -> QueryEvaluator {
    let now = self.now.clone();
    let mut ev = QueryEvaluator::new().with_custom_function(NamedNode::new_unchecked(NOW), move |_| Some(now.clone()));
    for iri in self.functions.keys() {
      let (eng, name) = (Arc::clone(self), iri.clone());
      ev = ev.with_custom_function(iri.clone(), move |args| eng.call(&name, args));
    }
    ev
  }

  fn call(self: &Arc<Self>, iri: &NamedNode, args: &[Term]) -> Option<Term> {
    struct Depth<'a>(&'a AtomicUsize);
    impl Drop for Depth<'_> {
      fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::Relaxed);
      }
    }
    let f = &self.functions[iri];
    if args.len() != f.params.len() {
      return None;
    }
    let _depth = Depth(&self.depth);
    if self.depth.fetch_add(1, Ordering::Relaxed) >= MAX_DEPTH {
      self.fail(format!("function {iri}: call depth exceeds {MAX_DEPTH} (recursive function?)"));
      return None;
    }
    let ev = self.evaluator();
    let mut q = ev.prepare(&f.body.query);
    for (v, a) in f.params.iter().zip(args) {
      q = q.substitute_variable(v.clone(), a.clone());
    }
    match (q.execute(&self.data), &f.result) {
      (Ok(QueryResults::Boolean(b)), None) => Some(Literal::from(b).into()),
      (Ok(QueryResults::Solutions(mut rows)), Some(var)) => match rows.next()? {
        Ok(row) => row.get(var).cloned(),
        Err(e) => {
          self.fail(format!("function {iri}: {e}"));
          None
        }
      },
      (Err(e), _) => {
        self.fail(format!("function {iri}: {e}"));
        None
      }
      _ => None,
    }
  }
}

/// `q` with each pre-bound IRI or literal written into its triple and path
/// patterns. spareval plans before it applies `substitute_variable`, so a
/// pre-bound `$this` looks free to the join order: `$this p ?x` (estimated
/// 10^6 rows) loses to `?o a C` (10^4), and each focus node scans the whole
/// class (rust/BUGS.md, solar-community F). The caller still pre-binds them,
/// for the projection and the expressions. A blank node stays a variable (it
/// would be one in a pattern), and so does a sub-SELECT's own variable.
/// Expressions (FILTER, BIND, OPTIONAL conditions, EXISTS bodies) are
/// rewritten too: spareval applies its pre-binding after them, so a variable
/// used only there would read as unbound (W3C pre-binding-003..005, ASK
/// validators).
// ponytail: a pre-bound blank node is still unbound inside expressions; bind
// it through a VALUES join if a blank focus node must reach a FILTER.
fn bind_constants(q: &Query, bindings: &[(Variable, Term)]) -> Query {
  fn expr(e: &mut Expression, var: &Variable, value: &TermPattern) {
    use Expression as E;
    match e {
      E::Variable(v) if v == var => {
        *e = match value {
          TermPattern::NamedNode(n) => E::NamedNode(n.clone()),
          TermPattern::Literal(l) => E::Literal(l.clone()),
          _ => return,
        }
      }
      E::Bound(v) if v == var => *e = E::Literal(true.into()),
      E::Exists(p) => pattern(p, var, value),
      E::Not(a) | E::UnaryPlus(a) | E::UnaryMinus(a) => expr(a, var, value),
      E::And(a, b)
      | E::Or(a, b)
      | E::Equal(a, b)
      | E::SameTerm(a, b)
      | E::Greater(a, b)
      | E::GreaterOrEqual(a, b)
      | E::Less(a, b)
      | E::LessOrEqual(a, b)
      | E::Add(a, b)
      | E::Subtract(a, b)
      | E::Multiply(a, b)
      | E::Divide(a, b) => {
        expr(a, var, value);
        expr(b, var, value);
      }
      E::In(a, list) => {
        expr(a, var, value);
        list.iter_mut().for_each(|x| expr(x, var, value));
      }
      E::If(a, b, c) => [a, b, c].into_iter().for_each(|x| expr(x, var, value)),
      E::Coalesce(list) | E::FunctionCall(_, list) => list.iter_mut().for_each(|x| expr(x, var, value)),
      E::NamedNode(_) | E::Literal(_) | E::Variable(_) | E::Bound(_) => {}
    }
  }
  fn pattern(p: &mut GraphPattern, var: &Variable, value: &TermPattern) {
    let term = |t: &mut TermPattern| {
      if matches!(t, TermPattern::Variable(v) if v == var) {
        *t = value.clone();
      }
    };
    use GraphPattern as G;
    match p {
      G::Bgp { patterns } => patterns.iter_mut().for_each(|t| {
        term(&mut t.subject);
        term(&mut t.object);
      }),
      G::Path { subject, object, .. } => {
        term(subject);
        term(object);
      }
      G::Join { left, right } | G::Union { left, right } | G::Minus { left, right } => {
        pattern(left, var, value);
        pattern(right, var, value);
      }
      // A sub-SELECT that does not project the variable has its own.
      G::Project { variables, .. } if !variables.contains(var) => {}
      G::LeftJoin { left, right, expression } => {
        pattern(left, var, value);
        pattern(right, var, value);
        if let Some(e) = expression {
          expr(e, var, value);
        }
      }
      G::Filter { inner, expr: e } => {
        expr(e, var, value);
        pattern(inner, var, value);
      }
      G::Extend { inner, expression, .. } => {
        expr(expression, var, value);
        pattern(inner, var, value);
      }
      G::Graph { inner, .. }
      | G::OrderBy { inner, .. }
      | G::Project { inner, .. }
      | G::Distinct { inner }
      | G::Reduced { inner }
      | G::Slice { inner, .. }
      | G::Group { inner, .. } => pattern(inner, var, value),
      G::Values { .. } | G::Service { .. } => {}
      // LATERAL (sep-0006): left as is.
      #[allow(unreachable_patterns)]
      _ => {}
    }
  }
  let mut q = q.clone();
  for (var, t) in bindings {
    let value = match t {
      Term::NamedNode(n) => TermPattern::NamedNode(n.clone()),
      Term::Literal(l) => TermPattern::Literal(l.clone()),
      _ => continue,
    };
    if let Query::Select { pattern: p, .. } = &mut q {
      pattern(p, var, &value);
    }
  }
  q
}

/// An engine plus a ready evaluator.
pub(crate) struct Sparql {
  pub(crate) engine: Arc<Engine>,
  evaluator: QueryEvaluator,
}

impl Sparql {
  pub(crate) fn new(engine: &Arc<Engine>) -> Self {
    Self { engine: Arc::clone(engine), evaluator: engine.evaluator() }
  }

  fn run<T>(
    &self,
    q: &Query,
    bindings: &[(Variable, Term)],
    collect: impl FnOnce(QueryResults<'_>) -> Result<T, String>,
  ) -> Result<T, String> {
    let q = bind_constants(q, bindings);
    let mut prepared = self.evaluator.prepare(&q);
    for (v, t) in bindings {
      prepared = prepared.substitute_variable(v.clone(), t.clone());
    }
    let results = prepared.execute(&self.engine.data).map_err(|e| e.to_string())?;
    let out = collect(results)?;
    match self.engine.error.lock().unwrap().take() {
      Some(e) => Err(e),
      None => Ok(out),
    }
  }

  /// Solutions of a SELECT with `$this` bound.
  pub(crate) fn select(&self, q: &Query, this: &Term) -> Result<Vec<QuerySolution>, String> {
    self.select_with(q, &[(this_var(), this.clone())])
  }

  /// An ASK with `bindings` pre-bound, run as `SELECT <bound vars> … LIMIT 1`:
  /// spareval pre-binds only projected SELECT variables, and `bind_constants`
  /// only rewrites a SELECT.
  pub(crate) fn ask_with(&self, q: &Query, bindings: &[(Variable, Term)]) -> Result<bool, String> {
    let Query::Ask { dataset, pattern, base_iri } = q else {
      return Err("expected an ASK query".into());
    };
    // spargebra wraps an ASK body in a `Project` of its in-scope variables,
    // which leaves out a variable used only in a FILTER: drop it, or
    // `bind_constants` takes the variable for a sub-SELECT's own.
    let pattern = match pattern {
      GraphPattern::Project { inner, .. } => inner,
      p => p,
    };
    let variables = bindings.iter().map(|(v, _)| v.clone()).collect();
    let project = GraphPattern::Project { inner: Box::new(pattern.clone()), variables };
    let select = Query::Select {
      dataset: dataset.clone(),
      base_iri: base_iri.clone(),
      pattern: GraphPattern::Slice { inner: Box::new(project), start: 0, length: Some(1) },
    };
    self.select_with(&select, bindings).map(|rows| !rows.is_empty())
  }

  /// Solutions of a SELECT with `bindings` pre-bound (none for a target).
  pub(crate) fn select_with(&self, q: &Query, bindings: &[(Variable, Term)]) -> Result<Vec<QuerySolution>, String> {
    self.run(q, bindings, |r| match r {
      QueryResults::Solutions(rows) => rows.collect::<Result<_, _>>().map_err(|e| e.to_string()),
      _ => Err("expected a SELECT query".into()),
    })
  }
}

/// A SPARQL validator of a custom component (`sh:select` or `sh:ask`).
#[derive(Debug)]
pub(crate) struct SparqlValidator {
  /// The validator node, for errors.
  pub(crate) node: Term,
  /// A SELECT also projects `$this` and the parameters (pre-binding).
  pub(crate) body: ParsedQuery,
  pub(crate) ask: bool,
  pub(crate) message: Option<String>,
}

/// A `sh:ConstraintComponent` (SHACL 6): parameters and validators.
#[derive(Debug)]
pub(crate) struct ComponentDef {
  pub(crate) iri: NamedNode,
  pub(crate) params: Vec<Param>,
  pub(crate) message: Option<String>,
  pub(crate) validator: Option<SparqlValidator>,
  pub(crate) node_validator: Option<SparqlValidator>,
  pub(crate) property_validator: Option<SparqlValidator>,
}

/// Load every active `sh:ConstraintComponent` of `g` (instances of its
/// subclasses too), in graph order. A malformed one is an error, never
/// skipped. A component without a validator loads and never applies.
pub(crate) fn parse_components(g: &Graph) -> Result<Vec<ComponentDef>, crate::ShaclError> {
  use crate::path::as_subject;
  use crate::shapes::{instances_of, is_deactivated, preferred_message};
  let mut out = Vec::new();
  for cc in instances_of(g, sh::CONSTRAINT_COMPONENT) {
    let err = |reason: String| crate::ShaclError::Sparql { node: cc.to_string(), reason };
    let Term::NamedNode(iri) = &cc else {
      return Err(err("a constraint component must be an IRI".into()));
    };
    let node = NamedOrBlankNodeRef::from(iri.as_ref());
    if is_deactivated(g, node) {
      continue;
    }
    let params = g
      .objects_for_subject_predicate(node, sh::PARAMETER)
      .map(|p| {
        let p = parse_param(g, p)?;
        match RESERVED.contains(&p.var.as_str()) {
          true => Err(format!("parameter name {} is reserved", p.var.as_str())),
          false => Ok(p),
        }
      })
      .collect::<Result<Vec<_>, _>>()
      .map_err(err)?;
    if params.is_empty() {
      return Err(err("a constraint component needs a sh:parameter".into()));
    }
    let mut prebound = vec![this_var()];
    prebound.extend(params.iter().map(|p| p.var.clone()));
    let validator = |pred: oxrdf::NamedNodeRef<'_>| -> Result<Option<SparqlValidator>, String> {
      let active = |v: &TermRef<'_>| as_subject(*v).is_none_or(|n| !is_deactivated(g, n));
      let Some(v) = g.objects_for_subject_predicate(node, pred).find(active) else {
        return Ok(None);
      };
      let Some(vn) = as_subject(v) else {
        return Err(format!("{pred} expects a node, got {v}"));
      };
      let text = |p| match g.object_for_subject_predicate(vn, p) {
        Some(TermRef::Literal(l)) => Some(l.value()),
        _ => None,
      };
      let (text, ask) = match (text(sh::SELECT), text(sh::ASK)) {
        (Some(s), None) => (s, false),
        (None, Some(a)) => (a, true),
        _ => {
          return Err(format!("validator {v} needs exactly one of sh:select or sh:ask"));
        }
      };
      let mut body = parse_query(g, vn, text).map_err(|e| format!("validator {v}: {e}"))?;
      if matches!(body.query, Query::Ask { .. }) != ask {
        return Err(format!("validator {v}: the query form does not match its sh:select / sh:ask"));
      }
      if !ask {
        project_params(&mut body.query, &prebound);
      }
      Ok(Some(SparqlValidator { node: v.into_owned(), body, ask, message: preferred_message(g, vn).0 }))
    };
    out.push(ComponentDef {
      iri: iri.clone(),
      message: preferred_message(g, node).0,
      validator: validator(sh::VALIDATOR).map_err(err)?,
      node_validator: validator(sh::NODE_VALIDATOR).map_err(err)?,
      property_validator: validator(sh::PROPERTY_VALIDATOR).map_err(err)?,
      params,
    });
  }
  Ok(out)
}
