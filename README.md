# shacl

Our own SHACL + SHACL-AF validation library, like `retox` is for inference. No external
SHACL engine.

```rust
let shapes = shacl::ShapesGraph::from_turtle(shapes_ttl)?;
let report = shapes.validate(&data)?; // oxrdf::Graph, Vec<Quad>, or a retox ReasoningDataset
if !report.conforms {
    for r in &report.results { println!("{} {}", r.focus_node, r.source_constraint_component); }
}
let rdf = report.to_graph(); // standard sh:ValidationReport triples
```

`validate` first runs the `sh:rule`s to fixpoint over a working copy of the
data, then validates asserted + inferred triples. Rule options:

```rust
let mut shapes = shacl::ShapesGraph::from_turtle(ttl)?.with_max_rounds(1_000);
shapes.pin_clock(Some("2026-06-15T12:00:00Z".parse()?)); // every NOW() of the run
```

## Scope: SHACL Core

- Shapes: explicit `sh:NodeShape` / `sh:PropertyShape`, and implicit shapes
  (subjects of targets or constraint parameters, values of `sh:node`,
  `sh:property`, `sh:not`, `sh:qualifiedValueShape`, members of
  `sh:and`/`sh:or`/`sh:xone`). `sh:deactivated`, `sh:severity` (default
  `sh:Violation`), `sh:message`. `sh:name`/`sh:description` are ignored.
- Targets: `sh:targetNode`, `sh:targetClass` (with the `rdfs:subClassOf*`
  closure of the data and shapes graphs, cycle-safe through `rdfs-hierarchy`),
  implicit class targets, `sh:targetSubjectsOf`, `sh:targetObjectsOf`.
- Paths: predicate, inverse, sequence, alternative, `zeroOrMore`, `oneOrMore`,
  `zeroOrOne`.
- All Core constraint components: `class`, `datatype` (lexical form checked for
  the common XSD types), `nodeKind`, `minCount`/`maxCount`, the four range
  components (value comparison across numeric types, `xsd:date`/`dateTime`/
  `time`/durations through `oxsdatatypes`; incomparable values violate),
  `minLength`/`maxLength`, `pattern`/`flags`, `languageIn`, `uniqueLang`,
  `equals`, `disjoint`, `lessThan`, `lessThanOrEquals`, `not`, `and`, `or`,
  `xone`, `node`, `property`, `qualifiedValueShape` (+ min/max counts,
  `qualifiedValueShapesDisjoint`), `closed`/`ignoredProperties`, `hasValue`,
  `in`.
- Recursive shapes terminate: a `(shape, focus node)` pair already under
  evaluation conforms.

Each component is one variant of `Constraint` (`src/constraint.rs`), with one
parse arm and one evaluation arm; the traversal (`src/validate.rs`) does not
know individual components.

## Scope: SPARQL constraints and SHACL-AF

Queries run through `spareval` over an in-memory copy of the data.

- `sh:sparql` constraints (`Constraint::Sparql`): `sh:select`, with `$this`
  pre-bound (spareval substitution, not text replacement); it must project
  `$this`. One `sh:SPARQLConstraintComponent` result per solution: `?value`
  and `?path` (IRI) when bound, else the focus node / the shape's path. Message:
  the constraint's `sh:message`, else the shape's, with `{?var}` / `{$var}`
  filled from the solution. `sh:deactivated` on the constraint, the shape's
  severity. `sh:prefixes` / `sh:declare` are honoured (also on functions and
  rules). `$PATH` (property-shape SPARQL constraints) is rejected.
- `sh:SPARQLFunction`: `sh:parameter` (variable = local name of `sh:path`,
  ordered by `sh:order` then name), `sh:select` (first projected variable is
  the result; no solution = unbound) or `sh:ask` (boolean). Callable by IRI
  from every constraint, rule and function, including inside `BIND` and
  `FILTER EXISTS`. `sh:returnType` is not checked. Nested calls deeper than 32
  fail with `ShaclError::Sparql` (recursive functions).
- `sh:rule` / `sh:SPARQLRule` (`sh:construct`), on active shapes: `$this` runs
  over the shape's targets; `sh:order`, `sh:condition` (focus must conform)
  and `sh:deactivated` are honoured. A CONSTRUCT template with a blank node is
  rejected at load (it would never reach a fixpoint); other runaway rules stop
  with `ShaclError::NoFixpoint` after `with_max_rounds` rounds (default
  retox's `DEFAULT_MAX_ROUNDS`). `sh:TripleRule` is an error.
- Stratification reuses `retox::stratify`: every rule becomes a proxy retox
  rule (reads → conditions, template → conclusions). Reads under
  `NOT EXISTS`, `MINUS`, `OPTIONAL`, an aggregate, or a non-monotone
  expression position are strict, as are all reads of called function bodies.
  A rule reading P strictly runs in a later stratum than every rule writing P;
  a cycle through a strict read is `ShaclError::Unstratifiable` at load.
  Within a stratum rules run in `sh:order`, round after round, until nothing
  new is derived. `sh:condition` reads are treated as non-strict reads of
  anything (re-checked each round, not stratified). Inherited from retox: a
  rule in stratum > 0 may not write `rdfs:subClassOf`/`subPropertyOf`/
  `owl:sameAs`.
- Custom targets (`sh:target`): a `sh:SPARQLTarget` (any `sh:target` node
  with `sh:select`; `sh:prefixes` honoured) or an instance of a
  `sh:SPARQLTargetType` (its `sh:select` and `sh:prefixes`; each
  `sh:parameter` is bound as `$<local name>` from the target node's value,
  a missing non-`sh:optional` value is a load error). The SELECT must
  project `?this` (else `ShaclError::Sparql` at load); every `?this` is a
  focus node (IRI, blank node or literal, as is), unioned with the other
  targets without duplicates. Runs on node and property shapes, without
  `$this`, over the data plus rule output (rules run first; a rule on a
  shape with a SPARQL target is stratified on the target's reads too, and
  re-reads it every round). Evaluation errors fail `validate`.
- One instant per `validate` call: `NOW()` is rewritten at load into a call
  returning the run's instant (`pin_clock`, else the system clock read once),
  so every round and every function call agrees.
- A retox `ReasoningDataset` input is read through `DataGraph::graph()` (its
  materialized triples); rules run on that copy, never on the dataset.

Known spargebra 0.4.6 quirk: `a - b - c` parses as `a - (b - c)`;
parenthesize chained subtractions.

## Shapes from Dolfin

`irukame`'s `TurtleGenerator::generate_shacl` compiles Dolfin concepts to Core
shapes (`shacl-plan.md`, step 5). `irukame/tests/shacl_emit.rs` loads its
output here and validates conforming and violating data. Tools reach this
crate through irukame's `validate` feature (`irukame::validate`), used by
`radeau validate`; see `shacl-plan.md`, "Integration".

## Not supported

- `sh:target` values that are neither a `sh:SPARQLTarget` (no `sh:select`)
  nor an instance of a `sh:SPARQLTargetType`: listed in
  `ShapesGraph::warnings()`, select nothing. `sh:TripleRule`, SHACL-AF node
  expressions.
- SHACL-JS, SPARQL-based constraint components (`sh:ConstraintComponent`
  validators, `sh:ask` validators).
- `sh:shapesGraph` / `sh:entailment` on the data graph are not acted upon.

## Data-access boundary

The port is the `DataGraph` trait (`src/data.rs`): it hands the validator one
indexed `oxrdf::Graph`, borrowed when the input already is one. Quads of all
graph names are merged. Implementations: `oxrdf::Graph`, `[Quad]`/`Vec<Quad>`,
and `ReasoningDataset<D>` for any retox
`Dataset` (asserted, inferred and index-derived triples; read errors become
`ShaclError::Data`). retox does not depend on this crate. The core has no
filesystem or thread use; files are only read in tests.

## Tests

- `tests/components.rs`: one small inline-Turtle case per component, plus
  term-identity, recursion, subclass-cycle and unknown-custom-target-warning
  cases.
- `tests/af.rs`: `sh:sparql` with `$this`/`sh:message`, functions from
  constraints and rules, rules feeding validation, rule chains, negation
  strata, unstratifiable cycles, `NoFixpoint`, the pinned clock, and the
  plan's CanVote 18th-birthday boundary (`ex:age` yearMonthDuration vs `P18Y`),
  and custom targets (`sh:SPARQLTarget` with prefixes, functions, rule output,
  stratification, union with `sh:targetClass`, blank-node foci, property
  shapes, `sh:SPARQLTargetType` parameters, load/run errors). These are
  hand-written: the data-shapes suite at commit b59a977a has no SHACL-AF
  target cases (`tests/sparql/` covers constraints and components only).
- `tests/examples.rs`: validation through retox RDFS inference, and a
  Person/Color example.
- `tests/w3c.rs`: the W3C data-shapes test suite, `core/{node,property,path,
  targets,misc,complex,validation-reports}`. The suite's `tests/` directory is
  vendored under `tests/w3c/` from github.com/w3c/data-shapes (commit
  b59a977a336fd7e99a1312318923fc2ceaca7ba8) under the W3C Software and
  Document License (`tests/w3c/LICENSE.md`). Results are compared as sets of
  (focus, path, value, source shape, component, severity) with blank nodes as
  wildcards; messages are ignored. All 98 cases pass; expected failures would be
  listed in `SKIPPED` there (currently empty). `tests/w3c/sparql/` is vendored
  too; the whole suite, against this crate and rudof, runs in a separate
  conformance harness that is not part of this crate.
