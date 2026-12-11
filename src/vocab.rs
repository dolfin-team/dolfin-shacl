//! SHACL vocabulary terms used by the validator.

use oxrdf::NamedNodeRef;

macro_rules! sh_ns {
  () => {
    "http://www.w3.org/ns/shacl#"
  };
}

/// The SHACL namespace.
pub const NS: &str = sh_ns!();

macro_rules! sh {
  ($($name:ident = $local:literal),* $(,)?) => {
    $(pub const $name: NamedNodeRef<'static> =
      NamedNodeRef::new_unchecked(concat!(sh_ns!(), $local));)*
  };
}

sh! {
  // Classes and report vocabulary
  NODE_SHAPE = "NodeShape",
  PROPERTY_SHAPE = "PropertyShape",
  VALIDATION_REPORT = "ValidationReport",
  VALIDATION_RESULT = "ValidationResult",
  CONFORMS = "conforms",
  RESULT = "result",
  FOCUS_NODE = "focusNode",
  RESULT_PATH = "resultPath",
  VALUE = "value",
  SOURCE_SHAPE = "sourceShape",
  SOURCE_CONSTRAINT_COMPONENT = "sourceConstraintComponent",
  RESULT_SEVERITY = "resultSeverity",
  RESULT_MESSAGE = "resultMessage",
  VIOLATION = "Violation",
  WARNING = "Warning",
  INFO = "Info",
  // Shape-level properties
  DEACTIVATED = "deactivated",
  SEVERITY = "severity",
  MESSAGE = "message",
  // Non-validating (form) properties
  NAME = "name",
  DESCRIPTION = "description",
  GROUP = "group",
  PROPERTY_GROUP = "PropertyGroup",
  DEFAULT_VALUE = "defaultValue",
  // Targets
  TARGET_NODE = "targetNode",
  TARGET_CLASS = "targetClass",
  TARGET_SUBJECTS_OF = "targetSubjectsOf",
  TARGET_OBJECTS_OF = "targetObjectsOf",
  // Paths
  PATH = "path",
  INVERSE_PATH = "inversePath",
  ALTERNATIVE_PATH = "alternativePath",
  ZERO_OR_MORE_PATH = "zeroOrMorePath",
  ONE_OR_MORE_PATH = "oneOrMorePath",
  ZERO_OR_ONE_PATH = "zeroOrOnePath",
  // Constraint parameters
  CLASS = "class",
  DATATYPE = "datatype",
  NODE_KIND = "nodeKind",
  MIN_COUNT = "minCount",
  MAX_COUNT = "maxCount",
  MIN_EXCLUSIVE = "minExclusive",
  MIN_INCLUSIVE = "minInclusive",
  MAX_EXCLUSIVE = "maxExclusive",
  MAX_INCLUSIVE = "maxInclusive",
  MIN_LENGTH = "minLength",
  MAX_LENGTH = "maxLength",
  PATTERN = "pattern",
  FLAGS = "flags",
  LANGUAGE_IN = "languageIn",
  UNIQUE_LANG = "uniqueLang",
  EQUALS = "equals",
  DISJOINT = "disjoint",
  LESS_THAN = "lessThan",
  LESS_THAN_OR_EQUALS = "lessThanOrEquals",
  NOT = "not",
  AND = "and",
  OR = "or",
  XONE = "xone",
  NODE = "node",
  PROPERTY = "property",
  QUALIFIED_VALUE_SHAPE = "qualifiedValueShape",
  QUALIFIED_MIN_COUNT = "qualifiedMinCount",
  QUALIFIED_MAX_COUNT = "qualifiedMaxCount",
  QUALIFIED_VALUE_SHAPES_DISJOINT = "qualifiedValueShapesDisjoint",
  CLOSED = "closed",
  IGNORED_PROPERTIES = "ignoredProperties",
  HAS_VALUE = "hasValue",
  IN = "in",
  // Node kinds
  IRI = "IRI",
  BLANK_NODE = "BlankNode",
  LITERAL = "Literal",
  BLANK_NODE_OR_IRI = "BlankNodeOrIRI",
  BLANK_NODE_OR_LITERAL = "BlankNodeOrLiteral",
  IRI_OR_LITERAL = "IRIOrLiteral",
  // SHACL-AF
  SPARQL = "sparql",
  SELECT = "select",
  CONSTRUCT = "construct",
  ASK = "ask",
  PREFIXES = "prefixes",
  DECLARE = "declare",
  PREFIX = "prefix",
  NAMESPACE = "namespace",
  SPARQL_FUNCTION = "SPARQLFunction",
  PARAMETER = "parameter",
  CONSTRAINT_COMPONENT = "ConstraintComponent",
  VALIDATOR = "validator",
  NODE_VALIDATOR = "nodeValidator",
  PROPERTY_VALIDATOR = "propertyValidator",
  RULE = "rule",
  ORDER = "order",
  CONDITION = "condition",
  // Custom targets
  TARGET = "target",
  SPARQL_TARGET = "SPARQLTarget",
  SPARQL_TARGET_TYPE = "SPARQLTargetType",
  OPTIONAL = "optional",
}

/// Target predicates (SHACL 2.1.3): a subject of any of them is a shape, typed or not.
/// `SHAPE_INDICATORS` starts with the same five, in this order (`targets_prefix_shape_indicators`).
pub const TARGETS: [NamedNodeRef<'static>; 5] = [TARGET_NODE, TARGET_CLASS, TARGET_SUBJECTS_OF, TARGET_OBJECTS_OF, TARGET];

/// Predicates whose subject is a shape (SHACL 2.1: targets and parameters).
pub const SHAPE_INDICATORS: &[NamedNodeRef<'static>] = &[
  TARGET_NODE,
  TARGET_CLASS,
  TARGET_SUBJECTS_OF,
  TARGET_OBJECTS_OF,
  TARGET,
  PATH,
  CLASS,
  DATATYPE,
  NODE_KIND,
  MIN_COUNT,
  MAX_COUNT,
  MIN_EXCLUSIVE,
  MIN_INCLUSIVE,
  MAX_EXCLUSIVE,
  MAX_INCLUSIVE,
  MIN_LENGTH,
  MAX_LENGTH,
  PATTERN,
  LANGUAGE_IN,
  UNIQUE_LANG,
  EQUALS,
  DISJOINT,
  LESS_THAN,
  LESS_THAN_OR_EQUALS,
  NOT,
  AND,
  OR,
  XONE,
  NODE,
  PROPERTY,
  QUALIFIED_VALUE_SHAPE,
  CLOSED,
  HAS_VALUE,
  IN,
  SPARQL,
];

/// Shape-expecting parameters whose value is a single shape.
pub const SHAPE_VALUED: &[NamedNodeRef<'static>] = &[NOT, NODE, PROPERTY, QUALIFIED_VALUE_SHAPE, CONDITION];

/// Shape-expecting parameters whose value is a list of shapes.
pub const SHAPE_LIST_VALUED: &[NamedNodeRef<'static>] = &[AND, OR, XONE];

#[cfg(test)]
mod targets_tests {
  use super::*;

  #[test]
  fn targets_prefix_shape_indicators() {
    assert_eq!(&SHAPE_INDICATORS[..TARGETS.len()], &TARGETS[..]);
  }
}
