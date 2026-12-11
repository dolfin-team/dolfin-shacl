//! Literal value semantics: datatype well-formedness, value comparison, node kinds.

use std::cmp::Ordering;
use std::str::FromStr;

use oxrdf::vocab::xsd;
use oxrdf::{NamedNodeRef, Term};
use oxsdatatypes::{Boolean, Date, DateTime, Decimal, Double, Duration, Float, Time};

use crate::vocab as sh;

pub(crate) use retox::is_well_formed;
use retox::integer_range;

enum Value {
  Decimal(Decimal),
  Double(f64),
  DateTime(DateTime),
  Date(Date),
  Time(Time),
  Duration(Duration),
  Boolean(Boolean),
  String(String),
}

fn value_of(term: &Term) -> Option<Value> {
  let Term::Literal(lit) = term else { return None };
  if !is_well_formed(lit) {
    return None;
  }
  let v = lit.value();
  let dt = lit.datatype();
  if integer_range(dt).is_some() || dt == xsd::DECIMAL {
    return Decimal::from_str(v).ok().map(Value::Decimal);
  }
  match dt.as_str() {
    s if s == xsd::FLOAT.as_str() => Float::from_str(v).ok().map(|f| Value::Double(f32::from(f).into())),
    s if s == xsd::DOUBLE.as_str() => Double::from_str(v).ok().map(|d| Value::Double(d.into())),
    s if s == xsd::DATE_TIME.as_str() || s == xsd::DATE_TIME_STAMP.as_str() => {
      DateTime::from_str(v).ok().map(Value::DateTime)
    }
    s if s == xsd::DATE.as_str() => Date::from_str(v).ok().map(Value::Date),
    s if s == xsd::TIME.as_str() => Time::from_str(v).ok().map(Value::Time),
    s if s == xsd::DURATION.as_str()
      || s == xsd::DAY_TIME_DURATION.as_str()
      || s == xsd::YEAR_MONTH_DURATION.as_str() =>
    {
      Duration::from_str(v).ok().map(Value::Duration)
    }
    s if s == xsd::BOOLEAN.as_str() => Boolean::from_str(v).ok().map(Value::Boolean),
    s if s == xsd::STRING.as_str() => Some(Value::String(v.to_owned())),
    _ => None,
  }
}

/// SPARQL-style value ordering of two terms; `None` when incomparable
/// (different value spaces, non-literals, ill-typed literals, NaN).
pub(crate) fn compare(a: &Term, b: &Term) -> Option<Ordering> {
  use Value::*;
  match (value_of(a)?, value_of(b)?) {
    (Decimal(x), Decimal(y)) => Some(x.cmp(&y)),
    (Decimal(x), Double(y)) => to_f64(x).partial_cmp(&y),
    (Double(x), Decimal(y)) => x.partial_cmp(&to_f64(y)),
    (Double(x), Double(y)) => x.partial_cmp(&y),
    (DateTime(x), DateTime(y)) => x.partial_cmp(&y),
    (Date(x), Date(y)) => x.partial_cmp(&y),
    (Time(x), Time(y)) => x.partial_cmp(&y),
    (Duration(x), Duration(y)) => x.partial_cmp(&y),
    (Boolean(x), Boolean(y)) => Some(bool::from(x).cmp(&bool::from(y))),
    (String(x), String(y)) => Some(x.cmp(&y)),
    _ => None,
  }
}

fn to_f64(d: Decimal) -> f64 {
  oxsdatatypes::Double::from(d).into()
}

/// `sh:nodeKind` values.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum NodeKind {
  Iri,
  BlankNode,
  Literal,
  BlankNodeOrIri,
  BlankNodeOrLiteral,
  IriOrLiteral,
}

impl NodeKind {
  pub(crate) fn from_iri(iri: NamedNodeRef<'_>) -> Option<Self> {
    Some(match iri {
      i if i == sh::IRI => NodeKind::Iri,
      i if i == sh::BLANK_NODE => NodeKind::BlankNode,
      i if i == sh::LITERAL => NodeKind::Literal,
      i if i == sh::BLANK_NODE_OR_IRI => NodeKind::BlankNodeOrIri,
      i if i == sh::BLANK_NODE_OR_LITERAL => NodeKind::BlankNodeOrLiteral,
      i if i == sh::IRI_OR_LITERAL => NodeKind::IriOrLiteral,
      _ => return None,
    })
  }

  pub(crate) fn matches(self, term: &Term) -> bool {
    let (iri, blank, literal) =
      (matches!(term, Term::NamedNode(_)), matches!(term, Term::BlankNode(_)), matches!(term, Term::Literal(_)));
    match self {
      NodeKind::Iri => iri,
      NodeKind::BlankNode => blank,
      NodeKind::Literal => literal,
      NodeKind::BlankNodeOrIri => blank || iri,
      NodeKind::BlankNodeOrLiteral => blank || literal,
      NodeKind::IriOrLiteral => iri || literal,
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use oxrdf::Literal;

  fn lit(v: &str, dt: NamedNodeRef<'_>) -> Term {
    Literal::new_typed_literal(v, dt).into()
  }

  #[test]
  fn numeric_comparison_crosses_datatypes() {
    assert_eq!(compare(&lit("1", xsd::INTEGER), &lit("1.0", xsd::DECIMAL)), Some(Ordering::Equal));
    assert_eq!(compare(&lit("1", xsd::INTEGER), &lit("1.5e0", xsd::DOUBLE)), Some(Ordering::Less));
    assert_eq!(compare(&lit("1", xsd::INTEGER), &lit("a", xsd::STRING)), None);
    assert_eq!(
      compare(&lit("2024-01-01", xsd::DATE), &lit("2023-12-31", xsd::DATE)),
      Some(Ordering::Greater)
    );
  }
}
