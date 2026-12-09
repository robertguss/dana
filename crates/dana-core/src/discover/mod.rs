#![forbid(unsafe_code)]

pub mod catalog;
pub mod lineage;
pub mod quarantine;

use crate::frontend::json::Json;
use crate::ir::{Base, Gen, Label, Risk, ScalarTy, Trust};

#[must_use]
pub fn base_type_name(base: Base) -> &'static str {
    match base {
        Base::Int => "Int",
        Base::Decimal => "Decimal",
        Base::Float => "Float",
        Base::Bool => "Bool",
        Base::Text => "Text",
        Base::Bytes => "Bytes",
        Base::Date => "Date",
        Base::Timestamp => "Timestamp",
        Base::Duration => "Duration",
    }
}

#[must_use]
pub fn scalar_ty_name(ty: ScalarTy) -> String {
    let base = base_type_name(ty.base);
    if ty.nullable {
        format!("{base}?")
    } else {
        base.to_owned()
    }
}

#[must_use]
pub fn trust_name(trust: Trust) -> &'static str {
    match trust {
        Trust::Trusted => "trusted",
        Trust::Untrusted => "untrusted",
    }
}

#[must_use]
pub fn risk_name(risk: Risk) -> &'static str {
    match risk {
        Risk::Current => "current",
        Risk::FannedOut => "fanned_out",
        Risk::NonAdditive => "non_additive",
    }
}

#[must_use]
pub fn gen_name(g: Gen) -> &'static str {
    match g {
        Gen::Raw => "raw",
        Gen::Bucketed => "bucketed",
        Gen::Coarsened => "coarsened",
        Gen::Rounded => "rounded",
    }
}

#[must_use]
pub fn string_array(items: &[String]) -> Json {
    Json::Array(items.iter().cloned().map(Json::String).collect())
}

#[must_use]
pub fn label_json(label: &Label) -> Json {
    Json::Object(vec![
        ("tags".into(), string_array(&label.tags)),
        ("trust".into(), Json::String(trust_name(label.trust).into())),
    ])
}
