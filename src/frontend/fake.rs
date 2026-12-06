#![forbid(unsafe_code)]
use super::{Diagnostic, ast::*, format::fmt_str};
use crate::ir::Base;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9e37_79b9_7f4a_7c15
        } else {
            seed
        })
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
}

pub fn generate(ast: &Program, rows: usize, seed: u64) -> Result<String, Diagnostic> {
    let mut schemas = BTreeMap::new();
    let mut sources = Vec::new();
    let mut existing_titles = BTreeSet::new();
    let mut secrets = BTreeSet::new();

    for decl in &ast.decls {
        match decl {
            Decl::Schema(s) => {
                schemas.insert(s.name.name.clone(), s);
            }
            Decl::Source(s) => {
                if let InputSpec::Https {
                    auth_secret: Some(sec),
                    ..
                } = &s.input
                {
                    secrets.insert(sec.clone());
                }
                sources.push(s);
            }
            Decl::Pipeline(p) => collect_flow_secrets(&p.flow, &mut secrets),
            Decl::Sink(s) => collect_flow_secrets(&s.flow, &mut secrets),
            Decl::Test(t) => {
                existing_titles.insert(t.title.clone());
            }
            _ => (),
        }
    }

    let mut title = format!("synthetic_{seed}");
    let mut suffix = 1usize;
    while existing_titles.contains(&title) {
        suffix += 1;
        title = format!("synthetic_{seed}_{suffix}");
    }

    let mut rng = Rng::new(seed);
    let mut out = String::new();
    let _ = writeln!(out, "test {} {{", fmt_str(&title));

    for sec in &secrets {
        let mut tok = String::new();
        for _ in 0..4 {
            let _ = write!(tok, "{:08x}", (rng.next_u64() & 0xffff_ffff) as u32);
        }
        let _ = writeln!(out, "  fake_secret({}, {})", fmt_str(sec), fmt_str(&tok));
    }

    for src in &sources {
        let Some(schema) = schemas.get(&src.schema.name).copied() else {
            return Err(Diagnostic::new(
                "E0101",
                Some(src.schema.span),
                format!(
                    "unknown schema '{}' on source '{}'",
                    src.schema.name, src.name.name
                ),
            ));
        };
        let key_cols: BTreeSet<&str> = schema
            .keys
            .iter()
            .flat_map(|(k, _)| k.iter().map(|i| i.name.as_str()))
            .collect();

        match &src.input {
            InputSpec::Db { .. } | InputSpec::File { .. } => {
                let fn_name = if matches!(src.input, InputSpec::Db { .. }) {
                    "fake_db"
                } else {
                    "fake_file"
                };
                let _ = writeln!(out, "  {fn_name}({}, table {{", src.name.name);
                let headers: Vec<&str> =
                    schema.fields.iter().map(|f| f.name.name.as_str()).collect();
                let _ = writeln!(out, "    | {} |", headers.join(" | "));
                let dashes: Vec<&str> = headers.iter().map(|_| "---").collect();
                let _ = writeln!(out, "    | {} |", dashes.join(" | "));
                for r_idx in 0..rows {
                    let mut cells = Vec::with_capacity(schema.fields.len());
                    for (c_idx, f) in schema.fields.iter().enumerate() {
                        let unique = key_cols.contains(f.name.name.as_str());
                        cells.push(synth_dana_lit(f.ty.0, r_idx, c_idx, unique, &mut rng));
                    }
                    let _ = writeln!(out, "    | {} |", cells.join(" | "));
                }
                out.push_str("  })\n");
            }
            InputSpec::Https { paginate, .. } => {
                let mut objs = Vec::with_capacity(rows);
                for r_idx in 0..rows {
                    let mut kvs = Vec::with_capacity(schema.fields.len());
                    for (c_idx, f) in schema.fields.iter().enumerate() {
                        let raw = f.alias.as_deref().unwrap_or(&f.name.name);
                        let unique = key_cols.contains(f.name.name.as_str());
                        let jv = synth_json_val(f.ty.0, r_idx, c_idx, unique, &mut rng);
                        kvs.push(format!("{}:{jv}", fmt_str(raw)));
                    }
                    objs.push(format!("{{{}}}", kvs.join(",")));
                }
                let arr = format!("[{}]", objs.join(","));
                let page_json = match paginate {
                    PagesSpec::Single { items, .. } => {
                        format!("{{{}:{arr}}}", fmt_str(items))
                    }
                    PagesSpec::PageNumber {
                        items, has_more, ..
                    } => {
                        format!("{{{}:{arr},{}:false}}", fmt_str(items), fmt_str(has_more))
                    }
                    PagesSpec::Cursor { items, next, .. } => {
                        format!("{{{}:{arr},{}:null}}", fmt_str(items), fmt_str(next))
                    }
                    PagesSpec::LinkHeader { items, .. } => {
                        format!("{{\"body\":{{{}:{arr}}},\"link\":null}}", fmt_str(items))
                    }
                };
                let _ = writeln!(
                    out,
                    "  fake_https({}, {})",
                    src.name.name,
                    fmt_str(&page_json)
                );
            }
        }
    }

    out.push_str("  assert true\n}\n");
    Ok(out)
}

fn collect_flow_secrets(flow: &Flow, out: &mut BTreeSet<String>) {
    for v in &flow.verbs {
        if let VerbKind::Pseudonymize { key, .. } = &v.kind {
            out.insert(key.clone());
        }
    }
}

fn synth_dana_lit(
    base: Base,
    row_idx: usize,
    col_idx: usize,
    unique: bool,
    rng: &mut Rng,
) -> String {
    let n = if unique {
        row_idx as u64 + 1
    } else {
        (rng.next_u64() % 100) + 1 + row_idx as u64 + col_idx as u64
    };
    match base {
        Base::Int => n.to_string(),
        Base::Decimal => format!("{n}.00"),
        Base::Float => format!("{n}.5f"),
        Base::Bool => if n.is_multiple_of(2) { "true" } else { "false" }.into(),
        Base::Text => fmt_str(&format!("v_{col_idx}_{n}")),
        Base::Bytes => format!("Bytes(\"{:02x}\")", (n & 0xff) as u8),
        Base::Date => {
            let day = (n % 28) + 1;
            format!("Date(\"2026-01-{day:02}\")")
        }
        Base::Timestamp => {
            let sec = n % 60;
            format!("Timestamp(\"2026-01-01T00:00:{sec:02}Z\")")
        }
        Base::Duration => format!("Duration(\"PT{n}S\")"),
    }
}

fn synth_json_val(
    base: Base,
    row_idx: usize,
    col_idx: usize,
    unique: bool,
    rng: &mut Rng,
) -> String {
    let n = if unique {
        row_idx as u64 + 1
    } else {
        (rng.next_u64() % 100) + 1 + row_idx as u64 + col_idx as u64
    };
    match base {
        Base::Int => n.to_string(),
        Base::Decimal => format!("{n}.00"),
        Base::Float => format!("{n}.5"),
        Base::Bool => if n.is_multiple_of(2) { "true" } else { "false" }.into(),
        Base::Text => fmt_str(&format!("v_{col_idx}_{n}")),
        Base::Bytes => fmt_str(&format!("{:02x}", (n & 0xff) as u8)),
        Base::Date => {
            let day = (n % 28) + 1;
            fmt_str(&format!("2026-01-{day:02}"))
        }
        Base::Timestamp => {
            let sec = n % 60;
            fmt_str(&format!("2026-01-01T00:00:{sec:02}Z"))
        }
        Base::Duration => fmt_str(&format!("PT{n}S")),
    }
}
