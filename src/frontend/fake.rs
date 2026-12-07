#![forbid(unsafe_code)]
use super::{
    Diagnostic,
    ast::*,
    format::fmt_str,
    literal::{
        parse_date, parse_decimal_lit, parse_duration, parse_float_lit, parse_int_lit,
        parse_timestamp,
    },
    resolve,
    types::{ExprLowerCtx, IrBudget, check_expr_ty},
};
use crate::{
    ir::{
        Base, ColGrain, Expr as IrExpr, Field, Gen, Label, Payload, Risk, ScalarTy, Trust, Value,
        unhex,
    },
    oracle::scalar::eval_expr,
};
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

struct CellOut {
    dana: String,
    json: String,
    val: Value,
}

pub fn generate(ast: &Program, rows: usize, seed: u64) -> Result<String, Diagnostic> {
    let _ = resolve::resolve(ast)?;
    let mut schemas = BTreeMap::new();
    let mut fns = BTreeMap::new();
    let mut sources = Vec::new();
    let mut existing_titles = BTreeSet::new();
    let mut secrets = BTreeSet::new();

    for decl in &ast.decls {
        match decl {
            Decl::Schema(s) => {
                schemas.insert(s.name.name.clone(), s);
            }
            Decl::Fn(f) => {
                fns.insert(f.name.name.clone(), f);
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
    let ir_budget = IrBudget::default();
    let mut out = String::new();
    let _ = writeln!(out, "test {} {{", fmt_str(&title));

    if sources.is_empty() {
        let mut emitted = false;
        for schema in schemas.values() {
            let gen_rows = synthesize_schema_rows(schema, &fns, rows, &mut rng, &ir_budget)?;
            for r in &gen_rows {
                for cell in r {
                    let _ = writeln!(out, "  assert {} == {}", cell.dana, cell.dana);
                    emitted = true;
                }
            }
        }
        if !emitted {
            out.push_str("  assert true\n");
        }
        out.push_str("}\n");
        return Ok(out);
    }

    for sec in &secrets {
        let mut tok = String::new();
        for _ in 0..8 {
            let _ = write!(tok, "{:08x}", (rng.next_u64() & 0xffff_ffff) as u32);
        }
        let _ = writeln!(out, "  fake_secret({}, {})", fmt_str(sec), fmt_str(&tok));
    }

    let mut assertions = Vec::with_capacity(sources.len());
    for src in &sources {
        let schema = schemas.get(&src.schema.name).copied().ok_or_else(|| {
            Diagnostic::new(
                "E0101",
                Some(src.schema.span),
                format!(
                    "unknown schema '{}' on source '{}'",
                    src.schema.name, src.name.name
                ),
            )
        })?;
        let gen_rows = synthesize_schema_rows(schema, &fns, rows, &mut rng, &ir_budget)?;
        let headers: Vec<&str> = schema.fields.iter().map(|f| f.name.name.as_str()).collect();

        match &src.input {
            InputSpec::Db { .. } | InputSpec::File { .. } => {
                let is_db = matches!(src.input, InputSpec::Db { .. });
                let fn_name = if is_db { "fake_db" } else { "fake_file" };
                let _ = writeln!(out, "  {fn_name}({}, table {{", src.name.name);
                write_table_body(&headers, &gen_rows, &mut out);
                out.push_str("  })\n");
                let ref_str = if is_db {
                    src.name.name.clone()
                } else {
                    format!("{}.ok", src.name.name)
                };
                let mut expected_rows = gen_rows;
                if is_db {
                    sort_db_rows(schema, &mut expected_rows);
                }
                assertions.push((ref_str, headers, expected_rows));
            }
            InputSpec::Https { paginate, .. } => {
                let mut objs = Vec::with_capacity(gen_rows.len());
                for r in &gen_rows {
                    let mut kvs = Vec::with_capacity(schema.fields.len());
                    for (f, cell) in schema.fields.iter().zip(r) {
                        let raw = f.alias.as_deref().unwrap_or(&f.name.name);
                        kvs.push(format!("{}:{}", fmt_str(raw), cell.json));
                    }
                    objs.push(format!("{{{}}}", kvs.join(",")));
                }
                let arr = format!("[{}]", objs.join(","));
                let page_json = match paginate {
                    PagesSpec::Single { items, .. } => format!("{{{}:{arr}}}", fmt_str(items)),
                    PagesSpec::PageNumber {
                        items, has_more, ..
                    } => format!("{{{}:{arr},{}:false}}", fmt_str(items), fmt_str(has_more)),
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
                assertions.push((format!("{}.ok", src.name.name), headers, gen_rows));
            }
        }
    }

    for (ref_str, headers, expected_rows) in assertions {
        let _ = writeln!(out, "  assert table({ref_str}) == table {{");
        write_table_body(&headers, &expected_rows, &mut out);
        out.push_str("  }\n");
    }
    out.push_str("}\n");
    Ok(out)
}

fn write_table_body(headers: &[&str], rows: &[Vec<CellOut>], out: &mut String) {
    let _ = writeln!(out, "    | {} |", headers.join(" | "));
    let dashes: Vec<&str> = headers.iter().map(|_| "---").collect();
    let _ = writeln!(out, "    | {} |", dashes.join(" | "));
    for r in rows {
        let cells: Vec<&str> = r.iter().map(|c| c.dana.as_str()).collect();
        let _ = writeln!(out, "    | {} |", cells.join(" | "));
    }
}

fn sort_db_rows(schema: &SchemaDecl, rows: &mut [Vec<CellOut>]) {
    let key_indices: Vec<usize> = if let Some((first_key, _)) = schema.keys.first() {
        let mut names: Vec<String> = first_key.iter().map(|i| i.name.clone()).collect();
        names.sort();
        names.dedup();
        names
            .iter()
            .filter_map(|n| schema.fields.iter().position(|f| f.name.name == *n))
            .collect()
    } else {
        (0..schema.fields.len()).collect()
    };
    rows.sort_by(|a, b| {
        for &idx in &key_indices {
            let ord = cmp_val(&a[idx].val, &b[idx].val);
            if ord != std::cmp::Ordering::Equal {
                return ord;
            }
        }
        std::cmp::Ordering::Equal
    });
}

fn cmp_val(a: &Value, b: &Value) -> std::cmp::Ordering {
    match (&a.1, &b.1) {
        (Payload::None, Payload::None) => std::cmp::Ordering::Equal,
        (Payload::None, _) => std::cmp::Ordering::Less,
        (_, Payload::None) => std::cmp::Ordering::Greater,
        (Payload::Int(x), Payload::Int(y)) => x.cmp(y),
        (Payload::Decimal(x), Payload::Decimal(y)) => x.cmp(y),
        (Payload::Float(x), Payload::Float(y)) => f64::from_bits(*x).total_cmp(&f64::from_bits(*y)),
        (Payload::Bool(x), Payload::Bool(y)) => x.cmp(y),
        (Payload::Text(x), Payload::Text(y)) => x.cmp(y),
        (Payload::Bytes(x), Payload::Bytes(y)) => x.cmp(y),
        (Payload::Date(x), Payload::Date(y)) => x.cmp(y),
        (Payload::Timestamp(x), Payload::Timestamp(y)) => x.cmp(y),
        (Payload::Duration(x), Payload::Duration(y)) => x.cmp(y),
        _ => std::cmp::Ordering::Equal,
    }
}

fn synthesize_schema_rows(
    schema: &SchemaDecl,
    fns: &BTreeMap<String, &FnDecl>,
    rows: usize,
    rng: &mut Rng,
    ir_budget: &IrBudget,
) -> Result<Vec<Vec<CellOut>>, Diagnostic> {
    for (k, sp) in &schema.keys {
        if k.len() == 1
            && rows > 2
            && schema
                .fields
                .iter()
                .any(|f| f.name.name == k[0].name && f.ty.0 == Base::Bool)
        {
            return Err(Diagnostic::new(
                "E0301",
                Some(*sp),
                format!(
                    "cannot generate {rows} unique rows for single-column Bool key '.{}'",
                    k[0].name
                ),
            ));
        }
    }

    let ir_fields: Vec<Field> = schema
        .fields
        .iter()
        .map(|f| {
            Field(
                f.name.name.clone(),
                f.ty,
                Label(Vec::new(), Trust::Trusted),
                ColGrain(Risk::Current, Vec::new()),
                Gen::Raw,
            )
        })
        .collect();
    let empty_vars = BTreeMap::new();
    let expr_ctx = ExprLowerCtx {
        fields: &ir_fields,
        vars: &empty_vars,
        fns,
        ir_budget,
    };
    let mut constraints: Vec<(usize, IrExpr)> = Vec::new();
    let mut text_hints: Vec<Vec<String>> = vec![Vec::new(); schema.fields.len()];
    for (idx, f) in schema.fields.iter().enumerate() {
        if let Some(cond) = &f.constraint {
            collect_contains_hints(cond, &f.name.name, &mut text_hints[idx]);
            let ir_c = check_expr_ty(cond, ScalarTy(Base::Bool, false), &expr_ctx)?;
            constraints.push((idx, ir_c));
        }
    }

    let key_cols: BTreeSet<&str> = schema
        .keys
        .iter()
        .flat_map(|(k, _)| k.iter().map(|i| i.name.as_str()))
        .collect();

    let mut out_rows = Vec::with_capacity(rows);
    for r_idx in 0..rows {
        let mut accepted = None;
        for attempt in 0..128u64 {
            let mut candidate = Vec::with_capacity(schema.fields.len());
            for (c_idx, f) in schema.fields.iter().enumerate() {
                let unique = key_cols.contains(f.name.name.as_str());
                let cell =
                    synth_cell(f.ty, r_idx, c_idx, unique, attempt, &text_hints[c_idx], rng)?;
                candidate.push(cell);
            }
            let vals: Vec<Value> = candidate.iter().map(|c| c.val.clone()).collect();
            let ok = constraints.iter().all(|(_, cond)| {
                eval_expr(cond, &ir_fields, &vals).is_ok_and(|v| v.1 == Payload::Bool(true))
            });
            if ok {
                accepted = Some(candidate);
                break;
            }
        }
        let Some(valid_row) = accepted else {
            return Err(Diagnostic::new(
                "E0301",
                Some(schema.span),
                format!(
                    "could not synthesize row {} satisfying constraints on schema '{}'",
                    r_idx + 1,
                    schema.name.name
                ),
            ));
        };
        out_rows.push(valid_row);
    }
    Ok(out_rows)
}

fn collect_contains_hints(expr: &Expr, target_field: &str, out: &mut Vec<String>) {
    let mut stack = vec![expr];
    while let Some(e) = stack.pop() {
        match &e.kind {
            ExprKind::Method(recv, MethodKind::Contains(arg)) => {
                if let (ExprKind::Field(fname), ExprKind::Lit(Lit::Str(sub))) =
                    (&recv.kind, &arg.kind)
                    && fname == target_field
                    && !sub.is_empty()
                    && !out.contains(sub)
                {
                    out.push(sub.clone());
                }
                stack.push(recv);
                stack.push(arg);
            }
            ExprKind::Paren(x)
            | ExprKind::Bucket(x, _)
            | ExprKind::Coarsen(x)
            | ExprKind::ValidateToken(x)
            | ExprKind::ToDecimal(x)
            | ExprKind::Un(_, x)
            | ExprKind::Method(x, _) => stack.push(x),
            ExprKind::If(c, a, b) => stack.extend([c.as_ref(), a.as_ref(), b.as_ref()]),
            ExprKind::Bin(_, a, b) => stack.extend([a.as_ref(), b.as_ref()]),
            ExprKind::Call(_, args) => stack.extend(args),
            ExprKind::Interpolate(_, parts) => {
                for (x, _) in parts {
                    stack.push(x);
                }
            }
            ExprKind::Lit(_) | ExprKind::Var(_) | ExprKind::Field(_) => {}
        }
    }
}

fn synth_cell(
    ty: ScalarTy,
    row_idx: usize,
    col_idx: usize,
    unique: bool,
    attempt: u64,
    hints: &[String],
    rng: &mut Rng,
) -> Result<CellOut, Diagnostic> {
    let base_offset = attempt * 1_000;
    let n = if unique {
        base_offset + row_idx as u64 + 1
    } else {
        base_offset + (rng.next_u64() % 100) + 1 + row_idx as u64 + col_idx as u64
    };
    let req_ty = ScalarTy(ty.0, false);
    let (dana, json, payload) = match ty.0 {
        Base::Int => {
            let s = n.to_string();
            let v = parse_int_lit(&s, false, None)?;
            (s.clone(), s, Payload::Int(v))
        }
        Base::Decimal => {
            let s = format!("{n}.00");
            let v = parse_decimal_lit(&s, false, None)?;
            (s.clone(), s, Payload::Decimal(v))
        }
        Base::Float => {
            let raw = format!("{n}.5");
            let v = parse_float_lit(&raw, false, None)?;
            (format!("{raw}f"), raw, Payload::Float(v))
        }
        Base::Bool => {
            let b = n.is_multiple_of(2);
            let s = if b { "true" } else { "false" }.to_owned();
            (s.clone(), s, Payload::Bool(b))
        }
        Base::Text => {
            let raw = if hints.is_empty() {
                format!("v_{col_idx}_{n}")
            } else if hints.len() == 1 && hints[0] == "@" {
                format!("v_{col_idx}_{n}@example.org")
            } else {
                format!("v_{col_idx}_{n}_{}", hints.join("_"))
            };
            let q = fmt_str(&raw);
            (q.clone(), q, Payload::Text(raw))
        }
        Base::Bytes => {
            let hex_s = format!("{n:08x}");
            let bytes =
                unhex(&hex_s).map_err(|_| Diagnostic::new("E0301", None, "synthetic hex error"))?;
            (
                format!("Bytes({})", fmt_str(&hex_s)),
                fmt_str(&hex_s),
                Payload::Bytes(bytes),
            )
        }
        Base::Date => {
            let iso = ymd_from_offset(n);
            let d = parse_date(&iso, None)?;
            (
                format!("Date({})", fmt_str(&iso)),
                fmt_str(&iso),
                Payload::Date(d),
            )
        }
        Base::Timestamp => {
            let day_off = n / 86_400;
            let rem = n % 86_400;
            let hh = rem / 3600;
            let mm = (rem % 3600) / 60;
            let ss = rem % 60;
            let date_part = ymd_from_offset(day_off);
            let iso = format!("{date_part}T{hh:02}:{mm:02}:{ss:02}Z");
            let ts = parse_timestamp(&iso, None)?;
            (
                format!("Timestamp({})", fmt_str(&iso)),
                fmt_str(&iso),
                Payload::Timestamp(ts),
            )
        }
        Base::Duration => {
            let iso = format!("PT{n}S");
            let dur = parse_duration(&iso, None)?;
            (
                format!("Duration({})", fmt_str(&iso)),
                fmt_str(&iso),
                Payload::Duration(dur),
            )
        }
    };
    let _ = req_ty;
    Ok(CellOut {
        dana,
        json,
        val: Value(ty, payload),
    })
}

fn ymd_from_offset(day_offset: u64) -> String {
    let mut y = 2026i32;
    let mut rem = day_offset % 2_000_000;
    loop {
        let leap = y % 4 == 0 && (y % 100 != 0 || y % 400 == 0);
        let y_days = if leap { 366 } else { 365 };
        if rem < y_days {
            let months: [u64; 12] = [
                31,
                if leap { 29 } else { 28 },
                31,
                30,
                31,
                30,
                31,
                31,
                30,
                31,
                30,
                31,
            ];
            for (m, &md) in (1u32..).zip(&months) {
                if rem < md {
                    let d = rem + 1;
                    return format!("{y:04}-{m:02}-{d:02}");
                }
                rem -= md;
            }
        }
        rem -= y_days;
        y = if y >= 9998 { 1970 } else { y + 1 };
    }
}
