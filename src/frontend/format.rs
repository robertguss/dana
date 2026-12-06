#![forbid(unsafe_code)]
use super::ast::*;
use crate::ir::{Arm, Base, Kind, Mode, ScalarTy};
use std::fmt::Write;

pub fn format_program(program: &Program) -> String {
    let mut out = String::new();
    for (idx, decl) in program.decls.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        format_decl(decl, &mut out);
        out.push('\n');
    }
    out
}

fn format_decl(decl: &Decl, out: &mut String) {
    match decl {
        Decl::Tag(id, _) => {
            let _ = write!(out, "tag {}", id.name);
        }
        Decl::Schema(s) => format_schema(s, out),
        Decl::Source(s) => format_source(s, out),
        Decl::Pipeline(p) => format_pipeline(p, out),
        Decl::Fn(f) => format_fn(f, out),
        Decl::Sink(s) => format_sink(s, out),
        Decl::Test(t) => format_test(t, out),
    }
}

fn format_schema(s: &SchemaDecl, out: &mut String) {
    let _ = writeln!(out, "schema {} {{", s.name.name);
    for f in &s.fields {
        let _ = write!(out, "  {}: {}", f.name.name, fmt_ty(f.ty));
        if let Some(alias) = &f.alias {
            let _ = write!(out, " from {}", fmt_str(alias));
        }
        if !f.labels.is_empty() {
            let tags: Vec<&str> = f.labels.iter().map(|i| i.name.as_str()).collect();
            let _ = write!(out, " [{}]", tags.join(", "));
        }
        if let Some(cond) = &f.constraint {
            let _ = write!(out, " where {}", fmt_expr(cond));
        }
        out.push('\n');
    }
    for (key, _) in &s.keys {
        let cols: Vec<String> = key.iter().map(|k| format!(".{}", k.name)).collect();
        let _ = writeln!(out, "  key({})", cols.join(", "));
    }
    out.push('}');
}

fn format_source(s: &SourceDecl, out: &mut String) {
    let _ = write!(out, "source {} = ", s.name.name);
    match &s.input {
        InputSpec::Db { conn, table, .. } => {
            let _ = write!(out, "db({}, {})", conn.name, fmt_str(table));
        }
        InputSpec::File { path, .. } => {
            let _ = write!(out, "file({})", fmt_str(path));
        }
        InputSpec::Https {
            host,
            path,
            auth_secret,
            paginate,
            allows,
            ..
        } => {
            out.push_str("https(\n");
            let _ = writeln!(out, "  host: {},", fmt_str(host));
            let _ = writeln!(out, "  path: {},", fmt_str(path));
            if let Some(sec) = auth_secret {
                let _ = writeln!(out, "  auth: bearer(secret({})),", fmt_str(sec));
            }
            let _ = write!(out, "  paginate: {}", fmt_pages(paginate));
            if let Some(perms) = allows {
                let _ = write!(out, ",\n  allows: [{}]", fmt_idents(perms));
            }
            out.push_str("\n)");
        }
    }
    let _ = write!(out, " as {}", s.schema.name);
}

fn fmt_pages(p: &PagesSpec) -> String {
    match p {
        PagesSpec::Single { items, .. } => format!("single(items: {})", fmt_str(items)),
        PagesSpec::PageNumber {
            param,
            per_page,
            items,
            has_more,
            max_pages,
            ..
        } => format!(
            "page_number(param: {}, per_page: {}, items: {}, has_more: {}, max_pages: {})",
            fmt_str(param),
            per_page.raw,
            fmt_str(items),
            fmt_str(has_more),
            max_pages.raw
        ),
        PagesSpec::Cursor {
            param,
            items,
            next,
            max_pages,
            ..
        } => format!(
            "cursor(param: {}, items: {}, next: {}, max_pages: {})",
            fmt_str(param),
            fmt_str(items),
            fmt_str(next),
            max_pages.raw
        ),
        PagesSpec::LinkHeader {
            items, max_pages, ..
        } => format!(
            "link_header(items: {}, max_pages: {})",
            fmt_str(items),
            max_pages.raw
        ),
    }
}

fn format_pipeline(p: &PipelineDecl, out: &mut String) {
    let _ = write!(out, "pipeline {}", p.name.name);
    if !p.params.is_empty() {
        let params: Vec<String> = p
            .params
            .iter()
            .map(|x| format!("{}: Table({})", x.name.name, x.schema.name))
            .collect();
        let _ = write!(out, "({})", params.join(", "));
    }
    out.push_str(" = ");
    format_flow(&p.flow, out);
}

fn format_fn(f: &FnDecl, out: &mut String) {
    let params: Vec<String> = f
        .params
        .iter()
        .map(|p| format!("{}: {}", p.name.name, fmt_ty(p.ty)))
        .collect();
    let _ = write!(
        out,
        "fn {}({}) -> {} {{ {} }}",
        f.name.name,
        params.join(", "),
        fmt_ty(f.ret),
        fmt_expr(&f.body)
    );
}

fn format_sink(s: &SinkDecl, out: &mut String) {
    let _ = write!(out, "sink {} = ", s.name.name);
    match &s.dest {
        DestSpec::Stdout { .. } => out.push_str("stdout"),
        DestSpec::File {
            path,
            private,
            sanitize,
            allows,
            ..
        } => {
            let _ = write!(out, "file({}", fmt_str(path));
            if let Some(priv_flag) = private {
                let _ = write!(out, ", private: {priv_flag}");
            }
            if let Some(san_flag) = sanitize {
                let _ = write!(out, ", sanitize_formulas: {san_flag}");
            }
            if let Some(perms) = allows {
                let _ = write!(out, ", allows: [{}]", fmt_idents(perms));
            }
            out.push(')');
        }
        DestSpec::DbUpsert {
            conn,
            table,
            keys,
            allows,
            ..
        } => {
            let key_str: Vec<String> = keys.iter().map(|k| format!(".{}", k.name)).collect();
            let _ = write!(
                out,
                "db_upsert({}, {}, key: {}",
                conn.name,
                fmt_str(table),
                key_str.join(", ")
            );
            if let Some(perms) = allows {
                let _ = write!(out, ", allows: [{}]", fmt_idents(perms));
            }
            out.push(')');
        }
    }
    out.push_str(" from ");
    format_flow(&s.flow, out);
}

fn format_flow(flow: &Flow, out: &mut String) {
    out.push_str(&fmt_ref(&flow.head));
    for v in &flow.verbs {
        out.push_str("\n  |> ");
        format_verb(v, out);
    }
}

fn fmt_ref(r: &TableRef) -> String {
    match r {
        TableRef::Name(id) => id.name.clone(),
        TableRef::Arm(id, arm, _) => {
            let s = match arm {
                Arm::Ok => "ok",
                Arm::Bad => "bad",
            };
            format!("{}.{s}", id.name)
        }
        TableRef::Call(id, args, _) => {
            let rendered: Vec<String> = args.iter().map(fmt_ref).collect();
            format!("{}({})", id.name, rendered.join(", "))
        }
    }
}

fn format_verb(v: &Verb, out: &mut String) {
    match &v.kind {
        VerbKind::Where(e) => {
            let _ = write!(out, "where({})", fmt_expr(e));
        }
        VerbKind::Select(cols) => {
            let _ = write!(out, "select({})", fmt_cols(cols));
        }
        VerbKind::Drop(cols) => {
            let _ = write!(out, "drop({})", fmt_cols(cols));
        }
        VerbKind::Rename(pairs) => {
            let ps: Vec<String> = pairs
                .iter()
                .map(|(n, o)| format!("{}: .{}", n.name, o.name))
                .collect();
            let _ = write!(out, "rename({})", ps.join(", "));
        }
        VerbKind::Derive(binds) => {
            let bs: Vec<String> = binds
                .iter()
                .map(|(n, e)| format!("{}: {}", n.name, fmt_expr(e)))
                .collect();
            let _ = write!(out, "derive({})", bs.join(", "));
        }
        VerbKind::Sort(orders) => {
            let _ = write!(out, "sort({})", fmt_orders(orders));
        }
        VerbKind::Limit(n) => {
            let _ = write!(out, "limit({})", n.raw);
        }
        VerbKind::Distinct => out.push_str("distinct"),
        VerbKind::DedupeBy(cols) => {
            let _ = write!(out, "dedupe_by({})", fmt_cols(cols));
        }
        VerbKind::Join(kind, r, on) => {
            let kw = match kind {
                Kind::One => "join_one",
                Kind::ManyToOne => "join_many_to_one",
                Kind::Many => "join_many",
                Kind::LeftOne => "left_join_one",
                Kind::LeftManyToOne => "left_join_many_to_one",
                Kind::LeftMany => "left_join_many",
                Kind::Semi => "semi_join",
                Kind::Anti => "anti_join",
            };
            let _ = write!(out, "{kw}({}, on: {})", fmt_ref(r), fmt_cols(on));
        }
        VerbKind::Union(r) => {
            let _ = write!(out, "union({})", fmt_ref(r));
        }
        VerbKind::Summarize(groups, aggs) => {
            if !groups.is_empty() {
                let _ = write!(out, "group_by({})\n  |> ", fmt_cols(groups));
            }
            let gs: Vec<String> = aggs
                .iter()
                .map(|(n, a)| format!("{}: {}", n.name, fmt_agg(a)))
                .collect();
            let _ = write!(out, "summarize({})", gs.join(", "));
        }
        VerbKind::Window(part, orders, wins) => {
            out.push_str("window(");
            if !part.is_empty() {
                let _ = write!(out, "partition_by: [{}], ", fmt_cols(part));
            }
            let ws: Vec<String> = wins
                .iter()
                .map(|(n, w)| format!("{}: {}", n.name, fmt_win(w)))
                .collect();
            let _ = write!(
                out,
                "order_by: [{}], {})",
                fmt_orders(orders),
                ws.join(", ")
            );
        }
        VerbKind::PivotWider {
            names,
            values,
            columns,
        } => {
            let _ = write!(
                out,
                "pivot_wider(names: .{}, values: .{}, columns: [{}])",
                names.name,
                values.name,
                fmt_idents(columns)
            );
        }
        VerbKind::PivotLonger {
            cols,
            names,
            values,
        } => {
            let _ = write!(
                out,
                "pivot_longer([{}], names: {}, values: {})",
                fmt_cols(cols),
                names.name,
                values.name
            );
        }
        VerbKind::Redact(cols) => {
            let _ = write!(out, "redact({})", fmt_cols(cols));
        }
        VerbKind::Pseudonymize { col, key, version } => {
            let _ = write!(
                out,
                "pseudonymize(.{}, key: secret({}), version: {})",
                col.name,
                fmt_str(key),
                version.raw
            );
        }
        VerbKind::SuppressSmallGroups {
            min,
            distinct_by,
            mode,
        } => {
            let _ = write!(
                out,
                "suppress_small_groups(min: {}, distinct_by: .{}",
                min.raw, distinct_by.name
            );
            if let Some(m) = mode {
                let m_str = match m {
                    Mode::Drop => "drop",
                    Mode::Mask => "mask",
                };
                let _ = write!(out, ", mode: {m_str}");
            }
            out.push(')');
        }
        VerbKind::SuppressSmallCells {
            min,
            distinct_by,
            columns,
        } => {
            let _ = write!(
                out,
                "suppress_small_cells(min: {}, distinct_by: .{}, columns: [{}])",
                min.raw,
                distinct_by.name,
                fmt_cols(columns)
            );
        }
        VerbKind::Shuffle => out.push_str("shuffle"),
        VerbKind::Declassify { col, reason } => {
            let _ = write!(
                out,
                "declassify(.{}, reason: {})",
                col.name,
                fmt_str(reason)
            );
        }
    }
}

fn fmt_agg(a: &AggSpec) -> String {
    match a {
        AggSpec::Count => "count()".into(),
        AggSpec::CountDistinct(e) => format!("count_distinct({})", fmt_expr(e)),
        AggSpec::CountIf(e) => format!("count_if({})", fmt_expr(e)),
        AggSpec::Sum(e) => format!("sum({})", fmt_expr(e)),
        AggSpec::Mean(e) => format!("mean({})", fmt_expr(e)),
        AggSpec::Stddev(e) => format!("stddev({})", fmt_expr(e)),
        AggSpec::Variance(e) => format!("variance({})", fmt_expr(e)),
        AggSpec::Min(e) => format!("min({})", fmt_expr(e)),
        AggSpec::Max(e) => format!("max({})", fmt_expr(e)),
        AggSpec::Median(e) => format!("median({})", fmt_expr(e)),
        AggSpec::Percentile(e, p) => format!("percentile({}, {})", fmt_expr(e), p.raw),
    }
}

fn fmt_win(w: &WinSpec) -> String {
    match w {
        WinSpec::Lag(e) => format!("lag({})", fmt_expr(e)),
        WinSpec::Lead(e) => format!("lead({})", fmt_expr(e)),
        WinSpec::RowNumber => "row_number()".into(),
        WinSpec::Rank => "rank()".into(),
        WinSpec::RunningSum(e) => format!("running_sum({})", fmt_expr(e)),
        WinSpec::RollingMean(e, n) => format!("rolling_mean({}, {})", fmt_expr(e), n.raw),
    }
}

fn format_test(t: &TestDecl, out: &mut String) {
    let _ = writeln!(out, "test {} {{", fmt_str(&t.title));
    for f in &t.fakes {
        match f {
            FakeSpec::Db(src, tbl, _) => {
                let _ = write!(out, "  fake_db({}, ", src.name);
                format_table_lit(tbl, 2, out);
                out.push_str(")\n");
            }
            FakeSpec::File(src, tbl, _) => {
                let _ = write!(out, "  fake_file({}, ", src.name);
                format_table_lit(tbl, 2, out);
                out.push_str(")\n");
            }
            FakeSpec::Https(src, pages, _) => {
                let ps: Vec<String> = pages.iter().map(|s| fmt_str(s)).collect();
                let _ = writeln!(out, "  fake_https({}, {})", src.name, ps.join(", "));
            }
            FakeSpec::Secret(k, v, _) => {
                let _ = writeln!(out, "  fake_secret({}, {})", fmt_str(k), fmt_str(v));
            }
        }
    }
    for a in &t.assertions {
        match a {
            AssertionSpec::Bool(e, _) => {
                let _ = writeln!(out, "  assert {}", fmt_expr(e));
            }
            AssertionSpec::TableEq(r, tbl, _) => {
                let _ = write!(out, "  assert table({}) == ", fmt_ref(r));
                format_table_lit(tbl, 2, out);
                out.push('\n');
            }
        }
    }
    out.push('}');
}

fn format_table_lit(tbl: &TableLit, indent: usize, out: &mut String) {
    let pad = " ".repeat(indent);
    let inner = " ".repeat(indent + 2);
    out.push_str("table {\n");
    let hdrs: Vec<&str> = tbl.headers.iter().map(|h| h.name.as_str()).collect();
    let _ = writeln!(out, "{inner}| {} |", hdrs.join(" | "));
    let dashes: Vec<&str> = tbl.headers.iter().map(|_| "---").collect();
    let _ = writeln!(out, "{inner}| {} |", dashes.join(" | "));
    for row in &tbl.rows {
        let cells: Vec<String> = row.iter().map(fmt_expr).collect();
        let _ = writeln!(out, "{inner}| {} |", cells.join(" | "));
    }
    let _ = write!(out, "{pad}}}");
}

fn fmt_ty(ty: ScalarTy) -> String {
    let b = match ty.0 {
        Base::Int => "Int",
        Base::Decimal => "Decimal",
        Base::Float => "Float",
        Base::Bool => "Bool",
        Base::Text => "Text",
        Base::Bytes => "Bytes",
        Base::Date => "Date",
        Base::Timestamp => "Timestamp",
        Base::Duration => "Duration",
    };
    if ty.1 { format!("{b}?") } else { b.into() }
}

fn fmt_idents(xs: &[Ident]) -> String {
    xs.iter()
        .map(|i| i.name.as_str())
        .collect::<Vec<_>>()
        .join(", ")
}

fn fmt_cols(xs: &[Ident]) -> String {
    xs.iter()
        .map(|i| format!(".{}", i.name))
        .collect::<Vec<_>>()
        .join(", ")
}

fn fmt_orders(xs: &[OrderSpec]) -> String {
    xs.iter()
        .map(|o| {
            let dir = if o.desc { "desc" } else { "asc" };
            format!("{dir}(.{})", o.col.name)
        })
        .collect::<Vec<_>>()
        .join(", ")
}

pub(crate) fn fmt_str(s: &str) -> String {
    let mut out = String::from("\"");
    fmt_str_inner(s, &mut out);
    out.push('"');
    out
}

fn fmt_str_inner(s: &str, out: &mut String) {
    let bytes = s.as_bytes();
    for (idx, ch) in s.char_indices() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '$' if bytes.get(idx + 1) == Some(&b'{') => out.push_str("\\$"),
            _ => out.push(ch),
        }
    }
}

fn strip_parens(mut e: &Expr) -> &Expr {
    while let ExprKind::Paren(inner) = &e.kind {
        e = inner;
    }
    e
}

fn prec(e: &Expr) -> u8 {
    match &strip_parens(e).kind {
        ExprKind::Bin(op, ..) => match op {
            BinOp::Coalesce => 0,
            BinOp::Or => 1,
            BinOp::And => 2,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => 3,
            BinOp::Add | BinOp::Sub => 4,
            BinOp::Mul | BinOp::Div => 5,
        },
        ExprKind::Un(UnOp::Not, _) => 7,
        ExprKind::Un(UnOp::Neg, _) => 8,
        ExprKind::Method(..) => 9,
        _ => 10,
    }
}

pub(crate) fn fmt_expr(e: &Expr) -> String {
    fmt_expr_min(e, 0)
}

fn fmt_expr_min(root: &Expr, root_min_prec: u8) -> String {
    enum Step<'a> {
        Visit(&'a Expr, u8),
        Combine(&'a Expr, u8, usize),
    }
    let mut stack = vec![Step::Visit(root, root_min_prec)];
    let mut vals: Vec<String> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            Step::Visit(e, min_prec) => {
                let core = strip_parens(e);
                match &core.kind {
                    ExprKind::Lit(lit) => {
                        let rendered = match lit {
                            Lit::Int(s) | Lit::Decimal(s) => s.clone(),
                            Lit::Float(s) => format!("{s}f"),
                            Lit::Str(s) => fmt_str(s),
                            Lit::Bool(b) => b.to_string(),
                            Lit::None => "none".into(),
                            Lit::Typed(base, payload) => {
                                let name = match base {
                                    Base::Bytes => "Bytes",
                                    Base::Date => "Date",
                                    Base::Timestamp => "Timestamp",
                                    Base::Duration => "Duration",
                                    _ => "",
                                };
                                format!("{name}({})", fmt_str(payload))
                            }
                        };
                        vals.push(if prec(core) < min_prec {
                            format!("({rendered})")
                        } else {
                            rendered
                        });
                    }
                    ExprKind::Var(n) => vals.push(n.clone()),
                    ExprKind::Field(n) => vals.push(format!(".{n}")),
                    ExprKind::Paren(_) => vals.push(String::new()),
                    ExprKind::Call(_, args) => {
                        stack.push(Step::Combine(core, min_prec, args.len()));
                        for arg in args.iter().rev() {
                            stack.push(Step::Visit(arg, 0));
                        }
                    }
                    ExprKind::If(c, a, b) => {
                        stack.push(Step::Combine(core, min_prec, 3));
                        stack.push(Step::Visit(b, 0));
                        stack.push(Step::Visit(a, 0));
                        stack.push(Step::Visit(c, 0));
                    }
                    ExprKind::Interpolate(_, parts) => {
                        stack.push(Step::Combine(core, min_prec, parts.len()));
                        for (x, _) in parts.iter().rev() {
                            stack.push(Step::Visit(x, 0));
                        }
                    }
                    ExprKind::Bucket(x, _)
                    | ExprKind::Coarsen(x)
                    | ExprKind::ValidateToken(x)
                    | ExprKind::ToDecimal(x) => {
                        stack.push(Step::Combine(core, min_prec, 1));
                        stack.push(Step::Visit(x, 0));
                    }
                    ExprKind::Method(recv, m) => {
                        if let MethodKind::Contains(arg) = m {
                            stack.push(Step::Combine(core, min_prec, 2));
                            stack.push(Step::Visit(arg, 0));
                            stack.push(Step::Visit(recv, 9));
                        } else {
                            stack.push(Step::Combine(core, min_prec, 1));
                            stack.push(Step::Visit(recv, 9));
                        }
                    }
                    ExprKind::Un(UnOp::Neg, x) => {
                        stack.push(Step::Combine(core, min_prec, 1));
                        stack.push(Step::Visit(x, 9));
                    }
                    ExprKind::Un(UnOp::Not, x) => {
                        stack.push(Step::Combine(core, min_prec, 1));
                        stack.push(Step::Visit(x, 7));
                    }
                    ExprKind::Bin(op, a, b) => {
                        let (l_min, r_min) = match op {
                            BinOp::Coalesce => (1, 0),
                            BinOp::Or => (1, 2),
                            BinOp::And => (2, 3),
                            BinOp::Eq
                            | BinOp::Ne
                            | BinOp::Lt
                            | BinOp::Le
                            | BinOp::Gt
                            | BinOp::Ge => (4, 4),
                            BinOp::Add | BinOp::Sub => (4, 5),
                            BinOp::Mul | BinOp::Div => (5, 7),
                        };
                        stack.push(Step::Combine(core, min_prec, 2));
                        stack.push(Step::Visit(b, r_min));
                        stack.push(Step::Visit(a, l_min));
                    }
                }
            }
            Step::Combine(core, min_prec, n) => {
                let start = vals.len().saturating_sub(n);
                let args: Vec<String> = vals.drain(start..).collect();
                let p = prec(core);
                let rendered = match &core.kind {
                    ExprKind::Call(name, _) => format!("{name}({})", args.join(", ")),
                    ExprKind::If(..) => {
                        format!("if {} {{ {} }} else {{ {} }}", args[0], args[1], args[2])
                    }
                    ExprKind::Interpolate(prefix, parts) => {
                        let mut out = String::from("\"");
                        fmt_str_inner(prefix, &mut out);
                        for (rendered_part, (_, suffix)) in args.iter().zip(parts) {
                            out.push_str("${");
                            out.push_str(rendered_part);
                            out.push('}');
                            fmt_str_inner(suffix, &mut out);
                        }
                        out.push('"');
                        out
                    }
                    ExprKind::Bucket(_, w) => format!("bucket({}, {})", args[0], w.raw),
                    ExprKind::Coarsen(_) => format!("coarsen({})", args[0]),
                    ExprKind::ValidateToken(_) => format!("validate_token({})", args[0]),
                    ExprKind::ToDecimal(_) => format!("to_decimal({})", args[0]),
                    ExprKind::Method(_, m) => match m {
                        MethodKind::Trim => format!("{}.trim", args[0]),
                        MethodKind::Lower => format!("{}.lower", args[0]),
                        MethodKind::Empty => format!("{}.empty", args[0]),
                        MethodKind::Contains(_) => format!("{}.contains({})", args[0], args[1]),
                        MethodKind::RoundTo(s) => format!("{}.round_to({})", args[0], s.raw),
                    },
                    ExprKind::Un(UnOp::Neg, x) => {
                        if matches!(x.kind, ExprKind::Paren(_))
                            && matches!(
                                strip_parens(x).kind,
                                ExprKind::Lit(Lit::Int(_) | Lit::Decimal(_) | Lit::Float(_))
                            )
                        {
                            format!("-({})", args[0])
                        } else {
                            format!("-{}", args[0])
                        }
                    }
                    ExprKind::Un(UnOp::Not, _) => format!("not {}", args[0]),
                    ExprKind::Bin(op, ..) => {
                        let sym = match op {
                            BinOp::Coalesce => "??",
                            BinOp::Or => "or",
                            BinOp::And => "and",
                            BinOp::Eq => "==",
                            BinOp::Ne => "!=",
                            BinOp::Lt => "<",
                            BinOp::Le => "<=",
                            BinOp::Gt => ">",
                            BinOp::Ge => ">=",
                            BinOp::Add => "+",
                            BinOp::Sub => "-",
                            BinOp::Mul => "*",
                            BinOp::Div => "/",
                        };
                        format!("{} {sym} {}", args[0], args[1])
                    }
                    _ => String::new(),
                };
                vals.push(if p < min_prec {
                    format!("({rendered})")
                } else {
                    rendered
                });
            }
        }
    }
    vals.pop().unwrap_or_default()
}
