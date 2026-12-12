#![forbid(unsafe_code)]
use super::{
    Diagnostic,
    ast::*,
    literal::{
        parse_date, parse_decimal_lit, parse_duration, parse_float_lit, parse_int_lit,
        parse_timestamp, parse_typed_lit,
    },
};
use crate::{
    host::is_forbidden_scalar,
    ir::{Base, Payload, Value, unhex},
    oracle::parse::{try_parse_bool, try_parse_decimal, try_parse_float, try_parse_int},
};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_PARAM_VALUE_BYTES: usize = 1024 * 1024;
pub const MAX_PROGRAM_IR_BYTES: usize = 8 * 1024 * 1024;

fn value_byte_cost(val: &Value) -> usize {
    let heap = match &val.1 {
        Payload::Text(s) => s.len(),
        Payload::Bytes(b) => b.len(),
        _ => 0,
    };
    std::mem::size_of::<Value>().saturating_add(heap)
}

pub fn resolve_params(
    program: &Program,
    supplied: &BTreeMap<String, String>,
) -> Result<BTreeMap<String, Value>, Diagnostic> {
    let mut declared: BTreeMap<&str, &ParamDecl> = BTreeMap::new();
    for decl in &program.decls {
        if let Decl::Param(p) = decl {
            declared.insert(p.name.name.as_str(), p);
        }
    }
    for name in supplied.keys() {
        if !declared.contains_key(name.as_str()) {
            return Err(Diagnostic::new(
                "E0101",
                None,
                format!("unknown parameter '{name}' (not declared with 'param')"),
            ));
        }
    }
    let mut bound = BTreeMap::new();
    for decl in &program.decls {
        let Decl::Param(p) = decl else {
            continue;
        };
        let default_val = match &p.default {
            Some(def) => Some(parse_param_default(p, def)?),
            None => None,
        };
        let val = if let Some(raw) = supplied.get(&p.name.name) {
            parse_param_cli_value(p, raw)?
        } else if let Some(val) = default_val {
            val
        } else {
            return Err(Diagnostic::new(
                "E0101",
                Some(p.span),
                format!("missing required value for param '{}'", p.name.name),
            )
            .with_hint(format!("pass --param {}=<value>", p.name.name)));
        };
        bound.insert(p.name.name.clone(), val);
    }
    check_param_substitution_budget(program, &bound)?;
    Ok(bound)
}

fn parse_param_default(p: &ParamDecl, def: &ParamLit) -> Result<Value, Diagnostic> {
    let sp = Some(def.span);
    let payload = match &def.lit {
        Lit::None => {
            if !p.ty.nullable {
                return Err(Diagnostic::new(
                    "E0102",
                    sp,
                    format!(
                        "default 'none' for param '{}' requires optional {:?}?",
                        p.name.name, p.ty.base
                    ),
                ));
            }
            Payload::None
        }
        Lit::Int(raw) => {
            if p.ty.base != Base::Int {
                return Err(type_mismatch(p, "Int", sp));
            }
            Payload::Int(parse_int_lit(raw, def.neg, sp)?)
        }
        Lit::Decimal(raw) => {
            if p.ty.base != Base::Decimal {
                return Err(type_mismatch(p, "Decimal", sp));
            }
            Payload::Decimal(parse_decimal_lit(raw, def.neg, sp)?)
        }
        Lit::Float(raw) => {
            if p.ty.base != Base::Float {
                return Err(type_mismatch(p, "Float", sp));
            }
            Payload::Float(parse_float_lit(raw, def.neg, sp)?)
        }
        Lit::Bool(b) => {
            if p.ty.base != Base::Bool {
                return Err(type_mismatch(p, "Bool", sp));
            }
            Payload::Bool(*b)
        }
        Lit::Str(s) => {
            if p.ty.base != Base::Text {
                return Err(type_mismatch(p, "Text", sp));
            }
            if s.len() > MAX_PARAM_VALUE_BYTES {
                return Err(param_size_err(p, sp));
            }
            Payload::Text(s.clone())
        }
        Lit::Typed(base, payload) => {
            if p.ty.base != *base {
                return Err(type_mismatch(p, base_name(*base), sp));
            }
            let val = parse_typed_lit(*base, payload, sp)?.1;
            if let Payload::Bytes(ref b) = val
                && b.len() > MAX_PARAM_VALUE_BYTES
            {
                return Err(param_size_err(p, sp));
            }
            val
        }
    };
    Ok(Value(p.ty, payload))
}

fn parse_param_cli_value(p: &ParamDecl, raw: &str) -> Result<Value, Diagnostic> {
    let sp = Some(p.span);
    if p.ty.nullable && raw == "none" {
        return Ok(Value(p.ty, Payload::None));
    }
    if raw.len() > MAX_PARAM_VALUE_BYTES.saturating_mul(2) {
        return Err(param_size_err(p, sp));
    }
    let payload = match p.ty.base {
        Base::Int => match try_parse_int(raw) {
            Payload::Int(v) => Payload::Int(v),
            _ => return Err(cli_parse_err(p, sp)),
        },
        Base::Decimal => match try_parse_decimal(raw) {
            Payload::Decimal(v) => Payload::Decimal(v),
            _ => return Err(cli_parse_err(p, sp)),
        },
        Base::Float => match try_parse_float(raw) {
            Payload::Float(bits) => Payload::Float(bits),
            _ => return Err(cli_parse_err(p, sp)),
        },
        Base::Bool => match try_parse_bool(raw) {
            Payload::Bool(b) => Payload::Bool(b),
            _ => return Err(cli_parse_err(p, sp)),
        },
        Base::Text => {
            if raw.len() > MAX_PARAM_VALUE_BYTES {
                return Err(param_size_err(p, sp));
            }
            if raw.chars().any(is_forbidden_scalar) {
                return Err(Diagnostic::new(
                    "E0102",
                    sp,
                    format!("param '{}' contains forbidden Unicode scalar", p.name.name),
                ));
            }
            Payload::Text(raw.to_owned())
        }
        Base::Bytes => {
            let bytes = unhex(raw).map_err(|_| cli_parse_err(p, sp))?;
            if bytes.len() > MAX_PARAM_VALUE_BYTES {
                return Err(param_size_err(p, sp));
            }
            Payload::Bytes(bytes)
        }
        Base::Date => Payload::Date(parse_date(raw, sp).map_err(|_| cli_parse_err(p, sp))?),
        Base::Timestamp => {
            Payload::Timestamp(parse_timestamp(raw, sp).map_err(|_| cli_parse_err(p, sp))?)
        }
        Base::Duration => {
            Payload::Duration(parse_duration(raw, sp).map_err(|_| cli_parse_err(p, sp))?)
        }
    };
    Ok(Value(p.ty, payload))
}

fn type_mismatch(p: &ParamDecl, found: &str, span: Option<super::Span>) -> Diagnostic {
    Diagnostic::new(
        "E0102",
        span,
        format!(
            "param '{}' declared as {:?}, found {found} default",
            p.name.name, p.ty.base
        ),
    )
}

fn cli_parse_err(p: &ParamDecl, span: Option<super::Span>) -> Diagnostic {
    let ty_str = format!(
        "{}{}",
        base_name(p.ty.base),
        if p.ty.nullable { "?" } else { "" }
    );
    Diagnostic::new(
        "E0102",
        span,
        format!(
            "invalid {ty_str} value supplied for param '{}'",
            p.name.name
        ),
    )
}

fn param_size_err(p: &ParamDecl, span: Option<super::Span>) -> Diagnostic {
    Diagnostic::new(
        "E0102",
        span,
        format!(
            "value for param '{}' exceeds maximum allowed size ({MAX_PARAM_VALUE_BYTES} bytes)",
            p.name.name
        ),
    )
}

fn param_budget_err(span: super::Span) -> Diagnostic {
    Diagnostic::new(
        "E0102",
        Some(span),
        format!(
            "parameter substitution exceeds maximum program IR literal budget ({MAX_PROGRAM_IR_BYTES} bytes)"
        ),
    )
}

fn base_name(b: Base) -> &'static str {
    match b {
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

pub fn check_param_substitution_budget(
    program: &Program,
    bound: &BTreeMap<String, Value>,
) -> Result<(), Diagnostic> {
    if bound.is_empty() {
        return Ok(());
    }
    let empty: BTreeSet<&str> = BTreeSet::new();
    let mut used = 0usize;
    for decl in &program.decls {
        match decl {
            Decl::Schema(s) => {
                for f in &s.fields {
                    if let Some(cond) = &f.constraint {
                        check_expr_budget(cond, &empty, bound, &mut used)?;
                    }
                }
            }
            Decl::Fn(f) => {
                let shadowed: BTreeSet<&str> =
                    f.params.iter().map(|p| p.name.name.as_str()).collect();
                check_expr_budget(&f.body, &shadowed, bound, &mut used)?;
            }
            Decl::Pipeline(p) => check_flow_budget(&p.flow, bound, &mut used)?,
            Decl::Sink(s) => check_flow_budget(&s.flow, bound, &mut used)?,
            Decl::Test(t) => {
                for fake in &t.fakes {
                    match fake {
                        FakeSpec::Db(_, tbl, _) | FakeSpec::File(_, tbl, _) => {
                            check_table_budget(tbl, bound, &mut used)?;
                        }
                        FakeSpec::Secret(..) => {}
                    }
                }
                for a in &t.assertions {
                    match a {
                        AssertionSpec::Bool(e, _) => {
                            check_expr_budget(e, &empty, bound, &mut used)?;
                        }
                        AssertionSpec::TableEq(_, tbl, _) => {
                            check_table_budget(tbl, bound, &mut used)?;
                        }
                    }
                }
            }
            Decl::Tag(..) | Decl::Source(..) | Decl::Param(..) | Decl::Import(..) => {}
        }
    }
    Ok(())
}

pub fn substitute_params(program: &mut Program, bound: &BTreeMap<String, Value>) {
    let _ = try_substitute_params(program, bound);
}

pub fn try_substitute_params(
    program: &mut Program,
    bound: &BTreeMap<String, Value>,
) -> Result<(), Diagnostic> {
    if bound.is_empty() {
        return Ok(());
    }
    let empty: BTreeSet<&str> = BTreeSet::new();
    let mut used = 0usize;
    for decl in &mut program.decls {
        match decl {
            Decl::Schema(s) => {
                for f in &mut s.fields {
                    if let Some(cond) = &mut f.constraint {
                        subst_expr(cond, &empty, bound, &mut used)?;
                    }
                }
            }
            Decl::Fn(f) => {
                let shadowed: BTreeSet<&str> =
                    f.params.iter().map(|p| p.name.name.as_str()).collect();
                subst_expr(&mut f.body, &shadowed, bound, &mut used)?;
            }
            Decl::Pipeline(p) => subst_flow(&mut p.flow, bound, &mut used)?,
            Decl::Sink(s) => subst_flow(&mut s.flow, bound, &mut used)?,
            Decl::Test(t) => {
                for fake in &mut t.fakes {
                    match fake {
                        FakeSpec::Db(_, tbl, _) | FakeSpec::File(_, tbl, _) => {
                            subst_table(tbl, bound, &mut used)?;
                        }
                        FakeSpec::Secret(..) => {}
                    }
                }
                for a in &mut t.assertions {
                    match a {
                        AssertionSpec::Bool(e, _) => {
                            subst_expr(e, &empty, bound, &mut used)?;
                        }
                        AssertionSpec::TableEq(_, tbl, _) => {
                            subst_table(tbl, bound, &mut used)?;
                        }
                    }
                }
            }
            Decl::Tag(..) | Decl::Source(..) | Decl::Param(..) | Decl::Import(..) => {}
        }
    }
    Ok(())
}

fn check_table_budget(
    tbl: &TableLit,
    bound: &BTreeMap<String, Value>,
    used: &mut usize,
) -> Result<(), Diagnostic> {
    let empty: BTreeSet<&str> = BTreeSet::new();
    for row in &tbl.rows {
        for cell in row {
            check_expr_budget(cell, &empty, bound, used)?;
        }
    }
    Ok(())
}

fn check_flow_budget(
    flow: &Flow,
    bound: &BTreeMap<String, Value>,
    used: &mut usize,
) -> Result<(), Diagnostic> {
    let empty: BTreeSet<&str> = BTreeSet::new();
    for verb in &flow.verbs {
        match &verb.kind {
            VerbKind::Where(e) => check_expr_budget(e, &empty, bound, used)?,
            VerbKind::Derive(binds) => {
                for (_, e) in binds {
                    check_expr_budget(e, &empty, bound, used)?;
                }
            }
            VerbKind::Summarize(_, aggs) => {
                for (_, a) in aggs {
                    match a {
                        AggSpec::Count => {}
                        AggSpec::CountDistinct(e)
                        | AggSpec::CountIf(e)
                        | AggSpec::Sum(e)
                        | AggSpec::Mean(e)
                        | AggSpec::Stddev(e)
                        | AggSpec::Variance(e)
                        | AggSpec::Min(e)
                        | AggSpec::Max(e)
                        | AggSpec::Median(e)
                        | AggSpec::Percentile(e, _) => check_expr_budget(e, &empty, bound, used)?,
                    }
                }
            }
            VerbKind::Window(_, _, wins) => {
                for (_, w) in wins {
                    match w {
                        WinSpec::RowNumber | WinSpec::Rank => {}
                        WinSpec::Lag(e)
                        | WinSpec::Lead(e)
                        | WinSpec::RunningSum(e)
                        | WinSpec::RollingMean(e, _) => check_expr_budget(e, &empty, bound, used)?,
                    }
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn check_expr_budget(
    root: &Expr,
    shadowed: &BTreeSet<&str>,
    bound: &BTreeMap<String, Value>,
    used: &mut usize,
) -> Result<(), Diagnostic> {
    enum Step<'a> {
        Visit(&'a Expr),
        Bind(String),
        Unbind(String),
    }
    let mut locals: BTreeMap<String, usize> = BTreeMap::new();
    let mut stack = vec![Step::Visit(root)];
    while let Some(step) = stack.pop() {
        match step {
            Step::Bind(name) => *locals.entry(name).or_insert(0) += 1,
            Step::Unbind(name) => {
                if let Some(cnt) = locals.get_mut(&name) {
                    if *cnt <= 1 {
                        locals.remove(&name);
                    } else {
                        *cnt -= 1;
                    }
                }
            }
            Step::Visit(expr) => {
                if let ExprKind::Var(name) = &expr.kind {
                    if !shadowed.contains(name.as_str())
                        && !locals.contains_key(name.as_str())
                        && let Some(val) = bound.get(name.as_str())
                    {
                        let cost = value_byte_cost(val);
                        let next = used.checked_add(cost).unwrap_or(usize::MAX);
                        if next > MAX_PROGRAM_IR_BYTES {
                            return Err(param_budget_err(expr.span));
                        }
                        *used = next;
                    }
                    continue;
                }
                match &expr.kind {
                    ExprKind::Lit(_)
                    | ExprKind::Const(_)
                    | ExprKind::Field(_)
                    | ExprKind::Var(_) => {}
                    ExprKind::Let(ident, val, body) => {
                        let name = ident.name.clone();
                        stack.push(Step::Unbind(name.clone()));
                        stack.push(Step::Visit(body.as_ref()));
                        stack.push(Step::Bind(name));
                        stack.push(Step::Visit(val.as_ref()));
                    }
                    ExprKind::Call(_, args) => {
                        for arg in args.iter().rev() {
                            stack.push(Step::Visit(arg));
                        }
                    }
                    ExprKind::Paren(x)
                    | ExprKind::Bucket(x, _)
                    | ExprKind::Coarsen(x)
                    | ExprKind::ValidateToken(x)
                    | ExprKind::ToDecimal(x)
                    | ExprKind::TryParse(_, x)
                    | ExprKind::Un(_, x) => stack.push(Step::Visit(x.as_ref())),
                    ExprKind::If(c, a, b) => {
                        stack.push(Step::Visit(b.as_ref()));
                        stack.push(Step::Visit(a.as_ref()));
                        stack.push(Step::Visit(c.as_ref()));
                    }
                    ExprKind::Interpolate(_, parts) => {
                        for (x, _) in parts.iter().rev() {
                            stack.push(Step::Visit(x));
                        }
                    }
                    ExprKind::Method(x, m) => {
                        match m {
                            MethodKind::Contains(arg)
                            | MethodKind::StartsWith(arg)
                            | MethodKind::EndsWith(arg) => stack.push(Step::Visit(arg.as_ref())),
                            MethodKind::Replace(a, b)
                            | MethodKind::Slice(a, b)
                            | MethodKind::Split(a, b) => {
                                stack.push(Step::Visit(b.as_ref()));
                                stack.push(Step::Visit(a.as_ref()));
                            }
                            _ => {}
                        }
                        stack.push(Step::Visit(x.as_ref()));
                    }
                    ExprKind::Bin(_, a, b) => {
                        stack.push(Step::Visit(b.as_ref()));
                        stack.push(Step::Visit(a.as_ref()));
                    }
                }
            }
        }
    }
    Ok(())
}

fn subst_table(
    tbl: &mut TableLit,
    bound: &BTreeMap<String, Value>,
    used: &mut usize,
) -> Result<(), Diagnostic> {
    let empty: BTreeSet<&str> = BTreeSet::new();
    for row in &mut tbl.rows {
        for cell in row {
            subst_expr(cell, &empty, bound, used)?;
        }
    }
    Ok(())
}

fn subst_flow(
    flow: &mut Flow,
    bound: &BTreeMap<String, Value>,
    used: &mut usize,
) -> Result<(), Diagnostic> {
    let empty: BTreeSet<&str> = BTreeSet::new();
    for verb in &mut flow.verbs {
        match &mut verb.kind {
            VerbKind::Where(e) => subst_expr(e, &empty, bound, used)?,
            VerbKind::Derive(binds) => {
                for (_, e) in binds {
                    subst_expr(e, &empty, bound, used)?;
                }
            }
            VerbKind::Summarize(_, aggs) => {
                for (_, a) in aggs {
                    match a {
                        AggSpec::Count => {}
                        AggSpec::CountDistinct(e)
                        | AggSpec::CountIf(e)
                        | AggSpec::Sum(e)
                        | AggSpec::Mean(e)
                        | AggSpec::Stddev(e)
                        | AggSpec::Variance(e)
                        | AggSpec::Min(e)
                        | AggSpec::Max(e)
                        | AggSpec::Median(e)
                        | AggSpec::Percentile(e, _) => subst_expr(e, &empty, bound, used)?,
                    }
                }
            }
            VerbKind::Window(_, _, wins) => {
                for (_, w) in wins {
                    match w {
                        WinSpec::RowNumber | WinSpec::Rank => {}
                        WinSpec::Lag(e)
                        | WinSpec::Lead(e)
                        | WinSpec::RunningSum(e)
                        | WinSpec::RollingMean(e, _) => subst_expr(e, &empty, bound, used)?,
                    }
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn subst_expr(
    root: &mut Expr,
    shadowed: &BTreeSet<&str>,
    bound: &BTreeMap<String, Value>,
    used: &mut usize,
) -> Result<(), Diagnostic> {
    enum Step<'a> {
        Visit(&'a mut Expr),
        Bind(String),
        Unbind(String),
    }
    let mut locals: BTreeMap<String, usize> = BTreeMap::new();
    let mut stack = vec![Step::Visit(root)];
    while let Some(step) = stack.pop() {
        match step {
            Step::Bind(name) => *locals.entry(name).or_insert(0) += 1,
            Step::Unbind(name) => {
                if let Some(cnt) = locals.get_mut(&name) {
                    if *cnt <= 1 {
                        locals.remove(&name);
                    } else {
                        *cnt -= 1;
                    }
                }
            }
            Step::Visit(expr) => {
                if let ExprKind::Var(name) = &expr.kind {
                    if !shadowed.contains(name.as_str())
                        && !locals.contains_key(name.as_str())
                        && let Some(val) = bound.get(name.as_str())
                    {
                        let cost = value_byte_cost(val);
                        let next = used.checked_add(cost).unwrap_or(usize::MAX);
                        if next > MAX_PROGRAM_IR_BYTES {
                            return Err(param_budget_err(expr.span));
                        }
                        *used = next;
                        expr.kind = ExprKind::Const(val.clone());
                    }
                    continue;
                }
                match &mut expr.kind {
                    ExprKind::Lit(_)
                    | ExprKind::Const(_)
                    | ExprKind::Field(_)
                    | ExprKind::Var(_) => {}
                    ExprKind::Let(ident, val, body) => {
                        let name = ident.name.clone();
                        stack.push(Step::Unbind(name.clone()));
                        stack.push(Step::Visit(body.as_mut()));
                        stack.push(Step::Bind(name));
                        stack.push(Step::Visit(val.as_mut()));
                    }
                    ExprKind::Call(_, args) => {
                        for arg in args.iter_mut().rev() {
                            stack.push(Step::Visit(arg));
                        }
                    }
                    ExprKind::Paren(x)
                    | ExprKind::Bucket(x, _)
                    | ExprKind::Coarsen(x)
                    | ExprKind::ValidateToken(x)
                    | ExprKind::ToDecimal(x)
                    | ExprKind::TryParse(_, x)
                    | ExprKind::Un(_, x) => stack.push(Step::Visit(x.as_mut())),
                    ExprKind::If(c, a, b) => {
                        stack.push(Step::Visit(b.as_mut()));
                        stack.push(Step::Visit(a.as_mut()));
                        stack.push(Step::Visit(c.as_mut()));
                    }
                    ExprKind::Interpolate(_, parts) => {
                        for (x, _) in parts.iter_mut().rev() {
                            stack.push(Step::Visit(x));
                        }
                    }
                    ExprKind::Method(x, m) => {
                        match m {
                            MethodKind::Contains(arg)
                            | MethodKind::StartsWith(arg)
                            | MethodKind::EndsWith(arg) => stack.push(Step::Visit(arg.as_mut())),
                            MethodKind::Replace(a, b)
                            | MethodKind::Slice(a, b)
                            | MethodKind::Split(a, b) => {
                                stack.push(Step::Visit(b.as_mut()));
                                stack.push(Step::Visit(a.as_mut()));
                            }
                            _ => {}
                        }
                        stack.push(Step::Visit(x.as_mut()));
                    }
                    ExprKind::Bin(_, a, b) => {
                        stack.push(Step::Visit(b.as_mut()));
                        stack.push(Step::Visit(a.as_mut()));
                    }
                }
            }
        }
    }
    Ok(())
}
