#![forbid(unsafe_code)]
use super::ResolveCtx;
use crate::{
    frontend::{Diagnostic, ast::*},
    host::{has_no_controls, is_forbidden_scalar},
};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) enum FieldScope<'a> {
    None,
    Exact(&'a BTreeSet<String>),
    Row,
}

pub(crate) fn check_test(ctx: &ResolveCtx<'_>, t: &TestDecl) -> Result<(), Diagnostic> {
    let mut seen_sources = BTreeSet::new();
    let mut seen_secrets = BTreeSet::new();
    for fake in &t.fakes {
        match fake {
            FakeSpec::Db(src, tbl, sp) => {
                let Some(s) = ctx.get_source(&src.name) else {
                    return Err(Diagnostic::new(
                        "E0101",
                        Some(src.span),
                        format!("unknown source '{}'", src.name),
                    ));
                };
                if !matches!(s.input, InputSpec::Db { .. }) {
                    return Err(Diagnostic::new(
                        "E0101",
                        Some(*sp),
                        format!("fake_db requires db source, got '{}'", src.name),
                    ));
                }
                if !seen_sources.insert(src.name.clone()) {
                    return Err(Diagnostic::new(
                        "E0101",
                        Some(*sp),
                        format!("duplicate fake binding for source '{}'", src.name),
                    ));
                }
                check_table_lit(ctx, tbl)?;
            }
            FakeSpec::File(src, tbl, sp) => {
                let Some(s) = ctx.get_source(&src.name) else {
                    return Err(Diagnostic::new(
                        "E0101",
                        Some(src.span),
                        format!("unknown source '{}'", src.name),
                    ));
                };
                if !matches!(s.input, InputSpec::File { .. }) {
                    return Err(Diagnostic::new(
                        "E0101",
                        Some(*sp),
                        format!("fake_file requires file source, got '{}'", src.name),
                    ));
                }
                if !seen_sources.insert(src.name.clone()) {
                    return Err(Diagnostic::new(
                        "E0101",
                        Some(*sp),
                        format!("duplicate fake binding for source '{}'", src.name),
                    ));
                }
                check_table_lit(ctx, tbl)?;
            }
            FakeSpec::Secret(key, _, sp) => {
                if !has_no_controls(key) {
                    return Err(Diagnostic::new(
                        "E0101",
                        Some(*sp),
                        "fake_secret key name cannot be empty or contain control characters",
                    ));
                }
                if !seen_secrets.insert(key.clone()) {
                    return Err(Diagnostic::new(
                        "E0101",
                        Some(*sp),
                        format!("duplicate fake_secret for '{key}'"),
                    ));
                }
            }
        }
    }
    let empty = BTreeSet::new();
    for a in &t.assertions {
        match a {
            AssertionSpec::Bool(e, _) => {
                check_expr_scope(ctx, e, &empty, FieldScope::Exact(&empty))?;
            }
            AssertionSpec::TableEq(r, tbl, _) => {
                check_ref_scope(ctx, r, &empty)?;
                check_table_lit(ctx, tbl)?;
            }
        }
    }
    Ok(())
}

fn check_table_lit(ctx: &ResolveCtx<'_>, tbl: &TableLit) -> Result<(), Diagnostic> {
    let mut headers = BTreeSet::new();
    for h in &tbl.headers {
        if !headers.insert(h.name.clone()) {
            return Err(Diagnostic::new(
                "E0101",
                Some(h.span),
                format!("duplicate column '{}' in table literal", h.name),
            ));
        }
    }
    let empty = BTreeSet::new();
    for row in &tbl.rows {
        for cell in row {
            check_expr_scope(ctx, cell, &empty, FieldScope::Exact(&empty))?;
        }
    }
    Ok(())
}

pub(crate) fn check_flow_scope(
    ctx: &ResolveCtx<'_>,
    flow: &Flow,
    params: &BTreeSet<String>,
) -> Result<(), Diagnostic> {
    let empty = BTreeSet::new();
    check_ref_scope(ctx, &flow.head, params)?;
    for verb in &flow.verbs {
        match &verb.kind {
            VerbKind::Where(e) => check_expr_scope(ctx, e, &empty, FieldScope::Row)?,
            VerbKind::Derive(binds) => {
                for (_, e) in binds {
                    check_expr_scope(ctx, e, &empty, FieldScope::Row)?;
                }
            }
            VerbKind::Join(_, r, _) | VerbKind::Union(r) => check_ref_scope(ctx, r, params)?,
            VerbKind::Summarize(_, aggs) => {
                for (_, a) in aggs {
                    match a {
                        AggSpec::Count => (),
                        AggSpec::CountDistinct(e)
                        | AggSpec::CountIf(e)
                        | AggSpec::Sum(e)
                        | AggSpec::Mean(e)
                        | AggSpec::Stddev(e)
                        | AggSpec::Variance(e)
                        | AggSpec::Min(e)
                        | AggSpec::Max(e)
                        | AggSpec::Median(e)
                        | AggSpec::Percentile(e, _) => {
                            check_expr_scope(ctx, e, &empty, FieldScope::Row)?
                        }
                    }
                }
            }
            VerbKind::Window(_, _, wins) => {
                for (_, w) in wins {
                    match w {
                        WinSpec::RowNumber | WinSpec::Rank => (),
                        WinSpec::Lag(e)
                        | WinSpec::Lead(e)
                        | WinSpec::RunningSum(e)
                        | WinSpec::RollingMean(e, _) => {
                            check_expr_scope(ctx, e, &empty, FieldScope::Row)?
                        }
                    }
                }
            }
            VerbKind::Pseudonymize { key, .. } if !has_no_controls(key) => {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(verb.span),
                    "pseudonymize secret key name cannot be empty or contain control characters",
                ));
            }
            VerbKind::Declassify { reason, .. }
                if reason
                    .chars()
                    .any(|c| c.is_control() || is_forbidden_scalar(c)) =>
            {
                return Err(Diagnostic::new(
                    "E0201",
                    Some(verb.span),
                    "declassify reason cannot contain control characters",
                ));
            }
            _ => (),
        }
    }
    Ok(())
}

pub(crate) fn check_ref_scope(
    ctx: &ResolveCtx<'_>,
    r: &TableRef,
    params: &BTreeSet<String>,
) -> Result<(), Diagnostic> {
    match r {
        TableRef::Name(id) => {
            if params.contains(&id.name) {
                return Ok(());
            }
            if let Some(src) = ctx.get_source(&id.name) {
                if !matches!(src.input, InputSpec::Db { .. }) {
                    return Err(Diagnostic::new(
                        "E0101",
                        Some(id.span),
                        format!("file source '{}' requires '.ok' or '.bad'", id.name),
                    ));
                }
                return Ok(());
            }
            if let Some(p) = ctx.get_pipeline(&id.name) {
                if !p.params.is_empty() {
                    return Err(Diagnostic::new(
                        "E0101",
                        Some(id.span),
                        format!("parameterized pipeline '{}' requires arguments", id.name),
                    ));
                }
                return Ok(());
            }
            Err(Diagnostic::new(
                "E0101",
                Some(id.span),
                format!("unknown table reference '{}'", id.name),
            ))
        }
        TableRef::Arm(id, _, sp) => {
            let Some(src) = ctx.get_source(&id.name) else {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(*sp),
                    format!("'.ok'/'.bad' arm requires file source, got '{}'", id.name),
                ));
            };
            if matches!(src.input, InputSpec::Db { .. }) {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(*sp),
                    format!(
                        "database source '{}' yields a table directly without '.ok'/'.bad'",
                        id.name
                    ),
                ));
            }
            Ok(())
        }
        TableRef::Call(id, args, sp) => {
            let Some(p) = ctx.get_pipeline(&id.name) else {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(id.span),
                    format!("unknown parameterized pipeline '{}'", id.name),
                ));
            };
            if p.params.is_empty() {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(*sp),
                    format!("pipeline '{}' takes no parameters", id.name),
                ));
            }
            if p.params.len() != args.len() {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(*sp),
                    format!(
                        "pipeline '{}' expects {} argument(s), got {}",
                        id.name,
                        p.params.len(),
                        args.len()
                    ),
                ));
            }
            for arg in args {
                check_ref_scope(ctx, arg, params)?;
            }
            Ok(())
        }
    }
}

pub(crate) fn check_expr_scope(
    ctx: &ResolveCtx<'_>,
    expr: &Expr,
    vars: &BTreeSet<String>,
    fields: FieldScope<'_>,
) -> Result<(), Diagnostic> {
    enum ScopeStep<'a> {
        Expr(&'a Expr),
        Bind(&'a str),
        Unbind(&'a str),
    }
    let mut locals: BTreeMap<&str, usize> = BTreeMap::new();
    let mut stack = vec![ScopeStep::Expr(expr)];
    while let Some(step) = stack.pop() {
        match step {
            ScopeStep::Bind(name) => *locals.entry(name).or_insert(0) += 1,
            ScopeStep::Unbind(name) => {
                if let Some(cnt) = locals.get_mut(name) {
                    if *cnt <= 1 {
                        locals.remove(name);
                    } else {
                        *cnt -= 1;
                    }
                }
            }
            ScopeStep::Expr(e) => match &e.kind {
                ExprKind::Lit(_) | ExprKind::Const(_) => (),
                ExprKind::Var(n) => {
                    if !vars.contains(n)
                        && !locals.contains_key(n.as_str())
                        && !ctx.param_map.contains_key(n)
                    {
                        return Err(Diagnostic::new(
                            "E0101",
                            Some(e.span),
                            format!("unknown variable '{n}'"),
                        ));
                    }
                }
                ExprKind::Let(ident, val, body) => {
                    stack.push(ScopeStep::Unbind(ident.name.as_str()));
                    stack.push(ScopeStep::Expr(body));
                    stack.push(ScopeStep::Bind(ident.name.as_str()));
                    stack.push(ScopeStep::Expr(val));
                }
                ExprKind::Field(n) => match fields {
                    FieldScope::None => {
                        return Err(Diagnostic::new(
                            "E0101",
                            Some(e.span),
                            format!("column selector '.{n}' is not allowed in scalar helper"),
                        ));
                    }
                    FieldScope::Exact(allowed) if !allowed.contains(n) => {
                        return Err(Diagnostic::new(
                            "E0101",
                            Some(e.span),
                            format!("unknown column '.{n}' in scope"),
                        ));
                    }
                    FieldScope::Exact(_) | FieldScope::Row => (),
                },
                ExprKind::Call(n, args) => {
                    let Some(f) = ctx.get_fn(n) else {
                        return Err(Diagnostic::new(
                            "E0101",
                            Some(e.span),
                            format!("unknown helper function '{n}'"),
                        ));
                    };
                    if f.params.len() != args.len() {
                        return Err(Diagnostic::new(
                            "E0101",
                            Some(e.span),
                            format!(
                                "helper '{n}' expects {} argument(s), got {}",
                                f.params.len(),
                                args.len()
                            ),
                        ));
                    }
                    stack.extend(args.iter().rev().map(ScopeStep::Expr));
                }
                ExprKind::Paren(x)
                | ExprKind::Bucket(x, _)
                | ExprKind::Coarsen(x)
                | ExprKind::ValidateToken(x)
                | ExprKind::ValidatePattern(x, _)
                | ExprKind::ToDecimal(x)
                | ExprKind::ToInt(x)
                | ExprKind::ToFloat(x)
                | ExprKind::TryParse(_, x)
                | ExprKind::Un(_, x) => stack.push(ScopeStep::Expr(x)),
                ExprKind::Method(x, m) => {
                    match m {
                        MethodKind::Contains(arg)
                        | MethodKind::StartsWith(arg)
                        | MethodKind::EndsWith(arg) => stack.push(ScopeStep::Expr(arg)),
                        MethodKind::Replace(a, b)
                        | MethodKind::Slice(a, b)
                        | MethodKind::Split(a, b) => {
                            stack.extend([ScopeStep::Expr(b), ScopeStep::Expr(a)])
                        }
                        _ => (),
                    }
                    stack.push(ScopeStep::Expr(x));
                }
                ExprKind::If(c, a, b) => {
                    stack.extend([ScopeStep::Expr(b), ScopeStep::Expr(a), ScopeStep::Expr(c)])
                }
                ExprKind::Interpolate(_, parts) => {
                    for (x, _) in parts.iter().rev() {
                        stack.push(ScopeStep::Expr(x));
                    }
                }
                ExprKind::Bin(_, a, b) => stack.extend([ScopeStep::Expr(b), ScopeStep::Expr(a)]),
            },
        }
    }
    Ok(())
}

pub(crate) fn check_fn_cycles(ctx: &ResolveCtx<'_>) -> Result<(), Diagnostic> {
    check_cycles(
        ctx.fn_map.keys().map(String::as_str),
        |name| {
            ctx.get_fn(name)
                .map_or_else(Vec::new, |f| helper_dependencies(&f.body))
        },
        |name| {
            Diagnostic::new(
                "E0101",
                ctx.get_fn(name).map(|f| f.name.span),
                format!("cyclic call involving helper function '{name}'"),
            )
        },
    )
}

fn helper_dependencies(body: &Expr) -> Vec<&str> {
    let mut calls = Vec::new();
    let mut stack = vec![body];
    while let Some(e) = stack.pop() {
        match &e.kind {
            ExprKind::Call(callee, args) => {
                calls.push(callee.as_str());
                stack.extend(args);
            }
            ExprKind::Paren(x)
            | ExprKind::Bucket(x, _)
            | ExprKind::Coarsen(x)
            | ExprKind::ValidateToken(x)
            | ExprKind::ValidatePattern(x, _)
            | ExprKind::ToDecimal(x)
            | ExprKind::ToInt(x)
            | ExprKind::ToFloat(x)
            | ExprKind::TryParse(_, x)
            | ExprKind::Un(_, x) => stack.push(x),
            ExprKind::Method(x, m) => {
                stack.push(x);
                match m {
                    MethodKind::Contains(arg)
                    | MethodKind::StartsWith(arg)
                    | MethodKind::EndsWith(arg) => stack.push(arg),
                    MethodKind::Replace(a, b)
                    | MethodKind::Slice(a, b)
                    | MethodKind::Split(a, b) => stack.extend([a.as_ref(), b.as_ref()]),
                    _ => (),
                }
            }
            ExprKind::If(c, a, b) => stack.extend([c.as_ref(), a.as_ref(), b.as_ref()]),
            ExprKind::Let(_, val, body) => stack.extend([val.as_ref(), body.as_ref()]),
            ExprKind::Interpolate(_, parts) => stack.extend(parts.iter().map(|(x, _)| x)),
            ExprKind::Bin(_, a, b) => stack.extend([a.as_ref(), b.as_ref()]),
            ExprKind::Lit(_) | ExprKind::Const(_) | ExprKind::Var(_) | ExprKind::Field(_) => (),
        }
    }
    calls
}

pub(crate) fn check_pipeline_cycles(ctx: &ResolveCtx<'_>) -> Result<(), Diagnostic> {
    check_cycles(
        ctx.pipeline_map.keys().map(String::as_str),
        |name| pipeline_dependencies(ctx, name),
        |name| {
            Diagnostic::new(
                "E0101",
                ctx.get_pipeline(name).map(|p| p.name.span),
                format!("cyclic dependency involving pipeline '{name}'"),
            )
        },
    )
}

fn pipeline_dependencies<'a>(ctx: &ResolveCtx<'a>, name: &str) -> Vec<&'a str> {
    let Some(p) = ctx.get_pipeline(name) else {
        return Vec::new();
    };
    let params: BTreeSet<&str> = p.params.iter().map(|x| x.name.name.as_str()).collect();
    let mut dependencies = Vec::new();
    let mut refs = vec![&p.flow.head];
    for v in &p.flow.verbs {
        match &v.kind {
            VerbKind::Join(_, r, _) | VerbKind::Union(r) => refs.push(r),
            _ => (),
        }
    }
    while let Some(r) = refs.pop() {
        match r {
            TableRef::Name(id) => {
                if !params.contains(id.name.as_str()) && ctx.pipeline_map.contains_key(&id.name) {
                    dependencies.push(id.name.as_str());
                }
            }
            TableRef::Call(id, args, _) => {
                if ctx.pipeline_map.contains_key(&id.name) {
                    dependencies.push(id.name.as_str());
                }
                refs.extend(args);
            }
            TableRef::Arm(..) => (),
        }
    }
    dependencies
}

fn check_cycles<'a>(
    names: impl IntoIterator<Item = &'a str>,
    dependencies: impl Fn(&str) -> Vec<&'a str>,
    cycle: impl Fn(&str) -> Diagnostic,
) -> Result<(), Diagnostic> {
    enum Visit<'a> {
        Enter(&'a str),
        Exit(&'a str),
    }
    enum State {
        Visiting,
        Complete,
    }

    let mut states = BTreeMap::new();
    let mut stack = Vec::new();
    for name in names {
        stack.push(Visit::Enter(name));
        while let Some(visit) = stack.pop() {
            match visit {
                Visit::Exit(name) => {
                    states.insert(name, State::Complete);
                }
                Visit::Enter(name) => match states.get(name) {
                    Some(State::Complete) => (),
                    Some(State::Visiting) => return Err(cycle(name)),
                    None => {
                        states.insert(name, State::Visiting);
                        stack.push(Visit::Exit(name));
                        stack.extend(dependencies(name).into_iter().rev().map(Visit::Enter));
                    }
                },
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn long_dependency_graph_uses_an_iterative_walk() -> Result<(), Diagnostic> {
        let nodes: Vec<String> = (0..10_000).map(|i| i.to_string()).collect();
        let links: BTreeMap<&str, &str> = nodes
            .windows(2)
            .map(|pair| (pair[0].as_str(), pair[1].as_str()))
            .collect();
        let entry = nodes[0].as_str();
        let leaf = nodes[nodes.len() - 1].as_str();
        let edges = |name: &str| links.get(name).copied().into_iter().collect();
        let error = |name: &str| Diagnostic::new("E0101", None, name);

        check_cycles([entry], edges, error)?;
        let cycle = check_cycles(
            [entry],
            |name| {
                if name == leaf {
                    vec![entry]
                } else {
                    edges(name)
                }
            },
            error,
        );
        assert!(matches!(cycle, Err(d) if d.message == entry));
        Ok(())
    }
}
