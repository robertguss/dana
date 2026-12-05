//! Decidable static schema, type, sensitivity-taint, declassification, capability,
//! policy, and spec-code verifier for Dana Core IR v0.1.
//!
//! Mirrors `formal/DanaCore/Check.lean` 1-to-1.

use std::fmt;
use std::sync::Arc;

use crate::core::bigint::BigInt;
use crate::core::stack::with_large_stack;
use crate::core::syntax::{
    AggItem, AggKind, AggOp, BUILT_IN_TAGS, CaseArm, ColSpec, ConstDecl, DeriveItem, Expr,
    ExtHostOp, ExtPrimOp, FunDecl, HostOp, Ident, JoinKind, JoinOn, LTy, Literal, LocalHttpTarget,
    LocalSocketTarget, Plan, Policy, PrimOp, Program, RowExpr, RowLit, ScalarTy, TableTy, TagSet,
    Ty, WindowFn, WindowItem, WritePrivateTarget, cell_kept_tags, has_cap_or_fn_ty,
    strip_tags_from_ty, suppress_small_cells_cols,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckErrorKind {
    Flow,
    GrainFanout,
    GrainMean,
    Untrusted,
    Other,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckError {
    pub message: String,
    pub kind: CheckErrorKind,
    pub function: Option<Ident>,
    pub(crate) grain_site: Option<(AggOp, Option<Ident>)>,
}

impl CheckError {
    #[must_use]
    pub fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            kind: CheckErrorKind::Other,
            function: None,
            grain_site: None,
        }
    }
}

impl fmt::Display for CheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for CheckError {}

fn err<T>(msg: impl Into<String>) -> Result<T, CheckError> {
    Err(CheckError::new(msg))
}

fn flow_err<T>(msg: impl Into<String>) -> Result<T, CheckError> {
    Err(CheckError {
        kind: CheckErrorKind::Flow,
        ..CheckError::new(msg)
    })
}

fn table_sink_err<T>(
    col_tags: &TagSet,
    allows: &TagSet,
    msg: impl Into<String>,
) -> Result<T, CheckError> {
    if col_tags.is_subset(allows) {
        flow_err(msg)
    } else {
        err(msg)
    }
}

// ---------------------------------------------------------------------------
// Basic Uniqueness & Validity Helpers
// ---------------------------------------------------------------------------

#[must_use]
pub fn distinct_idents(idents: &[Ident]) -> bool {
    for (i, x) in idents.iter().enumerate() {
        if idents[i + 1..].contains(x) {
            return false;
        }
    }
    true
}

#[must_use]
pub fn valid_tag(prog: &Program, t: &str) -> bool {
    BUILT_IN_TAGS.contains(&t) || prog.tags.iter().any(|ct| ct == t)
}

#[must_use]
pub fn valid_tag_set(prog: &Program, ts: &TagSet) -> bool {
    ts.elems().iter().all(|t| valid_tag(prog, t))
}

#[must_use]
pub fn valid_scalar_ty(prog: &Program, ty: &ScalarTy) -> bool {
    let mut cur = ty;
    loop {
        match cur {
            ScalarTy::Unit
            | ScalarTy::Bool
            | ScalarTy::Int
            | ScalarTy::Decimal
            | ScalarTy::Float
            | ScalarTy::Text
            | ScalarTy::Bytes
            | ScalarTy::Date
            | ScalarTy::Timestamp
            | ScalarTy::Duration => return true,
            ScalarTy::Data(name) => return prog.find_data(name).is_some(),
            ScalarTy::Option(inner) => {
                if inner.is_option() {
                    return false;
                }
                cur = inner;
            }
        }
    }
}

#[must_use]
pub fn valid_bucketed_ty(ty: &ScalarTy) -> bool {
    matches!(ty, ScalarTy::Text | ScalarTy::Float)
        || matches!(ty, ScalarTy::Option(inner) if matches!(inner.as_ref(), ScalarTy::Float))
}

#[must_use]
pub fn valid_col_spec(prog: &Program, c: &ColSpec) -> bool {
    valid_scalar_ty(prog, &c.ty)
        && valid_tag_set(prog, &c.tags)
        && (!c.bucketed || valid_bucketed_ty(&c.ty))
}

#[must_use]
pub fn valid_table_ty(prog: &Program, tt: &TableTy) -> bool {
    let gks: &[Ident] = tt.grouped_by.as_deref().unwrap_or(&[]);
    let col_names = tt.col_names();
    distinct_idents(&col_names)
        && tt.cols.iter().all(|c| {
            valid_col_spec(prog, c) && ((c.agg_kind == AggKind::GroupKey) == gks.contains(&c.name))
        })
        && valid_tag_set(prog, &tt.row_tags)
        && valid_tag_set(prog, &tt.order_tags)
        && match &tt.grouped_by {
            None => true,
            Some(ks) => distinct_idents(ks) && ks.iter().all(|k| tt.find_col(k).is_some()),
        }
}

#[must_use]
pub fn valid_ty(prog: &Program, ty: &Ty) -> bool {
    let mut stack: Vec<&Ty> = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            Ty::Unit
            | Ty::Bool
            | Ty::Int
            | Ty::Decimal
            | Ty::Float
            | Ty::Text
            | Ty::Bytes
            | Ty::Date
            | Ty::Timestamp
            | Ty::Duration
            | Ty::LinearModel
            | Ty::StatTest
            | Ty::Args
            | Ty::Clock
            | Ty::ReadFiles
            | Ty::ReadDB(_)
            | Ty::RawReadDB(_)
            | Ty::Secret(_) => {}
            Ty::FakeSecret => return false,
            Ty::Option(inner) => {
                if inner.is_option() {
                    return false;
                }
                stack.push(inner);
            }
            Ty::Result { ok_ty, err_ty } => {
                stack.push(ok_ty);
                stack.push(err_ty);
            }
            Ty::Tuple(elems) => {
                for e in elems {
                    if !valid_tag_set(prog, &e.tags) {
                        return false;
                    }
                    stack.push(&e.ty);
                }
            }
            Ty::List(elem) => {
                if !valid_tag_set(prog, &elem.tags) {
                    return false;
                }
                stack.push(&elem.ty);
            }
            Ty::Map { key, val } => {
                if !valid_tag_set(prog, &key.tags) || !valid_tag_set(prog, &val.tags) {
                    return false;
                }
                stack.push(&key.ty);
                stack.push(&val.ty);
            }
            Ty::Data(name) => {
                if prog.find_data(name).is_none() {
                    return false;
                }
            }
            Ty::Table(tt) => {
                if !valid_table_ty(prog, tt) {
                    return false;
                }
            }
            Ty::DynamicTable(ts) | Ty::Chart(ts) | Ty::Report(ts) | Ty::Profile(ts) => {
                if !valid_tag_set(prog, ts) {
                    return false;
                }
            }
            Ty::Console(ts) | Ty::Declassify(ts) => {
                if ts.contains("untrusted") || !valid_tag_set(prog, ts) {
                    return false;
                }
            }
            Ty::WriteFiles { allows, .. }
            | Ty::HttpsAllow { allows, .. }
            | Ty::LocalHttpAllow { allows, .. }
            | Ty::LocalSocketAllow { allows, .. } => {
                if !valid_tag_set(prog, allows) {
                    return false;
                }
            }
            Ty::S3Allow { target, allows } => {
                if !valid_tag_set(prog, allows) || crate::net::s3::Scope::parse(target).is_err() {
                    return false;
                }
            }
            Ty::WriteTable {
                dest_cols,
                dest_row_tags,
                allows,
                ..
            } => {
                let names: Vec<Ident> = dest_cols.iter().map(|c| c.name.clone()).collect();
                if !distinct_idents(&names)
                    || !dest_cols.iter().all(|c| valid_col_spec(prog, c))
                    || !valid_tag_set(prog, dest_row_tags)
                    || !valid_tag_set(prog, allows)
                {
                    return false;
                }
            }
            Ty::Fn { params, pc, ret } => {
                if !valid_tag_set(prog, pc) || !valid_tag_set(prog, &ret.tags) {
                    return false;
                }
                for p in params {
                    if !valid_tag_set(prog, &p.tags) {
                        return false;
                    }
                    stack.push(&p.ty);
                }
                stack.push(&ret.ty);
            }
        }
    }
    true
}

#[must_use]
pub fn valid_lty(prog: &Program, lty: &LTy) -> bool {
    valid_ty(prog, &lty.ty) && valid_tag_set(prog, &lty.tags)
}

#[must_use]
pub fn is_equatable_ty(ty: &Ty) -> bool {
    let mut stack: Vec<&Ty> = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            Ty::Unit
            | Ty::Bool
            | Ty::Int
            | Ty::Decimal
            | Ty::Float
            | Ty::Text
            | Ty::Bytes
            | Ty::Date
            | Ty::Timestamp
            | Ty::Duration
            | Ty::Data(_)
            | Ty::LinearModel
            | Ty::StatTest
            | Ty::Table(_) => {}
            Ty::Option(inner) => stack.push(inner),
            Ty::Result { ok_ty, err_ty } => {
                stack.push(ok_ty);
                stack.push(err_ty);
            }
            Ty::Tuple(elems) => {
                for e in elems {
                    stack.push(&e.ty);
                }
            }
            Ty::List(elem) => stack.push(&elem.ty),
            Ty::Map { key, val } => {
                stack.push(&key.ty);
                stack.push(&val.ty);
            }
            Ty::DynamicTable(_)
            | Ty::Chart(_)
            | Ty::Report(_)
            | Ty::Profile(_)
            | Ty::Fn { .. }
            | Ty::Args
            | Ty::Clock
            | Ty::Console(_)
            | Ty::ReadFiles
            | Ty::WriteFiles { .. }
            | Ty::ReadDB(_)
            | Ty::WriteTable { .. }
            | Ty::RawReadDB(_)
            | Ty::HttpsAllow { .. }
            | Ty::LocalHttpAllow { .. }
            | Ty::S3Allow { .. }
            | Ty::LocalSocketAllow { .. }
            | Ty::Secret(_)
            | Ty::FakeSecret
            | Ty::Declassify(_) => return false,
        }
    }
    true
}

#[must_use]
pub fn is_ordered_scalar_ty(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::Bool
            | Ty::Int
            | Ty::Decimal
            | Ty::Float
            | Ty::Text
            | Ty::Date
            | Ty::Timestamp
            | Ty::Duration
    )
}

#[must_use]
pub fn numeric_core_of_scalar(s: &ScalarTy) -> Option<ScalarTy> {
    match s {
        ScalarTy::Int => Some(ScalarTy::Int),
        ScalarTy::Decimal => Some(ScalarTy::Decimal),
        ScalarTy::Float => Some(ScalarTy::Float),
        ScalarTy::Option(inner) => match inner.as_ref() {
            ScalarTy::Int => Some(ScalarTy::Int),
            ScalarTy::Decimal => Some(ScalarTy::Decimal),
            ScalarTy::Float => Some(ScalarTy::Float),
            _ => None,
        },
        _ => None,
    }
}

#[must_use]
pub fn base_of_scalar(s: &ScalarTy) -> &ScalarTy {
    match s {
        ScalarTy::Option(inner) => inner,
        other => other,
    }
}

#[must_use]
pub fn ensure_option_scalar(s: &ScalarTy) -> ScalarTy {
    match s {
        ScalarTy::Option(inner) => ScalarTy::Option(inner.clone()),
        other => ScalarTy::Option(Box::new(other.clone())),
    }
}

#[must_use]
pub fn can_coerce_scalar_ty(src: &ScalarTy, dst: &ScalarTy) -> bool {
    if src == dst {
        return true;
    }
    match (src, dst) {
        (ScalarTy::Option(s_in), ScalarTy::Option(d_in)) => can_coerce_scalar_ty(s_in, d_in),
        (_, ScalarTy::Option(d_in)) => can_coerce_scalar_ty(src, d_in),
        (ScalarTy::Int, ScalarTy::Decimal | ScalarTy::Float)
        | (ScalarTy::Decimal, ScalarTy::Float) => true,
        _ => false,
    }
}

#[must_use]
pub const fn is_numeric_ty(ty: &Ty) -> bool {
    matches!(ty, Ty::Int | Ty::Decimal | Ty::Float)
}

// ---------------------------------------------------------------------------
// Environments & Subtyping
// ---------------------------------------------------------------------------

pub type TyEnv = Vec<(Ident, LTy)>;

#[must_use]
pub fn lookup_ty_env<'a>(env: &'a [(Ident, LTy)], name: &str) -> Option<&'a LTy> {
    env.iter().find(|(k, _)| k == name).map(|(_, v)| v)
}

#[must_use]
pub fn extend_ty_env(env: &[(Ident, LTy)], bindings: &[(Ident, LTy)]) -> TyEnv {
    let mut out = Vec::with_capacity(bindings.len() + env.len());
    out.extend_from_slice(bindings);
    out.extend_from_slice(env);
    out
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JoinSig {
    pub params: Vec<(Ident, LTy)>,
    pub join_pc: TagSet,
    pub ret_lty: LTy,
}

pub type JoinEnv = Vec<(Ident, JoinSig)>;

#[derive(Clone, Debug)]
struct TyEnvNode {
    name: Ident,
    lty: LTy,
    tail: Option<Arc<TyEnvNode>>,
}

/// Persistent `Arc`-backed type environment with O(1) extension/clone and iterative `Drop`.
#[derive(Clone, Debug, Default)]
pub(crate) struct ArcTyEnv(Option<Arc<TyEnvNode>>);

impl ArcTyEnv {
    #[must_use]
    pub(crate) const fn empty() -> Self {
        Self(None)
    }

    #[must_use]
    pub(crate) fn from_slice(env: &[(Ident, LTy)]) -> Self {
        let mut cur = Self::empty();
        for (name, lty) in env.iter().rev() {
            cur = Self::cons(name.clone(), lty.clone(), cur);
        }
        cur
    }

    #[must_use]
    pub(crate) fn cons(name: Ident, lty: LTy, mut tail: Self) -> Self {
        Self(Some(Arc::new(TyEnvNode {
            name,
            lty,
            tail: tail.0.take(),
        })))
    }

    #[must_use]
    pub(crate) fn extend_slice(&self, bindings: &[(Ident, LTy)]) -> Self {
        let mut cur = self.clone();
        for (name, lty) in bindings.iter().rev() {
            cur = Self::cons(name.clone(), lty.clone(), cur);
        }
        cur
    }

    #[must_use]
    pub(crate) fn lookup(&self, name: &str) -> Option<&LTy> {
        let mut cur = self.0.as_deref();
        while let Some(node) = cur {
            if node.name == name {
                return Some(&node.lty);
            }
            cur = node.tail.as_deref();
        }
        None
    }
}

impl Drop for ArcTyEnv {
    fn drop(&mut self) {
        let mut cur = self.0.take();
        while let Some(arc) = cur {
            match Arc::try_unwrap(arc) {
                Ok(mut node) => cur = node.tail.take(),
                Err(_) => break,
            }
        }
    }
}

#[derive(Clone, Debug)]
struct JoinEnvNode {
    label: Ident,
    sig: JoinSig,
    tail: Option<Arc<JoinEnvNode>>,
}

#[derive(Clone, Debug, Default)]
struct ArcJoinEnv(Option<Arc<JoinEnvNode>>);

impl ArcJoinEnv {
    const fn empty() -> Self {
        Self(None)
    }

    fn from_slice(jenv: &[(Ident, JoinSig)]) -> Self {
        let mut cur = Self::empty();
        for (label, sig) in jenv.iter().rev() {
            cur = Self::cons(label.clone(), sig.clone(), cur);
        }
        cur
    }

    fn cons(label: Ident, sig: JoinSig, mut tail: Self) -> Self {
        Self(Some(Arc::new(JoinEnvNode {
            label,
            sig,
            tail: tail.0.take(),
        })))
    }

    fn lookup(&self, label: &str) -> Option<&JoinSig> {
        let mut cur = self.0.as_deref();
        while let Some(node) = cur {
            if node.label == label {
                return Some(&node.sig);
            }
            cur = node.tail.as_deref();
        }
        None
    }
}

impl Drop for ArcJoinEnv {
    fn drop(&mut self) {
        let mut cur = self.0.take();
        while let Some(arc) = cur {
            match Arc::try_unwrap(arc) {
                Ok(mut node) => cur = node.tail.take(),
                Err(_) => break,
            }
        }
    }
}

#[must_use]
pub fn lty_subtype(sub: &LTy, sup: &LTy) -> bool {
    sub.ty == sup.ty && sub.tags.is_subset(&sup.tags)
}

// ---------------------------------------------------------------------------
// Tail-Jump Restriction Checker (Iterative, O(1) Stack Depth)
// ---------------------------------------------------------------------------

enum JumpWork<'a> {
    Expr(Vec<Ident>, &'a Expr),
    Plan(&'a Plan),
}

fn run_no_free_jumps(mut stack: Vec<JumpWork<'_>>) -> bool {
    while let Some(item) = stack.pop() {
        match item {
            JumpWork::Expr(bound_labels, expr) => match expr {
                Expr::Lit(_) | Expr::Var(_) | Expr::ConstRef(_) | Expr::TableLit { .. } => {}
                Expr::LetE { bound, body, .. } => {
                    stack.push(JumpWork::Expr(bound_labels, body));
                    stack.push(JumpWork::Expr(Vec::new(), bound));
                }
                Expr::IfE {
                    cond,
                    then_br,
                    else_br,
                } => {
                    stack.push(JumpWork::Expr(bound_labels.clone(), else_br));
                    stack.push(JumpWork::Expr(bound_labels, then_br));
                    stack.push(JumpWork::Expr(Vec::new(), cond));
                }
                Expr::CaseE { scrut, arms } => {
                    for a in arms {
                        stack.push(JumpWork::Expr(bound_labels.clone(), &a.body));
                    }
                    stack.push(JumpWork::Expr(Vec::new(), scrut));
                }
                Expr::Lam { body, .. } => {
                    stack.push(JumpWork::Expr(Vec::new(), body));
                }
                Expr::Proj { tup: body, .. } | Expr::Fail(body) => {
                    stack.push(JumpWork::Expr(Vec::new(), body));
                }
                Expr::App { fn_expr, args } => {
                    for a in args {
                        stack.push(JumpWork::Expr(Vec::new(), a));
                    }
                    stack.push(JumpWork::Expr(Vec::new(), fn_expr));
                }
                Expr::Call { args, .. }
                | Expr::Tuple(args)
                | Expr::Ctor { args, .. }
                | Expr::Prim { args, .. }
                | Expr::Host { args, .. } => {
                    for a in args {
                        stack.push(JumpWork::Expr(Vec::new(), a));
                    }
                }
                Expr::Join {
                    label, rhs, body, ..
                } => {
                    let mut next = Vec::with_capacity(bound_labels.len() + 1);
                    next.push(label.clone());
                    next.extend(bound_labels);
                    stack.push(JumpWork::Expr(next.clone(), body));
                    stack.push(JumpWork::Expr(next, rhs));
                }
                Expr::Jump { label, args } => {
                    if !bound_labels.contains(label) {
                        return false;
                    }
                    for a in args {
                        stack.push(JumpWork::Expr(Vec::new(), a));
                    }
                }
                Expr::Rel(plan) => {
                    stack.push(JumpWork::Plan(plan));
                }
                Expr::Stop { detail, .. } => {
                    if let Some(d) = detail {
                        stack.push(JumpWork::Expr(Vec::new(), d));
                    }
                }
            },
            JumpWork::Plan(plan) => match plan {
                Plan::SourceExpr(e) | Plan::SourceDB { cap: e, .. } => {
                    stack.push(JumpWork::Expr(Vec::new(), e));
                }
                Plan::Select { input, .. }
                | Plan::Drop { input, .. }
                | Plan::Rename { input, .. }
                | Plan::Derive { input, .. }
                | Plan::Filter { input, .. }
                | Plan::Distinct { input, .. }
                | Plan::DedupeBy { input, .. }
                | Plan::Sort { input, .. }
                | Plan::Limit { input, .. }
                | Plan::GroupBy { input, .. }
                | Plan::Summarize { input, .. }
                | Plan::SummaryPost { input, .. }
                | Plan::SuppressSmallGroups { input, .. }
                | Plan::SuppressSmallCells { input, .. }
                | Plan::Window { input, .. }
                | Plan::FillGaps { input, .. }
                | Plan::PivotWider { input, .. }
                | Plan::Unnest { input, .. }
                | Plan::PivotLonger { input, .. }
                | Plan::Crosstab { input, .. }
                | Plan::Redact { input, .. } => {
                    stack.push(JumpWork::Plan(input));
                }
                Plan::Join { left, right, .. } | Plan::Union { left, right } => {
                    stack.push(JumpWork::Plan(right));
                    stack.push(JumpWork::Plan(left));
                }
                Plan::Shuffle { input, seed: expr }
                | Plan::Pseudonymize {
                    input,
                    secret: expr,
                    ..
                } => {
                    stack.push(JumpWork::Expr(Vec::new(), expr));
                    stack.push(JumpWork::Plan(input));
                }
            },
        }
    }
    true
}

#[must_use]
pub fn no_free_jumps(bound_labels: &[Ident], expr: &Expr) -> bool {
    run_no_free_jumps(vec![JumpWork::Expr(bound_labels.to_vec(), expr)])
}

fn no_free_jumps_list(exprs: &[Expr]) -> bool {
    let stack = exprs
        .iter()
        .map(|e| JumpWork::Expr(Vec::new(), e))
        .collect();
    run_no_free_jumps(stack)
}

fn no_free_jumps_plan(plan: &Plan) -> bool {
    run_no_free_jumps(vec![JumpWork::Plan(plan)])
}

// ---------------------------------------------------------------------------
// Literal & Primitive Type Checking
// ---------------------------------------------------------------------------

pub fn check_literal(prog: &Program, pc: &TagSet, lit: &Literal) -> Result<LTy, CheckError> {
    match lit {
        Literal::Unit => Ok(LTy::new(Ty::Unit, pc.clone())),
        Literal::Bool(_) => Ok(LTy::new(Ty::Bool, pc.clone())),
        Literal::Int(n) => {
            if n.in_int64_range() {
                Ok(LTy::new(Ty::Int, pc.clone()))
            } else {
                err("integer literal out of 64-bit signed range")
            }
        }
        Literal::Decimal(d) => {
            if d.in_decimal_range() {
                Ok(LTy::new(Ty::Decimal, pc.clone()))
            } else {
                err("decimal literal out of 128-bit range")
            }
        }
        Literal::Float(_) => Ok(LTy::new(Ty::Float, pc.clone())),
        Literal::Text(_) => Ok(LTy::new(Ty::Text, pc.clone())),
        Literal::Bytes(_) => Ok(LTy::new(Ty::Bytes, pc.clone())),
        Literal::Date(_) => Ok(LTy::new(Ty::Date, pc.clone())),
        Literal::Timestamp(_) => Ok(LTy::new(Ty::Timestamp, pc.clone())),
        Literal::Duration(_) => Ok(LTy::new(Ty::Duration, pc.clone())),
        Literal::NoneLit(inner) => {
            if !inner.is_option() && valid_ty(prog, inner) {
                Ok(LTy::new(Ty::Option(Box::new(inner.clone())), pc.clone()))
            } else {
                err("invalid Option inner type in none literal")
            }
        }
    }
}

fn check_row_lit(prog: &Program, cols: &[ColSpec], row: &RowLit) -> bool {
    if cols.len() != row.cells.len() {
        return false;
    }
    cols.iter().zip(&row.cells).all(|(c, l)| {
        check_literal(prog, &TagSet::empty(), l).is_ok_and(|lty| lty.ty == c.ty.to_ty())
    })
}

pub fn check_prim_op(
    prog: &Program,
    pc: &TagSet,
    op: &PrimOp,
    args: &[LTy],
) -> Result<LTy, CheckError> {
    let mut lty = check_prim_op_types(prog, pc, op, args)?;
    if op.validates_untrusted() {
        lty.tags = lty.tags.remove("untrusted").union(pc);
    }
    Ok(lty)
}

fn check_prim_op_types(
    prog: &Program,
    pc: &TagSet,
    op: &PrimOp,
    args: &[LTy],
) -> Result<LTy, CheckError> {
    match (op, args) {
        (PrimOp::SomeVal(inner), [a]) => {
            if !inner.is_option() && valid_ty(prog, inner) && a.ty == *inner {
                Ok(LTy::new(
                    Ty::Option(Box::new(inner.clone())),
                    a.tags.union(pc),
                ))
            } else {
                err("someVal type mismatch")
            }
        }
        (
            PrimOp::IsSome | PrimOp::IsNone,
            [
                LTy {
                    ty: Ty::Option(_),
                    tags,
                },
            ],
        ) => Ok(LTy::new(Ty::Bool, tags.union(pc))),
        (
            PrimOp::UnwrapOr,
            [
                LTy {
                    ty: Ty::Option(inner),
                    tags: ts1,
                },
                LTy { ty: ty2, tags: ts2 },
            ],
        ) => {
            if inner.as_ref() == ty2 {
                Ok(LTy::new(ty2.clone(), ts1.union(ts2).union(pc)))
            } else {
                err("unwrapOr branch type mismatch")
            }
        }
        (
            PrimOp::UnwrapBang,
            [
                LTy {
                    ty: Ty::Option(inner),
                    tags: ts,
                },
            ],
        ) => Ok(LTy::new(inner.as_ref().clone(), ts.union(pc))),
        (PrimOp::OkVal(err_ty), [a]) => {
            if valid_ty(prog, err_ty) {
                Ok(LTy::new(
                    Ty::Result {
                        ok_ty: Box::new(a.ty.clone()),
                        err_ty: Box::new(err_ty.clone()),
                    },
                    a.tags.union(pc),
                ))
            } else {
                err("invalid errTy in okVal")
            }
        }
        (PrimOp::ErrVal(ok_ty), [a]) => {
            if valid_ty(prog, ok_ty) {
                Ok(LTy::new(
                    Ty::Result {
                        ok_ty: Box::new(ok_ty.clone()),
                        err_ty: Box::new(a.ty.clone()),
                    },
                    a.tags.union(pc),
                ))
            } else {
                err("invalid okTy in errVal")
            }
        }
        (
            PrimOp::AddInt | PrimOp::SubInt | PrimOp::MulInt | PrimOp::DivInt | PrimOp::ModInt,
            [
                LTy {
                    ty: Ty::Int,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Int,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Int, t1.union(t2).union(pc))),
        (
            PrimOp::NegInt,
            [
                LTy {
                    ty: Ty::Int,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Int, t1.union(pc))),
        (
            PrimOp::AddDec | PrimOp::SubDec | PrimOp::MulDec | PrimOp::DivDec,
            [
                LTy {
                    ty: Ty::Decimal,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Decimal,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Decimal, t1.union(t2).union(pc))),
        (
            PrimOp::NegDec,
            [
                LTy {
                    ty: Ty::Decimal,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Decimal, t1.union(pc))),
        (
            PrimOp::IntToDec,
            [
                LTy {
                    ty: Ty::Int,
                    tags: t1,
                },
            ],
        )
        | (
            PrimOp::BoolToDec,
            [
                LTy {
                    ty: Ty::Bool,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Decimal, t1.union(pc))),
        (PrimOp::Eq | PrimOp::Ne, [a1, a2]) => {
            if a1.ty == a2.ty && is_equatable_ty(&a1.ty) {
                Ok(LTy::new(
                    Ty::Bool,
                    prog.lty_full_tags(a1)
                        .union(&prog.lty_full_tags(a2))
                        .union(pc),
                ))
            } else {
                err("eq/ne requires matching equatable types")
            }
        }
        (PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge, [a1, a2]) => {
            if a1.ty == a2.ty && is_ordered_scalar_ty(&a1.ty) {
                Ok(LTy::new(
                    Ty::Bool,
                    prog.lty_full_tags(a1)
                        .union(&prog.lty_full_tags(a2))
                        .union(pc),
                ))
            } else {
                err("comparison requires matching ordered scalar types")
            }
        }
        (
            PrimOp::NotBool,
            [
                LTy {
                    ty: Ty::Bool,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Bool, t1.union(pc))),
        (
            PrimOp::AndBool | PrimOp::OrBool,
            [
                LTy {
                    ty: Ty::Bool,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Bool,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Bool, t1.union(t2).union(pc))),
        (
            PrimOp::ConcatText,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Text,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Text, t1.union(t2).union(pc))),
        (
            PrimOp::ContainsText,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Text,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Bool, t1.union(t2).union(pc))),
        (
            PrimOp::TrimText | PrimOp::LowerAsciiText,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Text, t1.union(pc))),
        (
            PrimOp::EmptyText,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Bool, t1.union(pc))),
        (
            PrimOp::IntToText,
            [
                LTy {
                    ty: Ty::Int,
                    tags: t1,
                },
            ],
        )
        | (
            PrimOp::DecToText,
            [
                LTy {
                    ty: Ty::Decimal,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Text, t1.union(pc))),
        (
            PrimOp::DateTruncMonth,
            [
                LTy {
                    ty: Ty::Date,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Date, t1.union(pc))),
        (
            PrimOp::AddDuration,
            [
                LTy {
                    ty: Ty::Timestamp,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Duration,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Timestamp, t1.union(t2).union(pc))),
        (
            PrimOp::DiffTimestamp,
            [
                LTy {
                    ty: Ty::Timestamp,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Timestamp,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Duration, t1.union(t2).union(pc))),
        (PrimOp::ListLit(elem_lty), elems) => {
            if valid_lty(prog, elem_lty) && elems.iter().all(|a| lty_subtype(a, elem_lty)) {
                Ok(LTy::new(Ty::List(Box::new(elem_lty.clone())), pc.clone()))
            } else {
                err(format!(
                    "listLit element type/tag mismatch (valid={}, elem={elem_lty:?}, elems={elems:?})",
                    valid_lty(prog, elem_lty)
                ))
            }
        }
        (
            PrimOp::ListLen,
            [
                LTy {
                    ty: Ty::List(_),
                    tags,
                },
            ],
        ) => Ok(LTy::new(Ty::Int, tags.union(pc))),
        (
            PrimOp::ListEmpty,
            [
                LTy {
                    ty: Ty::List(_),
                    tags,
                },
            ],
        ) => Ok(LTy::new(Ty::Bool, tags.union(pc))),
        (
            PrimOp::ListAppend,
            [
                LTy {
                    ty: Ty::List(elem_lty),
                    tags: ts_l,
                },
                item,
            ],
        ) => {
            if lty_subtype(item, elem_lty) {
                Ok(LTy::new(Ty::List(elem_lty.clone()), ts_l.union(pc)))
            } else {
                err("listAppend element mismatch")
            }
        }
        (
            PrimOp::ListConcat,
            [
                LTy {
                    ty: Ty::List(inner_lty),
                    tags: outer_ts,
                },
            ],
        ) => {
            if let Ty::List(elem_lty) = &inner_lty.ty {
                let inner_ts = &inner_lty.tags;
                Ok(LTy::new(
                    Ty::List(Box::new(elem_lty.add_tags(inner_ts))),
                    outer_ts.union(inner_ts).union(pc),
                ))
            } else {
                err("ill-typed primitive operation")
            }
        }
        (PrimOp::MapLit { key_lty, val_lty }, kv_args) => {
            let pairs_ok =
                kv_args.len().is_multiple_of(2)
                    && kv_args.as_chunks::<2>().0.iter().all(|pair| {
                        lty_subtype(&pair[0], key_lty) && lty_subtype(&pair[1], val_lty)
                    });
            if valid_lty(prog, key_lty)
                && valid_lty(prog, val_lty)
                && is_equatable_ty(&key_lty.ty)
                && pairs_ok
            {
                Ok(LTy::new(
                    Ty::Map {
                        key: Box::new(key_lty.clone()),
                        val: Box::new(val_lty.clone()),
                    },
                    pc.clone(),
                ))
            } else {
                err("mapLit key/value type mismatch")
            }
        }
        (
            PrimOp::MapGet,
            [
                LTy {
                    ty:
                        Ty::Map {
                            key: k_lty,
                            val: v_lty,
                        },
                    tags: map_ts,
                },
                LTy {
                    ty: q_ty,
                    tags: q_ts,
                },
            ],
        ) => {
            if *q_ty == k_lty.ty && is_equatable_ty(q_ty) && !v_lty.ty.is_option() {
                let res_tags = map_ts
                    .union(&prog.lty_full_tags(k_lty))
                    .union(&v_lty.tags)
                    .union(q_ts)
                    .union(pc);
                Ok(LTy::new(Ty::Option(Box::new(v_lty.ty.clone())), res_tags))
            } else {
                err("mapGet key type mismatch")
            }
        }
        (
            PrimOp::TableCount,
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => Ok(LTy::new(Ty::Int, tt.row_tags.union(t_ts).union(pc))),
        (
            PrimOp::TableConcat(schema),
            [
                LTy {
                    ty: Ty::List(elem_lty),
                    tags: list_ts,
                },
            ],
        ) => {
            if let Ty::Table(tt) = &elem_lty.ty {
                if schema == tt && valid_table_ty(prog, schema) {
                    let extra = elem_lty.tags.union(list_ts).union(pc);
                    let out_tt = TableTy {
                        cols: tt
                            .cols
                            .iter()
                            .map(|c| ColSpec {
                                agg_kind: AggKind::Raw,
                                ..c.clone()
                            })
                            .collect(),
                        row_tags: tt.row_tags.union(&extra),
                        order_tags: tt.order_tags.union(&extra),
                        grouped_by: None,
                        summarized: false,
                        distinct_by: None,
                    };
                    Ok(LTy::new(Ty::Table(out_tt), pc.clone()))
                } else {
                    err("tableConcat schema annotation mismatch")
                }
            } else {
                err("ill-typed primitive operation")
            }
        }
        (
            PrimOp::TableProfile,
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => Ok(LTy::new(
            Ty::Profile(tt.full_tags(&prog.datas).union(t_ts).union(pc)),
            pc.clone(),
        )),
        (
            PrimOp::StatsCorr { col_x, col_y },
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => match (tt.find_col(col_x), tt.find_col(col_y)) {
            (Some(cx), Some(cy)) => {
                if numeric_core_of_scalar(&cx.ty).is_some()
                    && numeric_core_of_scalar(&cy.ty).is_some()
                {
                    let s_tags = tt
                        .row_tags
                        .union(t_ts)
                        .union(&prog.col_full_tags(cx))
                        .union(&prog.col_full_tags(cy))
                        .union(pc);
                    Ok(LTy::new(Ty::Option(Box::new(Ty::Float)), s_tags))
                } else {
                    err("statsCorr requires numeric columns")
                }
            }
            _ => err("statsCorr missing column"),
        },
        (
            PrimOp::StatsLinReg { col_x, col_y },
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => match (tt.find_col(col_x), tt.find_col(col_y)) {
            (Some(cx), Some(cy)) => {
                if numeric_core_of_scalar(&cx.ty).is_some()
                    && numeric_core_of_scalar(&cy.ty).is_some()
                {
                    let s_tags = tt
                        .row_tags
                        .union(t_ts)
                        .union(&prog.col_full_tags(cx))
                        .union(&prog.col_full_tags(cy))
                        .union(pc);
                    Ok(LTy::new(Ty::LinearModel, s_tags))
                } else {
                    err("statsLinReg requires numeric columns")
                }
            }
            _ => err("statsLinReg missing column"),
        },
        (
            PrimOp::StatsTTest { col_x, col_y },
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => match (tt.find_col(col_x), tt.find_col(col_y)) {
            (Some(cx), Some(cy)) => {
                if numeric_core_of_scalar(&cx.ty).is_some()
                    && numeric_core_of_scalar(&cy.ty).is_some()
                {
                    let s_tags = tt
                        .row_tags
                        .union(t_ts)
                        .union(&prog.col_full_tags(cx))
                        .union(&prog.col_full_tags(cy))
                        .union(pc);
                    Ok(LTy::new(Ty::StatTest, s_tags))
                } else {
                    err("statsTTest requires numeric columns")
                }
            }
            _ => err("statsTTest missing column"),
        },
        (
            PrimOp::ChartMake { cols, .. },
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => {
            if !cols.is_empty() && cols.iter().all(|cn| tt.find_col(cn).is_some()) {
                let col_tags = TagSet::union_owned(
                    cols.iter()
                        .filter_map(|cn| tt.find_col(cn).map(|c| prog.col_full_tags(c))),
                );
                let c_tags = tt
                    .row_tags
                    .union(&tt.order_tags)
                    .union(t_ts)
                    .union(&col_tags)
                    .union(pc);
                Ok(LTy::new(Ty::Chart(c_tags), pc.clone()))
            } else {
                err("chartMake references unknown or empty columns")
            }
        }
        (
            PrimOp::ReportNew,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t_ts,
                },
            ],
        ) => Ok(LTy::new(Ty::Report(t_ts.union(pc)), pc.clone())),
        (
            PrimOp::ReportAddSummary,
            [
                LTy {
                    ty: Ty::Report(r_ts),
                    tags: ro_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: s_ts,
                },
            ],
        ) => Ok(LTy::new(
            Ty::Report(r_ts.union(ro_ts).union(s_ts).union(pc)),
            pc.clone(),
        )),
        (
            PrimOp::ReportAddChart,
            [
                LTy {
                    ty: Ty::Report(r_ts),
                    tags: ro_ts,
                },
                LTy {
                    ty: Ty::Chart(c_ts),
                    tags: co_ts,
                },
            ],
        ) => Ok(LTy::new(
            Ty::Report(r_ts.union(ro_ts).union(c_ts).union(co_ts).union(pc)),
            pc.clone(),
        )),
        (
            PrimOp::ReportAddTable,
            [
                LTy {
                    ty: Ty::Report(r_ts),
                    tags: ro_ts,
                },
                LTy {
                    ty: Ty::Table(tt),
                    tags: to_ts,
                },
            ],
        ) => Ok(LTy::new(
            Ty::Report(
                r_ts.union(ro_ts)
                    .union(&tt.full_tags(&prog.datas))
                    .union(to_ts)
                    .union(pc),
            ),
            pc.clone(),
        )),
        (PrimOp::UpcastLTy(target), [a]) => {
            if !has_cap_or_fn_ty(&a.ty)
                && valid_lty(prog, target)
                && crate::core::syntax::ty_tag_subtype(&a.ty, &target.ty)
                && a.tags.union(pc).is_subset(&target.tags)
            {
                Ok(target.add_tags(pc))
            } else {
                err("upcastLTy type or tag widening invalid")
            }
        }
        (
            PrimOp::AssertCond(_),
            [
                LTy {
                    ty: Ty::Bool,
                    tags: b_ts,
                },
            ],
        ) => Ok(LTy::new(Ty::Unit, b_ts.union(pc))),
        (
            PrimOp::PromiseUnique(cols),
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => {
            if !cols.is_empty()
                && distinct_idents(cols)
                && cols.iter().all(|cn| {
                    tt.find_col(cn)
                        .is_some_and(|c| is_equatable_ty(&c.ty.to_ty()))
                })
            {
                Ok(LTy::new(Ty::Unit, t_ts.union(pc)))
            } else {
                err("promiseUnique requires non-empty distinct equatable columns")
            }
        }
        (
            PrimOp::ListNth,
            [
                LTy {
                    ty: Ty::List(elem_lty),
                    tags: l_ts,
                },
                LTy {
                    ty: Ty::Int,
                    tags: i_ts,
                },
            ],
        ) => Ok(elem_lty.add_tags(&l_ts.union(i_ts).union(pc))),
        (PrimOp::Ext(ext_op), _) => check_ext_prim_op(prog, pc, ext_op, args),
        _ => err("ill-typed primitive operation"),
    }
}

fn parse_chart_ex_opt_tags(
    has_title: bool,
    has_trend: bool,
    has_bins: bool,
    rest: &[LTy],
) -> Option<TagSet> {
    match (has_title, has_trend, has_bins, rest) {
        (
            true,
            true,
            true,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
                LTy {
                    ty: Ty::LinearModel,
                    tags: t2,
                },
                LTy {
                    ty: Ty::Int,
                    tags: t3,
                },
            ],
        ) => Some(t1.union(t2).union(t3)),
        (
            true,
            true,
            false,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
                LTy {
                    ty: Ty::LinearModel,
                    tags: t2,
                },
            ],
        ) => Some(t1.union(t2)),
        (
            true,
            false,
            true,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Int,
                    tags: t3,
                },
            ],
        ) => Some(t1.union(t3)),
        (
            true,
            false,
            false,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
            ],
        ) => Some(t1.clone()),
        (
            false,
            true,
            true,
            [
                LTy {
                    ty: Ty::LinearModel,
                    tags: t2,
                },
                LTy {
                    ty: Ty::Int,
                    tags: t3,
                },
            ],
        ) => Some(t2.union(t3)),
        (
            false,
            true,
            false,
            [
                LTy {
                    ty: Ty::LinearModel,
                    tags: t2,
                },
            ],
        ) => Some(t2.clone()),
        (
            false,
            false,
            true,
            [
                LTy {
                    ty: Ty::Int,
                    tags: t3,
                },
            ],
        ) => Some(t3.clone()),
        (false, false, false, []) => Some(TagSet::empty()),
        _ => None,
    }
}

fn check_table_build_args(
    prog: &Program,
    cols: &[ColSpec],
    row_tags: &TagSet,
    args: &[LTy],
) -> bool {
    if cols.is_empty() {
        return args.is_empty();
    }
    if !args.len().is_multiple_of(cols.len()) {
        return false;
    }
    args.chunks_exact(cols.len()).all(|row| {
        cols.iter().zip(row).all(|(c, a)| {
            a.ty == c.ty.to_ty() && prog.lty_full_tags(a).is_subset(&c.tags.union(row_tags))
        })
    })
}

fn valid_report_kpi_elem(el: &LTy) -> bool {
    match &el.ty {
        Ty::Tuple(elems) => {
            (elems.len() == 2 || elems.len() == 3) && elems.iter().all(|e| !has_cap_or_fn_ty(&e.ty))
        }
        _ => false,
    }
}

fn check_ext_prim_op_arith_and_text(
    prog: &Program,
    pc: &TagSet,
    op: &ExtPrimOp,
    args: &[LTy],
) -> Result<LTy, CheckError> {
    match (op, args) {
        (
            ExtPrimOp::AddFloat
            | ExtPrimOp::SubFloat
            | ExtPrimOp::MulFloat
            | ExtPrimOp::DivFloat
            | ExtPrimOp::MathPow,
            [
                LTy {
                    ty: Ty::Float,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Float,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Float, t1.union(t2).union(pc))),
        (
            ExtPrimOp::NegFloat
            | ExtPrimOp::AbsFloat
            | ExtPrimOp::MathSqrt
            | ExtPrimOp::MathExp
            | ExtPrimOp::MathLn
            | ExtPrimOp::MathLog10,
            [
                LTy {
                    ty: Ty::Float,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Float, t1.union(pc))),
        (
            ExtPrimOp::AbsDecimal,
            [
                LTy {
                    ty: Ty::Decimal,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Decimal, t1.union(pc))),
        (
            ExtPrimOp::AbsInt,
            [
                LTy {
                    ty: Ty::Int,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Int, t1.union(pc))),
        (
            ExtPrimOp::RoundFloat | ExtPrimOp::RoundFloatEven,
            [
                LTy {
                    ty: Ty::Float,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Int,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Float, t1.union(t2).union(pc))),
        (
            ExtPrimOp::RoundDecimal | ExtPrimOp::RoundDecimalEven,
            [
                LTy {
                    ty: Ty::Decimal,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Int,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Decimal, t1.union(t2).union(pc))),
        (
            ExtPrimOp::CeilFloat | ExtPrimOp::FloorFloat | ExtPrimOp::TruncFloat,
            [
                LTy {
                    ty: Ty::Float,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Int, t1.union(pc))),
        (
            ExtPrimOp::CeilDecimal | ExtPrimOp::FloorDecimal | ExtPrimOp::TruncDecimal,
            [
                LTy {
                    ty: Ty::Decimal,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Int, t1.union(pc))),
        (
            ExtPrimOp::IntToFloat,
            [
                LTy {
                    ty: Ty::Int,
                    tags: t1,
                },
            ],
        )
        | (
            ExtPrimOp::DecToFloat,
            [
                LTy {
                    ty: Ty::Decimal,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Float, t1.union(pc))),
        (
            ExtPrimOp::ClampInt,
            [
                LTy {
                    ty: Ty::Int,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Int,
                    tags: t2,
                },
                LTy {
                    ty: Ty::Int,
                    tags: t3,
                },
            ],
        ) => Ok(LTy::new(Ty::Int, t1.union(t2).union(t3).union(pc))),
        (
            ExtPrimOp::ClampFloat,
            [
                LTy {
                    ty: Ty::Float,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Float,
                    tags: t2,
                },
                LTy {
                    ty: Ty::Float,
                    tags: t3,
                },
            ],
        ) => Ok(LTy::new(Ty::Float, t1.union(t2).union(t3).union(pc))),
        (
            ExtPrimOp::ClampDecimal,
            [
                LTy {
                    ty: Ty::Decimal,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Decimal,
                    tags: t2,
                },
                LTy {
                    ty: Ty::Decimal,
                    tags: t3,
                },
            ],
        ) => Ok(LTy::new(Ty::Decimal, t1.union(t2).union(t3).union(pc))),
        (
            ExtPrimOp::RoundToFloat | ExtPrimOp::RoundToFloatEven,
            [
                LTy {
                    ty: Ty::Float,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Float,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Float, t1.union(t2).union(pc))),
        (
            ExtPrimOp::OptSubInt,
            [
                LTy {
                    ty: Ty::Int,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Option(inner),
                    tags: t2,
                },
            ],
        ) if matches!(inner.as_ref(), Ty::Int) => Ok(LTy::new(
            Ty::Option(Box::new(Ty::Int)),
            t1.union(t2).union(pc),
        )),
        (
            ExtPrimOp::OptSubDec,
            [
                LTy {
                    ty: Ty::Decimal,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Option(inner),
                    tags: t2,
                },
            ],
        ) if matches!(inner.as_ref(), Ty::Decimal) => Ok(LTy::new(
            Ty::Option(Box::new(Ty::Decimal)),
            t1.union(t2).union(pc),
        )),
        (
            ExtPrimOp::OptSubFloat,
            [
                LTy {
                    ty: Ty::Float,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Option(inner),
                    tags: t2,
                },
            ],
        ) if matches!(inner.as_ref(), Ty::Float) => Ok(LTy::new(
            Ty::Option(Box::new(Ty::Float)),
            t1.union(t2).union(pc),
        )),
        (ExtPrimOp::ValToText, [a]) => {
            let is_secret = matches!(a.ty, Ty::Secret(_));
            if is_secret || !has_cap_or_fn_ty(&a.ty) {
                let base = prog.lty_full_tags(a);
                let extra = if is_secret {
                    base.union(&TagSet::singleton("secret".to_string()))
                } else {
                    base
                };
                Ok(LTy::new(Ty::Text, extra.union(pc)))
            } else {
                err("valToText cannot inspect capability or closure")
            }
        }
        (
            ExtPrimOp::LowerText | ExtPrimOp::UpperText,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Text, t1.union(pc))),
        (
            ExtPrimOp::TextLen,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Int, t1.union(pc))),
        (
            ExtPrimOp::SliceText,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Int,
                    tags: t2,
                },
                LTy {
                    ty: Ty::Int,
                    tags: t3,
                },
            ],
        ) => Ok(LTy::new(Ty::Text, t1.union(t2).union(t3).union(pc))),
        (
            ExtPrimOp::StartsWithText | ExtPrimOp::EndsWithText | ExtPrimOp::RegexMatch,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Text,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Bool, t1.union(t2).union(pc))),
        (
            ExtPrimOp::RegexExtract,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Text,
                    tags: t2,
                },
                LTy {
                    ty: Ty::Int,
                    tags: t3,
                },
            ],
        ) => Ok(LTy::new(
            Ty::Option(Box::new(Ty::Text)),
            t1.union(t2).union(t3).union(pc),
        )),
        (
            ExtPrimOp::RegexReplace,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Text,
                    tags: t2,
                },
                LTy {
                    ty: Ty::Text,
                    tags: t3,
                },
            ],
        ) => Ok(LTy::new(Ty::Text, t1.union(t2).union(t3).union(pc))),
        (
            ExtPrimOp::JsonGet,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Text,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(
            Ty::Option(Box::new(Ty::Text)),
            t1.union(t2).union(pc),
        )),
        (
            ExtPrimOp::TryParseDate,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Option(Box::new(Ty::Date)), t1.union(pc))),
        (
            ExtPrimOp::TryParseInt,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Option(Box::new(Ty::Int)), t1.union(pc))),
        (
            ExtPrimOp::TryParseDecimal,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Option(Box::new(Ty::Decimal)), t1.union(pc))),
        (
            ExtPrimOp::TryParseFloat,
            [
                LTy {
                    ty: Ty::Text,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Option(Box::new(Ty::Float)), t1.union(pc))),
        _ => err("ill-typed ExtPrimOp"),
    }
}

fn check_ext_prim_op_time_and_coll(
    prog: &Program,
    pc: &TagSet,
    op: &ExtPrimOp,
    args: &[LTy],
) -> Result<LTy, CheckError> {
    match (op, args) {
        (
            ExtPrimOp::DateTruncUnit(_),
            [
                LTy {
                    ty: Ty::Date,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Date, t1.union(pc))),
        (
            ExtPrimOp::DateTruncUnit(_),
            [
                LTy {
                    ty: Ty::Timestamp,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Timestamp, t1.union(pc))),
        (
            ExtPrimOp::DateTruncDuration,
            [
                LTy {
                    ty: Ty::Timestamp,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Duration,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Timestamp, t1.union(t2).union(pc))),
        (
            ExtPrimOp::MonthsBetween | ExtPrimOp::DaysBetween,
            [
                LTy {
                    ty: Ty::Date,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Date,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Int, t1.union(t2).union(pc))),
        (
            ExtPrimOp::InTz,
            [
                LTy {
                    ty: Ty::Timestamp,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Text,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Text, t1.union(t2).union(pc))),
        (
            ExtPrimOp::DateInTz,
            [
                LTy {
                    ty: Ty::Timestamp,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Text,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Date, t1.union(t2).union(pc))),
        (
            ExtPrimOp::AddDays,
            [
                LTy {
                    ty: Ty::Date,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Int,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Date, t1.union(t2).union(pc))),
        (
            ExtPrimOp::DateYear,
            [
                LTy {
                    ty: Ty::Date,
                    tags: t1,
                },
            ],
        ) => Ok(LTy::new(Ty::Int, t1.union(pc))),
        (
            ExtPrimOp::AtMidnightInTz,
            [
                LTy {
                    ty: Ty::Date,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Text,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Timestamp, t1.union(t2).union(pc))),
        (
            ExtPrimOp::MakeDuration,
            [
                LTy {
                    ty: Ty::Int,
                    tags: t1,
                },
                LTy {
                    ty: Ty::Int,
                    tags: t2,
                },
            ],
        ) => Ok(LTy::new(Ty::Duration, t1.union(t2).union(pc))),
        (
            ExtPrimOp::InList,
            [
                a,
                list_lty @ LTy {
                    ty: Ty::List(el), ..
                },
            ],
        ) => {
            let ty_ok = match &a.ty {
                Ty::Option(inner) => inner.as_ref() == &el.ty,
                _ => a.ty == el.ty,
            };
            if ty_ok && is_equatable_ty(&a.ty) {
                Ok(LTy::new(
                    Ty::Bool,
                    prog.lty_full_tags(a)
                        .union(&prog.lty_full_tags(list_lty))
                        .union(pc),
                ))
            } else {
                err("inList element type mismatch")
            }
        }
        (ExtPrimOp::IsVariant(_), [a]) => {
            if is_equatable_ty(&a.ty) {
                Ok(LTy::new(Ty::Bool, a.tags.union(pc)))
            } else {
                err("isVariant operand must be first-order data value")
            }
        }
        (
            ExtPrimOp::ListFirst,
            [
                LTy {
                    ty: Ty::List(el),
                    tags: l_ts,
                },
            ],
        ) => {
            if !el.ty.is_option() {
                Ok(LTy::new(
                    Ty::Option(Box::new(el.ty.clone())),
                    el.tags.union(l_ts).union(pc),
                ))
            } else {
                err("listFirst on nested Option not permitted")
            }
        }
        (
            ExtPrimOp::ListFirstBang,
            [
                LTy {
                    ty: Ty::List(el),
                    tags: l_ts,
                },
            ],
        ) => Ok(el.add_tags(&l_ts.union(pc))),
        (
            ExtPrimOp::TableEmpty,
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => Ok(LTy::new(Ty::Bool, tt.row_tags.union(t_ts).union(pc))),
        (
            ExtPrimOp::TableFirstBang(row_type),
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => {
            let Some(d_decl) = prog.find_data(row_type) else {
                return err(format!("unknown table row type '{row_type}'"));
            };
            let [c_decl] = d_decl.ctors.as_slice() else {
                return err("tableFirstBang rowType must have single constructor");
            };
            if c_decl.name == "__TableRow"
                && c_decl.fields.len() == tt.cols.len()
                && c_decl
                    .fields
                    .iter()
                    .zip(&tt.cols)
                    .all(|(f, c)| f.ty == c.ty.to_ty() && c.tags.is_subset(&f.tags))
            {
                Ok(LTy::new(
                    Ty::Data(row_type.clone()),
                    tt.row_tags.union(&tt.order_tags).union(t_ts).union(pc),
                ))
            } else {
                err("tableFirstBang rowType schema mismatch")
            }
        }
        (
            ExtPrimOp::TableRowsToList(row_type),
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => {
            let Some(d_decl) = prog.find_data(row_type) else {
                return err(format!("unknown table row type '{row_type}'"));
            };
            let [c_decl] = d_decl.ctors.as_slice() else {
                return err("tableRowsToList rowType must have single constructor");
            };
            if c_decl.name == "__TableRow"
                && c_decl.fields.len() == tt.cols.len()
                && c_decl
                    .fields
                    .iter()
                    .zip(&tt.cols)
                    .all(|(f, c)| f.ty == c.ty.to_ty() && c.tags.is_subset(&f.tags))
            {
                let r_ts = tt.row_tags.union(&tt.order_tags).union(t_ts).union(pc);
                Ok(LTy::new(
                    Ty::List(Box::new(LTy::new(Ty::Data(row_type.clone()), r_ts.clone()))),
                    r_ts,
                ))
            } else {
                err("tableRowsToList rowType schema mismatch")
            }
        }
        _ => err("ill-typed ExtPrimOp"),
    }
}

fn check_ext_prim_op_stats_and_misc(
    prog: &Program,
    pc: &TagSet,
    op: &ExtPrimOp,
    args: &[LTy],
) -> Result<LTy, CheckError> {
    match (op, args) {
        (
            ExtPrimOp::TableColSum(col),
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => {
            let Some(c) = tt.find_col(col) else {
                return err(format!("unknown column '{col}' in tableColSum"));
            };
            match numeric_core_of_scalar(&c.ty) {
                Some(n_ty) => Ok(LTy::new(
                    n_ty.to_ty(),
                    tt.row_tags
                        .union(&prog.col_full_tags(c))
                        .union(t_ts)
                        .union(pc),
                )),
                None => err("tableColSum requires numeric column"),
            }
        }
        (
            ExtPrimOp::TableColMean(col),
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => {
            let Some(c) = tt.find_col(col) else {
                return err(format!("unknown column '{col}' in tableColMean"));
            };
            let tags = tt
                .row_tags
                .union(&prog.col_full_tags(c))
                .union(t_ts)
                .union(pc);
            match numeric_core_of_scalar(&c.ty) {
                Some(ScalarTy::Decimal) => Ok(LTy::new(Ty::Option(Box::new(Ty::Decimal)), tags)),
                Some(_) => Ok(LTy::new(Ty::Option(Box::new(Ty::Float)), tags)),
                None => err("tableColMean requires numeric column"),
            }
        }
        (
            ExtPrimOp::TableColStddev(col),
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => {
            let Some(c) = tt.find_col(col) else {
                return err(format!("unknown column '{col}' in tableColStddev"));
            };
            if numeric_core_of_scalar(&c.ty).is_some() {
                Ok(LTy::new(
                    Ty::Option(Box::new(Ty::Float)),
                    tt.row_tags
                        .union(&prog.col_full_tags(c))
                        .union(t_ts)
                        .union(pc),
                ))
            } else {
                err("tableColStddev requires numeric column")
            }
        }
        (ExtPrimOp::TableBuildDynamic(schema), _) => {
            if valid_table_ty(prog, schema)
                && !schema.summarized
                && schema.grouped_by.is_none()
                && schema.distinct_by.is_none()
                && schema
                    .cols
                    .iter()
                    .all(|c| !c.bucketed && c.agg_kind == AggKind::Raw)
                && check_table_build_args(prog, &schema.cols, &schema.row_tags, args)
            {
                let out_tt = TableTy {
                    row_tags: schema.row_tags.union(pc),
                    order_tags: schema.order_tags.union(pc),
                    ..schema.clone()
                };
                Ok(LTy::new(Ty::Table(out_tt), pc.clone()))
            } else {
                err("invalid schema or cells in tableBuildDynamic")
            }
        }
        (
            ExtPrimOp::TableCoerce(target),
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => {
            if valid_table_ty(prog, target)
                && target.cols.iter().all(|dc| {
                    tt.find_col(&dc.name).is_some_and(|sc| {
                        can_coerce_scalar_ty(&sc.ty, &dc.ty) && sc.tags.is_subset(&dc.tags)
                    })
                })
                && tt.row_tags.is_subset(&target.row_tags)
                && tt.order_tags.is_subset(&target.order_tags)
                && !target.summarized
                && target.grouped_by.is_none()
                && target.distinct_by.is_none()
                && target
                    .cols
                    .iter()
                    .all(|c| !c.bucketed && c.agg_kind == AggKind::Raw)
            {
                Ok(LTy::new(Ty::Table(target.clone()), t_ts.union(pc)))
            } else {
                err("invalid tableCoerce target schema")
            }
        }
        (
            ExtPrimOp::RecordField { field_idx, .. },
            [
                LTy {
                    ty: Ty::LinearModel,
                    tags: ts,
                },
            ],
        ) => {
            if *field_idx < crate::core::bigint::BigInt::from(3u64) {
                Ok(LTy::new(Ty::Float, ts.union(pc)))
            } else {
                err("LinearModel field index out of bounds")
            }
        }
        (
            ExtPrimOp::RecordField { field_idx, .. },
            [
                LTy {
                    ty: Ty::StatTest,
                    tags: ts,
                },
            ],
        ) => {
            if *field_idx < crate::core::bigint::BigInt::from(2u64) {
                Ok(LTy::new(Ty::Float, ts.union(pc)))
            } else {
                err("StatTest field index out of bounds")
            }
        }
        (
            ExtPrimOp::RecordField {
                type_name,
                field_idx,
                ..
            },
            [
                LTy {
                    ty: Ty::Data(d_name),
                    tags: ts,
                },
            ],
        ) => {
            if type_name != d_name {
                return err("recordField typeName mismatch");
            }
            let Some(d_decl) = prog.find_data(d_name) else {
                return err(format!("unknown data type '{d_name}' in recordField"));
            };
            let [c_decl] = d_decl.ctors.as_slice() else {
                return err("recordField requires single-constructor Data type");
            };
            let Some(idx_u) = field_idx.to_u64() else {
                return err("recordField index out of bounds");
            };
            match usize::try_from(idx_u)
                .ok()
                .and_then(|idx| c_decl.fields.get(idx))
            {
                Some(f_lty) => Ok(f_lty.add_tags(&ts.union(pc))),
                None => err("recordField index out of bounds"),
            }
        }
        (
            ExtPrimOp::StatsWelchTTest(col),
            [
                LTy {
                    ty: Ty::Table(tt_a),
                    tags: ts_a,
                },
                LTy {
                    ty: Ty::Table(tt_b),
                    tags: ts_b,
                },
            ],
        ) => match (tt_a.find_col(col), tt_b.find_col(col)) {
            (Some(ca), Some(cb)) => {
                if numeric_core_of_scalar(&ca.ty).is_some()
                    && numeric_core_of_scalar(&cb.ty).is_some()
                {
                    let s_tags = tt_a
                        .row_tags
                        .union(&prog.col_full_tags(ca))
                        .union(ts_a)
                        .union(&tt_b.row_tags)
                        .union(&prog.col_full_tags(cb))
                        .union(ts_b)
                        .union(pc);
                    Ok(LTy::new(Ty::StatTest, s_tags))
                } else {
                    err("statsWelchTTest requires numeric column")
                }
            }
            _ => err("statsWelchTTest missing column"),
        },
        (
            ExtPrimOp::StatsCorrSpearman { col_x, col_y },
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => match (tt.find_col(col_x), tt.find_col(col_y)) {
            (Some(cx), Some(cy)) => {
                if numeric_core_of_scalar(&cx.ty).is_some()
                    && numeric_core_of_scalar(&cy.ty).is_some()
                {
                    let s_tags = tt
                        .row_tags
                        .union(t_ts)
                        .union(&prog.col_full_tags(cx))
                        .union(&prog.col_full_tags(cy))
                        .union(pc);
                    Ok(LTy::new(Ty::Float, s_tags))
                } else {
                    err("statsCorrSpearman requires numeric columns")
                }
            }
            _ => err("statsCorrSpearman missing column"),
        },
        (
            ExtPrimOp::LinearModelPredict,
            [
                LTy {
                    ty: Ty::LinearModel,
                    tags: m_ts,
                },
                LTy {
                    ty: x_ty,
                    tags: x_ts,
                },
            ],
        ) => {
            if is_numeric_ty(x_ty) {
                Ok(LTy::new(Ty::Float, m_ts.union(x_ts).union(pc)))
            } else {
                err("linearModelPredict requires numeric x")
            }
        }
        (
            ExtPrimOp::StatsChiSquareIndependence { col_x, col_y },
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => match (tt.find_col(col_x), tt.find_col(col_y)) {
            (Some(cx), Some(cy)) => {
                if is_equatable_ty(&cx.ty.to_ty()) && is_equatable_ty(&cy.ty.to_ty()) {
                    let s_tags = tt
                        .row_tags
                        .union(t_ts)
                        .union(&prog.col_full_tags(cx))
                        .union(&prog.col_full_tags(cy))
                        .union(pc);
                    Ok(LTy::new(Ty::StatTest, s_tags))
                } else {
                    err("statsChiSquareIndependence requires equatable columns")
                }
            }
            _ => err("statsChiSquareIndependence missing column"),
        },
        (
            ExtPrimOp::StatsChiSquareGof { observed, expected },
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => match (tt.find_col(observed), tt.find_col(expected)) {
            (Some(co), Some(ce)) => {
                if numeric_core_of_scalar(&co.ty).is_some()
                    && numeric_core_of_scalar(&ce.ty).is_some()
                {
                    let s_tags = tt
                        .row_tags
                        .union(t_ts)
                        .union(&prog.col_full_tags(co))
                        .union(&prog.col_full_tags(ce))
                        .union(pc);
                    Ok(LTy::new(Ty::StatTest, s_tags))
                } else {
                    err("statsChiSquareGof requires numeric columns")
                }
            }
            _ => err("statsChiSquareGof missing column"),
        },
        (
            ExtPrimOp::StatsOutliers {
                col,
                flag_col,
                flag_tags,
                ..
            },
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
                LTy {
                    ty: th_ty,
                    tags: th_ts,
                },
            ],
        ) => {
            let Some(c) = tt.find_col(col) else {
                return err(format!("missing column '{col}' in statsOutliers"));
            };
            if numeric_core_of_scalar(&c.ty).is_some()
                && is_numeric_ty(th_ty)
                && valid_tag_set(prog, flag_tags)
                && tt.find_col(flag_col).is_none()
            {
                let eff_tags = prog
                    .col_full_tags(c)
                    .union(&flag_tags.union(th_ts))
                    .union(&tt.row_tags);
                let mut out_cols: Vec<ColSpec> = tt
                    .cols
                    .iter()
                    .map(|col| ColSpec {
                        agg_kind: AggKind::Raw,
                        ..col.clone()
                    })
                    .collect();
                out_cols.push(ColSpec {
                    name: flag_col.clone(),
                    ty: ScalarTy::Bool,
                    tags: eff_tags,
                    bucketed: false,
                    agg_kind: AggKind::Raw,
                });
                Ok(LTy::new(
                    Ty::Table(TableTy {
                        cols: out_cols,
                        row_tags: tt.row_tags.clone(),
                        order_tags: tt.order_tags.clone(),
                        grouped_by: None,
                        summarized: false,
                        distinct_by: None,
                    }),
                    t_ts.union(pc),
                ))
            } else {
                err("invalid statsOutliers column, threshold, or flag column")
            }
        }
        (
            ExtPrimOp::TableProfileEx { row_tags, col_tags },
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => {
            if valid_tag_set(prog, row_tags)
                && col_tags.iter().all(|(_, ts)| valid_tag_set(prog, ts))
            {
                let extra_col_tags = TagSet::union_list(col_tags.iter().map(|(_, ts)| ts));
                let all_ex = tt
                    .full_tags(&prog.datas)
                    .union(t_ts)
                    .union(row_tags)
                    .union(&extra_col_tags);
                Ok(LTy::new(Ty::Profile(all_ex.union(pc)), pc.clone()))
            } else {
                err("invalid tags in tableProfileEx")
            }
        }
        (
            ExtPrimOp::ChartMakeEx {
                x_col,
                y_col,
                color_col,
                value_col,
                has_title_expr,
                has_trendline_expr,
                has_bins_expr,
                ..
            },
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
                rest @ ..,
            ],
        ) => {
            let req_cols: Vec<&Ident> = [x_col, y_col, color_col, value_col]
                .into_iter()
                .filter_map(|o| o.as_ref())
                .collect();
            if req_cols.iter().all(|cn| tt.find_col(cn).is_some()) {
                match parse_chart_ex_opt_tags(
                    *has_title_expr,
                    *has_trendline_expr,
                    *has_bins_expr,
                    rest,
                ) {
                    Some(opt_tags) => {
                        let col_tags = TagSet::union_owned(
                            req_cols
                                .iter()
                                .filter_map(|cn| tt.find_col(cn).map(|c| prog.col_full_tags(c))),
                        );
                        let c_tags = tt
                            .row_tags
                            .union(&tt.order_tags)
                            .union(t_ts)
                            .union(&col_tags)
                            .union(&opt_tags)
                            .union(pc);
                        Ok(LTy::new(Ty::Chart(c_tags), pc.clone()))
                    }
                    None => err("chartMakeEx argument mismatch"),
                }
            } else {
                err("chartMakeEx missing column")
            }
        }
        (
            ExtPrimOp::TableEq,
            [
                LTy {
                    ty: Ty::Table(tt1),
                    tags: t_ts1,
                },
                LTy {
                    ty: Ty::Table(tt2),
                    tags: t_ts2,
                },
            ],
        ) => {
            if tt1.cols.len() == tt2.cols.len()
                && tt1
                    .cols
                    .iter()
                    .zip(&tt2.cols)
                    .all(|(c1, c2)| c1.name == c2.name && c1.ty == c2.ty)
            {
                let eq_tags = tt1
                    .full_tags(&prog.datas)
                    .union(&tt2.full_tags(&prog.datas))
                    .union(t_ts1)
                    .union(t_ts2)
                    .union(pc);
                Ok(LTy::new(Ty::Bool, eq_tags))
            } else {
                err("tableEq schema mismatch")
            }
        }
        (
            ExtPrimOp::TableEq,
            [
                LTy {
                    ty: Ty::DynamicTable(dt1),
                    tags: t_ts1,
                },
                LTy {
                    ty: Ty::Table(tt2),
                    tags: t_ts2,
                },
            ],
        ) => Ok(LTy::new(
            Ty::Bool,
            dt1.union(&tt2.full_tags(&prog.datas))
                .union(t_ts1)
                .union(t_ts2)
                .union(pc),
        )),
        (
            ExtPrimOp::TableEq,
            [
                LTy {
                    ty: Ty::Table(tt1),
                    tags: t_ts1,
                },
                LTy {
                    ty: Ty::DynamicTable(dt2),
                    tags: t_ts2,
                },
            ],
        ) => Ok(LTy::new(
            Ty::Bool,
            tt1.full_tags(&prog.datas)
                .union(dt2)
                .union(t_ts1)
                .union(t_ts2)
                .union(pc),
        )),
        (
            ExtPrimOp::TableEq,
            [
                LTy {
                    ty: Ty::DynamicTable(dt1),
                    tags: t_ts1,
                },
                LTy {
                    ty: Ty::DynamicTable(dt2),
                    tags: t_ts2,
                },
            ],
        ) => Ok(LTy::new(
            Ty::Bool,
            dt1.union(dt2).union(t_ts1).union(t_ts2).union(pc),
        )),
        (
            ExtPrimOp::FormatCsv,
            [
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
                LTy {
                    ty: Ty::Bool,
                    tags: s_ts,
                },
            ],
        ) => Ok(LTy::new(
            Ty::Text,
            tt.full_tags(&prog.datas).union(t_ts).union(s_ts).union(pc),
        )),
        (ExtPrimOp::JsonEncode(_), [a]) => {
            if !has_cap_or_fn_ty(&a.ty) {
                Ok(LTy::new(Ty::Text, prog.lty_full_tags(a).union(pc)))
            } else {
                err("jsonEncode cannot serialize capability or closure")
            }
        }
        (
            ExtPrimOp::ListJoin,
            [
                LTy {
                    ty: Ty::List(el),
                    tags: l_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: s_ts,
                },
            ],
        ) if el.ty == Ty::Text => Ok(LTy::new(
            Ty::Text,
            el.tags.union(l_ts).union(s_ts).union(pc),
        )),
        (
            ExtPrimOp::PromiseAll,
            [
                LTy {
                    ty: Ty::Table(_),
                    tags: t_ts,
                },
            ],
        ) => Ok(LTy::new(Ty::Bool, t_ts.union(pc))),
        (
            ExtPrimOp::ReportAddHeading(_)
            | ExtPrimOp::ReportAddMarkdown
            | ExtPrimOp::ReportAddCallout(_),
            [
                LTy {
                    ty: Ty::Report(r_ts),
                    tags: ro_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: s_ts,
                },
            ],
        ) => Ok(LTy::new(
            Ty::Report(r_ts.union(ro_ts).union(s_ts).union(pc)),
            pc.clone(),
        )),
        (
            ExtPrimOp::ReportAddProfile,
            [
                LTy {
                    ty: Ty::Report(r_ts),
                    tags: ro_ts,
                },
                LTy {
                    ty: Ty::Profile(p_ts),
                    tags: po_ts,
                },
            ],
        ) => Ok(LTy::new(
            Ty::Report(r_ts.union(ro_ts).union(p_ts).union(po_ts).union(pc)),
            pc.clone(),
        )),
        (
            ExtPrimOp::ReportAddKpiRow,
            [
                LTy {
                    ty: Ty::Report(r_ts),
                    tags: ro_ts,
                },
                LTy {
                    ty: Ty::List(el),
                    tags: lo_ts,
                },
            ],
        ) => {
            if valid_report_kpi_elem(el) {
                Ok(LTy::new(
                    Ty::Report(
                        r_ts.union(ro_ts)
                            .union(&prog.lty_full_tags(el))
                            .union(lo_ts)
                            .union(pc),
                    ),
                    pc.clone(),
                ))
            } else {
                err("reportAddKpiRow requires List((Text, Text[, Text]))")
            }
        }
        (
            ExtPrimOp::ReportAddTabs,
            [
                LTy {
                    ty: Ty::Report(r_ts),
                    tags: ro_ts,
                },
                LTy {
                    ty: Ty::List(el),
                    tags: lo_ts,
                },
            ],
        ) => match &el.ty {
            Ty::Tuple(elems)
                if elems.len() == 2
                    && elems[0].ty == Ty::Text
                    && matches!(elems[1].ty, Ty::Report(_)) =>
            {
                Ok(LTy::new(
                    Ty::Report(
                        r_ts.union(ro_ts)
                            .union(&prog.lty_full_tags(el))
                            .union(lo_ts)
                            .union(pc),
                    ),
                    pc.clone(),
                ))
            }
            _ => err("reportAddTabs requires List((Text, Report))"),
        },
        _ => err("ill-typed ExtPrimOp"),
    }
}

pub(crate) fn check_ext_prim_op_map_list(
    pc: &TagSet,
    op: &ExtPrimOp,
    args: &[LTy],
    full_tags: impl Fn(&LTy) -> TagSet,
) -> Result<LTy, CheckError> {
    use ExtPrimOp::*;
    match (op, args) {
        (
            MapSize,
            [
                LTy {
                    ty: Ty::Map { .. },
                    tags,
                },
            ],
        ) => Ok(LTy::new(Ty::Int, tags.union(pc))),
        (
            MapHas | MapRemove,
            [
                map @ LTy {
                    ty: Ty::Map { key, .. },
                    tags,
                },
                query,
            ],
        ) if query.ty == key.ty && is_equatable_ty(&key.ty) => {
            let ty = if *op == MapHas {
                Ty::Bool
            } else {
                map.ty.clone()
            };
            Ok(LTy::new(
                ty,
                tags.union(&full_tags(key)).union(&query.tags).union(pc),
            ))
        }
        (
            MapKeys | MapValues | MapEntries,
            [
                LTy {
                    ty: Ty::Map { key, val },
                    tags,
                },
            ],
        ) => {
            let elem = match op {
                MapKeys => key.clone(),
                MapValues => val.clone(),
                _ => Box::new(LTy::public(Ty::Tuple(vec![*key.clone(), *val.clone()]))),
            };
            Ok(LTy::new(Ty::List(elem), tags.union(pc)))
        }
        (
            MapInsert,
            [
                LTy {
                    ty: Ty::Map { key, val },
                    tags,
                },
                query,
                value,
            ],
        ) if query.ty == key.ty && value.ty == val.ty && is_equatable_ty(&key.ty) => Ok(LTy::new(
            Ty::Map {
                key: Box::new(key.add_tags(&query.tags)),
                val: Box::new(val.add_tags(&value.tags)),
            },
            tags.union(&full_tags(key)).union(&query.tags).union(pc),
        )),
        (
            MapMerge,
            [
                LTy {
                    ty: Ty::Map { key, val },
                    tags,
                },
                LTy {
                    ty:
                        Ty::Map {
                            key: rhs_key,
                            val: rhs_val,
                        },
                    tags: rhs_tags,
                },
            ],
        ) if rhs_key.ty == key.ty && rhs_val.ty == val.ty && is_equatable_ty(&key.ty) => {
            Ok(LTy::new(
                Ty::Map {
                    key: Box::new(key.add_tags(&rhs_key.tags)),
                    val: Box::new(val.add_tags(&rhs_val.tags)),
                },
                tags.union(rhs_tags)
                    .union(&full_tags(key))
                    .union(&full_tags(rhs_key))
                    .union(pc),
            ))
        }
        (
            ListReverse,
            [
                list @ LTy {
                    ty: Ty::List(_),
                    tags,
                },
            ],
        ) => Ok(LTy::new(list.ty.clone(), tags.union(pc))),
        (
            ListSlice,
            [
                list @ LTy {
                    ty: Ty::List(_),
                    tags,
                },
                LTy {
                    ty: Ty::Int,
                    tags: start,
                },
                LTy {
                    ty: Ty::Int,
                    tags: len,
                },
            ],
        ) => Ok(LTy::new(
            list.ty.clone(),
            tags.union(start).union(len).union(pc),
        )),
        (
            ListSort,
            [
                list @ LTy {
                    ty: Ty::List(elem),
                    tags,
                },
            ],
        ) if is_ordered_scalar_ty(&elem.ty) => {
            Ok(LTy::new(list.ty.clone(), tags.union(&elem.tags).union(pc)))
        }
        _ => err("ill-typed Map/List primitive"),
    }
}

fn check_ext_prim_op(
    prog: &Program,
    pc: &TagSet,
    op: &ExtPrimOp,
    args: &[LTy],
) -> Result<LTy, CheckError> {
    match op {
        ExtPrimOp::ScalarStdlib(op) => {
            let (inputs, output) = op.signature();
            if !args.iter().map(|arg| &arg.ty).eq(inputs) {
                return err("ill-typed scalar standard library primitive");
            }
            let tags = args
                .iter()
                .fold(pc.clone(), |tags, arg| tags.union(&arg.tags));
            Ok(LTy::new(output, tags))
        }
        ExtPrimOp::MapSize
        | ExtPrimOp::MapHas
        | ExtPrimOp::MapKeys
        | ExtPrimOp::MapValues
        | ExtPrimOp::MapInsert
        | ExtPrimOp::MapRemove
        | ExtPrimOp::MapMerge
        | ExtPrimOp::MapEntries
        | ExtPrimOp::ListReverse
        | ExtPrimOp::ListSlice
        | ExtPrimOp::ListSort => {
            check_ext_prim_op_map_list(pc, op, args, |lty| prog.lty_full_tags(lty))
        }
        ExtPrimOp::MathSqrt
        | ExtPrimOp::MathPow
        | ExtPrimOp::MathExp
        | ExtPrimOp::MathLn
        | ExtPrimOp::MathLog10
        | ExtPrimOp::AddFloat
        | ExtPrimOp::SubFloat
        | ExtPrimOp::MulFloat
        | ExtPrimOp::DivFloat
        | ExtPrimOp::NegFloat
        | ExtPrimOp::AbsFloat
        | ExtPrimOp::AbsDecimal
        | ExtPrimOp::AbsInt
        | ExtPrimOp::RoundFloat
        | ExtPrimOp::RoundFloatEven
        | ExtPrimOp::RoundDecimal
        | ExtPrimOp::RoundDecimalEven
        | ExtPrimOp::CeilFloat
        | ExtPrimOp::FloorFloat
        | ExtPrimOp::TruncFloat
        | ExtPrimOp::CeilDecimal
        | ExtPrimOp::FloorDecimal
        | ExtPrimOp::TruncDecimal
        | ExtPrimOp::IntToFloat
        | ExtPrimOp::DecToFloat
        | ExtPrimOp::ClampInt
        | ExtPrimOp::ClampFloat
        | ExtPrimOp::ClampDecimal
        | ExtPrimOp::RoundToFloat
        | ExtPrimOp::RoundToFloatEven
        | ExtPrimOp::OptSubInt
        | ExtPrimOp::OptSubDec
        | ExtPrimOp::OptSubFloat
        | ExtPrimOp::ValToText
        | ExtPrimOp::LowerText
        | ExtPrimOp::UpperText
        | ExtPrimOp::TextLen
        | ExtPrimOp::SliceText
        | ExtPrimOp::StartsWithText
        | ExtPrimOp::EndsWithText
        | ExtPrimOp::RegexMatch
        | ExtPrimOp::RegexExtract
        | ExtPrimOp::RegexReplace
        | ExtPrimOp::JsonGet
        | ExtPrimOp::TryParseDate
        | ExtPrimOp::TryParseInt
        | ExtPrimOp::TryParseDecimal
        | ExtPrimOp::TryParseFloat => check_ext_prim_op_arith_and_text(prog, pc, op, args),
        ExtPrimOp::DateTruncUnit(_)
        | ExtPrimOp::DateTruncDuration
        | ExtPrimOp::MonthsBetween
        | ExtPrimOp::InTz
        | ExtPrimOp::DateInTz
        | ExtPrimOp::AddDays
        | ExtPrimOp::DaysBetween
        | ExtPrimOp::DateYear
        | ExtPrimOp::AtMidnightInTz
        | ExtPrimOp::MakeDuration
        | ExtPrimOp::InList
        | ExtPrimOp::IsVariant(_)
        | ExtPrimOp::ListFirst
        | ExtPrimOp::ListFirstBang
        | ExtPrimOp::TableEmpty
        | ExtPrimOp::TableFirstBang(_)
        | ExtPrimOp::TableRowsToList(_) => check_ext_prim_op_time_and_coll(prog, pc, op, args),
        ExtPrimOp::TableColSum(_)
        | ExtPrimOp::TableColMean(_)
        | ExtPrimOp::TableColStddev(_)
        | ExtPrimOp::TableBuildDynamic(_)
        | ExtPrimOp::TableCoerce(_)
        | ExtPrimOp::RecordField { .. }
        | ExtPrimOp::StatsWelchTTest(_)
        | ExtPrimOp::StatsCorrSpearman { .. }
        | ExtPrimOp::LinearModelPredict
        | ExtPrimOp::StatsChiSquareIndependence { .. }
        | ExtPrimOp::StatsChiSquareGof { .. }
        | ExtPrimOp::StatsOutliers { .. }
        | ExtPrimOp::TableProfileEx { .. }
        | ExtPrimOp::ChartMakeEx { .. }
        | ExtPrimOp::TableEq
        | ExtPrimOp::FormatCsv
        | ExtPrimOp::JsonEncode(_)
        | ExtPrimOp::ListJoin
        | ExtPrimOp::PromiseAll
        | ExtPrimOp::ReportAddHeading(_)
        | ExtPrimOp::ReportAddMarkdown
        | ExtPrimOp::ReportAddKpiRow
        | ExtPrimOp::ReportAddCallout(_)
        | ExtPrimOp::ReportAddProfile
        | ExtPrimOp::ReportAddTabs => check_ext_prim_op_stats_and_misc(prog, pc, op, args),
    }
}

// ---------------------------------------------------------------------------
// RowExpr Static Checker
// ---------------------------------------------------------------------------

pub fn check_row_expr(
    prog: &Program,
    env: &[(Ident, LTy)],
    cols: &[ColSpec],
    re: &RowExpr,
) -> Result<(ScalarTy, TagSet), CheckError> {
    let arc_env = ArcTyEnv::from_slice(env);
    check_row_expr_arc(prog, &arc_env, cols, re)
}

enum RowCheckTask<'a> {
    Eval(&'a RowExpr),
    FinishPrim(&'a PrimOp, usize),
    FinishIf,
    FinishCoalesce,
    FinishCallPure(&'a Ident, usize),
}

pub(crate) fn check_row_expr_arc(
    prog: &Program,
    env: &ArcTyEnv,
    cols: &[ColSpec],
    re: &RowExpr,
) -> Result<(ScalarTy, TagSet), CheckError> {
    let mut tasks = vec![RowCheckTask::Eval(re)];
    let mut vals: Vec<(ScalarTy, TagSet)> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            RowCheckTask::Eval(cur) => match cur {
                RowExpr::Lit(v) => {
                    let lty = check_literal(prog, &TagSet::empty(), v)?;
                    match lty.ty.to_scalar_ty() {
                        Some(s_ty) => {
                            if valid_scalar_ty(prog, &s_ty) {
                                vals.push((s_ty, TagSet::empty()));
                            } else {
                                return err("invalid scalar literal type in RowExpr");
                            }
                        }
                        None => return err("non-scalar literal in RowExpr"),
                    }
                }
                RowExpr::Col(name) => match cols.iter().find(|c| c.name == *name) {
                    Some(c) => vals.push((c.ty.clone(), c.tags.clone())),
                    None => return err(format!("missing column '{name}' in RowExpr")),
                },
                RowExpr::OuterVar(name) => match env.lookup(name) {
                    Some(lty) => match lty.ty.to_scalar_ty() {
                        Some(s_ty) => {
                            if valid_scalar_ty(prog, &s_ty) {
                                vals.push((s_ty, prog.lty_full_tags(lty)));
                            } else {
                                return err(format!(
                                    "outer variable '{name}' in RowExpr has invalid scalar type"
                                ));
                            }
                        }
                        None => {
                            return err(format!(
                                "outer variable '{name}' in RowExpr is not a scalar type"
                            ));
                        }
                    },
                    None => return err(format!("unbound outer variable '{name}' in RowExpr")),
                },
                RowExpr::ConstRef(name) => match prog.find_const(name) {
                    Some(c_decl) => match c_decl.lty.ty.to_scalar_ty() {
                        Some(s_ty) => {
                            if valid_scalar_ty(prog, &s_ty) {
                                vals.push((s_ty, prog.lty_full_tags(&c_decl.lty)));
                            } else {
                                return err(format!("constant '{name}' has invalid scalar type"));
                            }
                        }
                        None => return err(format!("constant '{name}' is not scalar")),
                    },
                    None => return err(format!("unknown constant '{name}'")),
                },
                RowExpr::Prim { op, args } => {
                    tasks.push(RowCheckTask::FinishPrim(op, args.len()));
                    for a in args.iter().rev() {
                        tasks.push(RowCheckTask::Eval(a));
                    }
                }
                RowExpr::IfE {
                    cond,
                    then_br,
                    else_br,
                } => {
                    tasks.push(RowCheckTask::FinishIf);
                    tasks.push(RowCheckTask::Eval(else_br));
                    tasks.push(RowCheckTask::Eval(then_br));
                    tasks.push(RowCheckTask::Eval(cond));
                }
                RowExpr::Coalesce {
                    opt_expr,
                    default_expr,
                } => {
                    tasks.push(RowCheckTask::FinishCoalesce);
                    tasks.push(RowCheckTask::Eval(default_expr));
                    tasks.push(RowCheckTask::Eval(opt_expr));
                }
                RowExpr::CallPure { fn_name, args } => {
                    tasks.push(RowCheckTask::FinishCallPure(fn_name, args.len()));
                    for a in args.iter().rev() {
                        tasks.push(RowCheckTask::Eval(a));
                    }
                }
            },
            RowCheckTask::FinishPrim(op, n) => {
                let arg_pairs = vals.split_off(vals.len() - n);
                let arg_ltys: Vec<LTy> = arg_pairs
                    .into_iter()
                    .map(|(s_ty, ts)| LTy::new(s_ty.to_ty(), ts))
                    .collect();
                let res_lty = check_prim_op(prog, &TagSet::empty(), op, &arg_ltys)?;
                match res_lty.ty.to_scalar_ty() {
                    Some(s_ty) => {
                        if valid_scalar_ty(prog, &s_ty) {
                            vals.push((s_ty, prog.lty_full_tags(&res_lty)));
                        } else {
                            return err(
                                "PrimOp in RowExpr produced nested Option or invalid scalar type",
                            );
                        }
                    }
                    None => return err("PrimOp in RowExpr did not produce a scalar column type"),
                }
            }
            RowCheckTask::FinishIf => {
                let (Some((e_ty, e_tags)), Some((t_ty, t_tags)), Some((c_ty, c_tags))) =
                    (vals.pop(), vals.pop(), vals.pop())
                else {
                    unreachable!("stack balanced");
                };
                if c_ty == ScalarTy::Bool && t_ty == e_ty {
                    vals.push((t_ty, c_tags.union(&t_tags).union(&e_tags)));
                } else {
                    return err("RowExpr ifE requires Bool condition and matching branch types");
                }
            }
            RowCheckTask::FinishCoalesce => {
                let (Some((d_ty, d_tags)), Some((o_ty, o_tags))) = (vals.pop(), vals.pop()) else {
                    unreachable!("stack balanced");
                };
                match &o_ty {
                    ScalarTy::Option(inner) => {
                        if **inner == d_ty {
                            vals.push((d_ty, o_tags.union(&d_tags)));
                        } else {
                            return err("RowExpr coalesce type mismatch");
                        }
                    }
                    _ => return err("RowExpr coalesce requires Option left operand"),
                }
            }
            RowCheckTask::FinishCallPure(fn_name, n) => {
                let arg_pairs = vals.split_off(vals.len() - n);
                match prog.find_fun(fn_name) {
                    Some(f_decl) => {
                        if !f_decl.is_pure || f_decl.kind.is_spec() {
                            return err(format!(
                                "function '{fn_name}' called in RowExpr must be a pure non-spec function"
                            ));
                        }
                        if f_decl.params.len() != arg_pairs.len() {
                            return err(format!("arity mismatch in RowExpr call to '{fn_name}'"));
                        }
                        let args_ok =
                            arg_pairs
                                .iter()
                                .zip(&f_decl.params)
                                .all(|((s_ty, _), (_, p_lty))| {
                                    s_ty.to_ty() == p_lty.ty && p_lty.tags.is_empty()
                                });
                        if !f_decl.pc.is_empty() || !args_ok {
                            return err(format!(
                                "pure function '{fn_name}' in RowExpr must have public signature"
                            ));
                        }
                        match f_decl.ret.ty.to_scalar_ty() {
                            Some(ret_sty) => {
                                if valid_scalar_ty(prog, &ret_sty) {
                                    let arg_union =
                                        TagSet::union_list(arg_pairs.iter().map(|(_, ts)| ts));
                                    vals.push((
                                        ret_sty,
                                        prog.lty_full_tags(&f_decl.ret).union(&arg_union),
                                    ));
                                } else {
                                    return err(format!(
                                        "pure function '{fn_name}' returns invalid scalar type"
                                    ));
                                }
                            }
                            None => {
                                return err(format!(
                                    "pure function '{fn_name}' does not return a scalar type"
                                ));
                            }
                        }
                    }
                    None => return err(format!("unknown function '{fn_name}' in RowExpr")),
                }
            }
        }
    }
    match vals.pop() {
        Some(res) => Ok(res),
        None => unreachable!("check_row_expr_arc always produces one result"),
    }
}

// ---------------------------------------------------------------------------
// Host Capability Operations & `dana.policy` Enforcement
// ---------------------------------------------------------------------------

#[must_use]
pub fn quarantine_bad_row_table_ty(s: &TableTy) -> TableTy {
    let val_tags = s.all_col_tags();
    let line_tags = s.row_tags.union(&val_tags);
    TableTy {
        cols: vec![
            ColSpec {
                name: "line".to_string(),
                ty: ScalarTy::Int,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
            ColSpec {
                name: "column".to_string(),
                ty: ScalarTy::Text,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
            ColSpec {
                name: "error_kind".to_string(),
                ty: ScalarTy::Text,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
            ColSpec {
                name: "raw_value".to_string(),
                ty: ScalarTy::Text,
                tags: val_tags,
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
            ColSpec {
                name: "raw_line".to_string(),
                ty: ScalarTy::Text,
                tags: line_tags,
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
        ],
        row_tags: s.row_tags.clone(),
        order_tags: s.order_tags.clone(),
        grouped_by: None,
        summarized: false,
        distinct_by: None,
    }
}

#[must_use]
pub fn is_safe_relative_path(path: &str) -> bool {
    !path.is_empty()
        && !path.starts_with('/')
        && !path.contains('\\')
        && !path.split('/').any(|seg| seg == "..")
}

pub(crate) fn is_plain_sqlite_path(path: &str) -> bool {
    is_safe_relative_path(path) && !path.trim().is_empty() && !path.contains(['\0', ':', '?'])
}

#[must_use]
pub fn join_confined_path(root: &str, rel_path: &str) -> String {
    if root.is_empty() {
        rel_path.to_string()
    } else if root.ends_with('/') {
        format!("{root}{rel_path}")
    } else {
        format!("{root}/{rel_path}")
    }
}

#[must_use]
pub fn path_matches_export_prefix(policy_root: &str, req_root: &str) -> bool {
    is_safe_relative_path(req_root)
        && (req_root == policy_root
            || (policy_root.ends_with('/') && req_root.starts_with(policy_root))
            || (!policy_root.ends_with('/') && req_root.starts_with(&format!("{policy_root}/"))))
}

pub fn policy_allows_export(p: &Policy, root: &str, allows: &TagSet) -> bool {
    if p.forbid_write_files {
        return false;
    }
    is_safe_relative_path(root)
        && ((allows.is_empty() && p.allow_export.is_empty())
            || p.allow_export.iter().any(|(r, pol_tags)| {
                path_matches_export_prefix(r, root) && allows.is_subset(pol_tags)
            }))
}

fn policy_allows_https(p: &Policy, host: &str, allows: &TagSet) -> bool {
    if p.forbid_https {
        return false;
    }
    (allows.is_empty() && p.allow_https.is_empty())
        || p.allow_https
            .iter()
            .any(|(h, pol_tags)| h == host && allows.is_subset(pol_tags))
}

pub fn policy_allows_local_http(p: &Policy, target: &LocalHttpTarget, allows: &TagSet) -> bool {
    if p.forbid_local_http {
        return false;
    }
    let key = target.policy_key();
    (allows.is_empty() && p.allow_local_http.is_empty())
        || p.allow_local_http
            .iter()
            .any(|(t, pol_tags)| t.eq_ignore_ascii_case(key) && allows.is_subset(pol_tags))
}

fn policy_allows_local_socket(p: &Policy, target: &LocalSocketTarget, allows: &TagSet) -> bool {
    if p.forbid_local_socket {
        return false;
    }
    let key = target.policy_key();
    (allows.is_empty() && p.allow_local_socket.is_empty())
        || p.allow_local_socket
            .iter()
            .any(|(t, pol_tags)| t == key && allows.is_subset(pol_tags))
}

fn policy_allows_write(p: &Policy, db: &str, tbl: &str, allows: &TagSet) -> bool {
    (allows.is_empty() && p.allow_write.is_empty())
        || p.allow_write
            .iter()
            .any(|r| r.db == db && r.table == tbl && allows.is_subset(&r.tags))
}

#[derive(Clone, Copy)]
pub(crate) enum S3Operation {
    List,
    ReadParquet,
}

pub(crate) fn s3_policy_allows(
    policy: Option<&Policy>,
    target: &str,
    allows: &TagSet,
    op: S3Operation,
) -> bool {
    policy.is_some_and(|p| {
        let rules = match op {
            S3Operation::List => &p.allow_s3_list,
            S3Operation::ReadParquet => &p.allow_s3_read,
        };
        s3_rules_allow(rules, target, allows)
    })
}

fn s3_rules_allow(rules: &[(String, TagSet)], target: &str, allows: &TagSet) -> bool {
    rules
        .iter()
        .any(|(root, tags)| target.starts_with(root) && allows.is_subset(tags))
}

pub fn check_cap_against_policy(pol: Option<&Policy>, ty: &Ty) -> Result<(), CheckError> {
    if let Ty::S3Allow { target, allows } = ty {
        if pol.is_some_and(|p| {
            s3_rules_allow(&p.allow_s3_list, target, allows)
                || s3_rules_allow(&p.allow_s3_read, target, allows)
        }) {
            return Ok(());
        }
        return err("S3Allow capability exceeds dana.policy");
    }
    let Some(p) = pol else {
        return Ok(());
    };
    match ty {
        Ty::Declassify(_) => {
            if p.forbid_manual_declassify {
                err("dana.policy forbids manual Declassify capabilities")
            } else {
                Ok(())
            }
        }
        Ty::RawReadDB(_) => {
            if p.forbid_raw_sql {
                err("dana.policy forbids RawReadDB capabilities (`forbid raw_sql`)")
            } else {
                Ok(())
            }
        }
        Ty::Secret(_) => {
            if p.forbid_secret {
                err("dana.policy forbids Secret capabilities (`forbid secret`)")
            } else {
                Ok(())
            }
        }
        Ty::Console(allows) => {
            if allows.is_empty() || allows.is_subset(&p.allow_console) {
                Ok(())
            } else {
                err("Console capability exceeds dana.policy allowConsole")
            }
        }
        Ty::WriteFiles { root, allows } => {
            if policy_allows_export(p, root, allows) {
                Ok(())
            } else {
                err(format!(
                    "WriteFiles(\"{root}\") capability exceeds dana.policy"
                ))
            }
        }
        Ty::HttpsAllow { host, allows } => {
            if policy_allows_https(p, host, allows) {
                Ok(())
            } else {
                err(format!(
                    "HttpsAllow(\"{host}\") capability exceeds dana.policy"
                ))
            }
        }
        Ty::LocalHttpAllow { target, allows } => {
            if policy_allows_local_http(p, target, allows) {
                Ok(())
            } else {
                err(format!(
                    "LocalHttpAllow({}) capability exceeds dana.policy",
                    target.display_label()
                ))
            }
        }
        Ty::LocalSocketAllow { target, allows } => {
            if policy_allows_local_socket(p, target, allows) {
                Ok(())
            } else {
                err(format!(
                    "LocalSocketAllow({}) capability exceeds dana.policy",
                    target.display_label()
                ))
            }
        }
        Ty::WriteTable {
            db,
            table_name,
            allows,
            ..
        } => {
            if policy_allows_write(p, db, table_name, allows) {
                Ok(())
            } else {
                err(format!(
                    "WriteTable({db}.{table_name}) capability exceeds dana.policy"
                ))
            }
        }
        _ => Ok(()),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HostCheckMode {
    Enforce,
    LoweringShape,
}

fn check_cap_against_policy_in_mode(
    mode: HostCheckMode,
    policy: Option<&Policy>,
    cap_ty: &Ty,
) -> Result<(), CheckError> {
    if mode == HostCheckMode::LoweringShape {
        Ok(())
    } else {
        check_cap_against_policy(policy, cap_ty)
    }
}

const fn check_in_spec_in_mode(mode: HostCheckMode, in_spec: bool) -> bool {
    in_spec || matches!(mode, HostCheckMode::LoweringShape)
}

fn tags_allowed_in_mode(mode: HostCheckMode, tags: &TagSet, allows: &TagSet) -> bool {
    mode == HostCheckMode::LoweringShape || tags.is_subset(allows)
}

fn check_write_table_cols_in_mode(
    mode: HostCheckMode,
    src_cols: &[ColSpec],
    dest_cols: &[ColSpec],
    eff_row_tags: &TagSet,
    dest_row_tags: &TagSet,
) -> bool {
    if mode == HostCheckMode::Enforce
        && !dest_cols
            .iter()
            .all(|dc| eff_row_tags.is_subset(&dest_row_tags.union(&dc.tags)))
    {
        return false;
    }
    if src_cols.len() != dest_cols.len() {
        return false;
    }
    src_cols.iter().zip(dest_cols).all(|(sc, dc)| {
        sc.name == dc.name
            && sc.ty == dc.ty
            && (mode == HostCheckMode::LoweringShape || sc.tags.is_subset(&dc.tags))
    })
}

pub fn check_host_op(
    prog: &Program,
    pc: &TagSet,
    in_spec: bool,
    op: &HostOp,
    args: &[LTy],
) -> Result<LTy, CheckError> {
    check_interpreting_args(prog, pc, op, args)?;
    check_host_op_with_mode(prog, pc, in_spec, op, args, HostCheckMode::Enforce)
}

pub(crate) fn infer_host_op_lty_for_lowering(
    prog: &Program,
    pc: &TagSet,
    in_spec: bool,
    op: &HostOp,
    args: &[LTy],
) -> Result<LTy, CheckError> {
    check_host_op_with_mode(prog, pc, in_spec, op, args, HostCheckMode::LoweringShape)
}

fn check_interpreting_args(
    prog: &Program,
    pc: &TagSet,
    op: &HostOp,
    args: &[LTy],
) -> Result<(), CheckError> {
    if matches!(op, HostOp::DeclassifyApprove(tags) if tags.contains("untrusted"))
        || args.first().is_some_and(|arg| {
            matches!(&arg.ty,
            Ty::Console(tags) | Ty::Declassify(tags) if tags.contains("untrusted"))
        })
    {
        return Err(CheckError {
            kind: CheckErrorKind::Untrusted,
            ..CheckError::new("the capability cannot allow or clear [untrusted]")
        });
    }
    fn sheet_names_untrusted(prog: &Program, payload: &LTy) -> bool {
        let key = match &payload.ty {
            Ty::Map { key, .. } => Some(key.as_ref()),
            Ty::Tuple(parts) => {
                return payload.tags.contains("untrusted")
                    || parts.iter().step_by(2).any(|part| match &part.ty {
                        Ty::Map { .. } => sheet_names_untrusted(prog, part),
                        _ => prog.lty_full_tags(part).contains("untrusted"),
                    });
            }
            _ => None,
        };
        key.is_some_and(|k| {
            payload.tags.contains("untrusted") || prog.lty_full_tags(k).contains("untrusted")
        })
    }
    use ExtHostOp as Ext;
    let (path, header) = match op {
        HostOp::ReadCsv(_)
        | HostOp::ReadParquet(_)
        | HostOp::ReadArrow(_)
        | HostOp::WriteFile
        | HostOp::WriteReportHtml
        | HostOp::WriteParquet
        | HostOp::WriteArrow
        | HostOp::WriteXlsx
        | HostOp::HttpsGetJson => (true, None),
        HostOp::Ext(op) => match op.as_ref() {
            Ext::ReadXlsx { .. } => (true, Some(2)),
            Ext::HttpsGetJsonEx
            | Ext::LocalHttpGetJson
            | Ext::LocalHttpDeleteJson
            | Ext::LocalSocketGetJson
            | Ext::LocalSocketDeleteJson => (true, Some(2)),
            Ext::HttpsPostJson
            | Ext::HttpsPutJson
            | Ext::LocalHttpPostJson
            | Ext::LocalHttpPutJson
            | Ext::LocalSocketPostJson
            | Ext::LocalSocketPutJson => (true, Some(3)),
            Ext::WritePrivate(_)
            | Ext::OpenSqlite
            | Ext::ReadJsonl(_)
            | Ext::ReadCsvEx { .. }
            | Ext::ReadParquetVerified(_)
            | Ext::WriteCsv
            | Ext::WriteJsonl
            | Ext::WriteReportMarkdown
            | Ext::WriteChartSvg
            | Ext::S3List
            | Ext::S3ReadParquet(_) => (true, None),
            _ => (false, None),
        },
        _ => (false, None),
    };
    if matches!(op, HostOp::Ext(op) if **op == ExtHostOp::WritePrivate(WritePrivateTarget::WriteXlsx))
        && args
            .get(2)
            .is_some_and(|payload| sheet_names_untrusted(prog, payload))
    {
        return Err(CheckError {
            kind: CheckErrorKind::Untrusted,
            ..CheckError::new("[untrusted] values cannot be used as sheet names")
        });
    }
    for index in (path.then_some(1)).into_iter().chain(header) {
        if let Some(arg) = args.get(index)
            && (pc.contains("untrusted") || prog.lty_full_tags(arg).contains("untrusted"))
        {
            return Err(CheckError {
                kind: CheckErrorKind::Untrusted,
                ..CheckError::new(
                    "[untrusted] values cannot be used as paths, sheet names, URLs, or headers",
                )
            });
        }
    }
    Ok(())
}

fn check_untrusted_csv(table: Option<&LTy>, sanitized: bool) -> Result<(), CheckError> {
    if !sanitized
        && let Some(LTy {
            ty: Ty::Table(table),
            tags,
        }) = table
        && crate::core::syntax::untrusted_text_columns(table, tags)
    {
        return Err(CheckError {
            kind: CheckErrorKind::Untrusted,
            ..CheckError::new("CSV output contains [untrusted] text; pass sanitize_formulas: true")
        });
    }
    Ok(())
}

fn check_host_op_with_mode(
    prog: &Program,
    pc: &TagSet,
    in_spec: bool,
    op: &HostOp,
    args: &[LTy],
    mode: HostCheckMode,
) -> Result<LTy, CheckError> {
    match (op, args) {
        (
            HostOp::ArgsGet,
            [
                LTy {
                    ty: Ty::Args,
                    tags: cap_ts,
                },
            ],
        ) => Ok(LTy::new(
            Ty::List(Box::new(LTy::public(Ty::Text))),
            cap_ts.union(pc),
        )),
        (
            HostOp::ClockNow,
            [
                LTy {
                    ty: Ty::Clock,
                    tags: cap_ts,
                },
            ],
        ) => Ok(LTy::new(Ty::Timestamp, cap_ts.union(pc))),
        (
            HostOp::ConsolePrint | HostOp::ConsoleError,
            [
                LTy {
                    ty: Ty::Console(allows),
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: m_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::Console(allows.clone()),
            )?;
            let eff = pc.union(cap_ts).union(m_ts);
            if tags_allowed_in_mode(mode, &eff, allows) {
                Ok(LTy::new(Ty::Unit, pc.clone()))
            } else {
                flow_err("Console sink unauthorized for value or pc sensitivity tags")
            }
        }
        (
            HostOp::ConsolePrintTable,
            [
                LTy {
                    ty: Ty::Console(allows),
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Table(tt),
                    tags: t_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::Console(allows.clone()),
            )?;
            let eff = pc
                .union(cap_ts)
                .union(t_ts)
                .union(&tt.full_tags(&prog.datas));
            if tags_allowed_in_mode(mode, &eff, allows) {
                Ok(LTy::new(Ty::Unit, pc.clone()))
            } else {
                table_sink_err(
                    &tt.all_col_tags(),
                    allows,
                    "Console.printTable unauthorized for table sensitivity tags",
                )
            }
        }
        (
            HostOp::ReadCsv(schema_name),
            [
                LTy {
                    ty: Ty::ReadFiles,
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: path_ts,
                },
            ],
        ) => match prog.find_schema(schema_name) {
            Some(s_decl) => {
                let ctx_ts = pc.union(cap_ts).union(path_ts);
                let good_tt = TableTy {
                    row_tags: s_decl.schema.row_tags.union(&ctx_ts),
                    order_tags: s_decl.schema.order_tags.union(&ctx_ts),
                    ..s_decl.schema.clone()
                };
                let base_bad = quarantine_bad_row_table_ty(&s_decl.schema);
                let bad_tt = TableTy {
                    row_tags: base_bad.row_tags.union(&ctx_ts),
                    order_tags: base_bad.order_tags.union(&ctx_ts),
                    ..base_bad
                };
                let tup_ty = Ty::Tuple(vec![
                    LTy::public(Ty::Table(good_tt)),
                    LTy::public(Ty::Table(bad_tt)),
                ]);
                Ok(LTy::new(
                    Ty::Result {
                        ok_ty: Box::new(tup_ty),
                        err_ty: Box::new(Ty::Text),
                    },
                    ctx_ts,
                ))
            }
            None => err(format!("unknown schema '{schema_name}' in readCsv")),
        },
        (
            HostOp::WriteFile,
            [
                LTy {
                    ty: Ty::WriteFiles { root, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: p_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: c_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::WriteFiles {
                    root: root.clone(),
                    allows: allows.clone(),
                },
            )?;
            let ctx_ts = pc.union(cap_ts).union(p_ts);
            let eff = ctx_ts.union(c_ts);
            if tags_allowed_in_mode(mode, &eff, allows) {
                Ok(LTy::new(
                    Ty::Result {
                        ok_ty: Box::new(Ty::Unit),
                        err_ty: Box::new(Ty::Text),
                    },
                    ctx_ts,
                ))
            } else {
                flow_err(format!(
                    "WriteFiles(\"{root}\") unauthorized for sensitivity tags"
                ))
            }
        }
        (
            HostOp::WriteReportHtml,
            [
                LTy {
                    ty: Ty::WriteFiles { root, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: p_ts,
                },
                LTy {
                    ty: Ty::Report(r_ts),
                    tags: ro_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::WriteFiles {
                    root: root.clone(),
                    allows: allows.clone(),
                },
            )?;
            let ctx_ts = pc.union(cap_ts).union(p_ts);
            let eff = ctx_ts.union(r_ts).union(ro_ts);
            if tags_allowed_in_mode(mode, &eff, allows) {
                Ok(LTy::new(
                    Ty::Result {
                        ok_ty: Box::new(Ty::Unit),
                        err_ty: Box::new(Ty::Text),
                    },
                    ctx_ts,
                ))
            } else {
                flow_err(format!(
                    "WriteFiles(\"{root}\") unauthorized for Report sensitivity tags"
                ))
            }
        }
        (
            HostOp::WriteTable,
            [
                LTy {
                    ty:
                        cap_ty @ Ty::WriteTable {
                            db,
                            table_name: tbl,
                            dest_cols,
                            dest_row_tags,
                            allows,
                        },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Table(src_tt),
                    tags: src_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(mode, prog.policy.as_ref(), cap_ty)?;
            let eff_row = pc
                .union(cap_ts)
                .union(src_ts)
                .union(&src_tt.row_tags.union(&src_tt.order_tags));
            let col_full = TagSet::union_owned(src_tt.cols.iter().map(|c| prog.col_full_tags(c)));
            let eff_all = eff_row.union(&col_full);
            if !tags_allowed_in_mode(mode, &eff_all, allows) {
                table_sink_err(
                    &src_tt.all_col_tags(),
                    allows,
                    format!(
                        "WriteTable({db}.{tbl}) allows set does not cover source sensitivity tags"
                    ),
                )
            } else if !check_write_table_cols_in_mode(
                mode,
                &src_tt.cols,
                dest_cols,
                &eff_row,
                dest_row_tags,
            ) {
                err(format!(
                    "WriteTable({db}.{tbl}) column-by-column schema or tag mismatch"
                ))
            } else {
                Ok(LTy::new(
                    Ty::Result {
                        ok_ty: Box::new(Ty::Int),
                        err_ty: Box::new(Ty::Text),
                    },
                    eff_row,
                ))
            }
        }
        (
            HostOp::DeclassifyApprove(clear_tags),
            [
                LTy {
                    ty: Ty::Declassify(allows),
                    tags: cap_ts,
                },
                val_lty,
                LTy {
                    ty: Ty::Text,
                    tags: reason_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::Declassify(allows.clone()),
            )?;
            if !valid_tag_set(prog, clear_tags) {
                err("invalid tag in declassifyApprove")
            } else if !tags_allowed_in_mode(mode, clear_tags, allows) {
                err("declassifyApprove clearTags exceeds Declassify capability allows")
            } else if mode == HostCheckMode::Enforce && !reason_ts.is_empty() {
                err("declassifyApprove audit reason must be public")
            } else if has_cap_or_fn_ty(&val_lty.ty) {
                err("declassifyApprove cannot operate on closures or capabilities")
            } else {
                let base_tags = val_lty.tags.union(cap_ts).union(pc);
                let out_ty = strip_tags_from_ty(clear_tags, &val_lty.ty);
                Ok(LTy::new(out_ty, base_tags.diff(clear_tags).union(pc)))
            }
        }
        (
            HostOp::RawSqlQuery {
                db: req_db,
                out_schema,
            },
            [
                LTy {
                    ty: Ty::RawReadDB(cap_db),
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: sql_ts,
                },
            ],
        ) => {
            if req_db == cap_db
                && valid_table_ty(prog, out_schema)
                && (mode == HostCheckMode::LoweringShape || sql_ts.is_empty())
            {
                let ctx_ts = cap_ts.union(pc);
                let out_tt = TableTy {
                    row_tags: out_schema.row_tags.union(&ctx_ts),
                    order_tags: out_schema.order_tags.union(&ctx_ts),
                    ..out_schema.clone()
                };
                Ok(LTy::new(
                    Ty::Result {
                        ok_ty: Box::new(Ty::Table(out_tt)),
                        err_ty: Box::new(Ty::Text),
                    },
                    ctx_ts,
                ))
            } else {
                err("rawSqlQuery DB mismatch, invalid schema, or non-public SQL string")
            }
        }
        (
            HostOp::HttpsGetJson,
            [
                LTy {
                    ty: Ty::HttpsAllow { host, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: url_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::HttpsAllow {
                    host: host.clone(),
                    allows: allows.clone(),
                },
            )?;
            let eff = pc.union(cap_ts).union(url_ts);
            if tags_allowed_in_mode(mode, &eff, allows) {
                Ok(LTy::new(
                    Ty::Result {
                        ok_ty: Box::new(Ty::Text),
                        err_ty: Box::new(Ty::Text),
                    },
                    eff,
                ))
            } else {
                flow_err(format!(
                    "HttpsAllow(\"{host}\") unauthorized for URL/pc sensitivity tags"
                ))
            }
        }
        (
            HostOp::ReadParquet(out_schema) | HostOp::ReadArrow(out_schema),
            [
                LTy {
                    ty: Ty::ReadFiles,
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: path_ts,
                },
            ],
        ) => {
            if valid_table_ty(prog, out_schema) {
                let ctx_ts = pc.union(cap_ts).union(path_ts);
                let out_tt = TableTy {
                    row_tags: out_schema.row_tags.union(&ctx_ts),
                    order_tags: out_schema.order_tags.union(&ctx_ts),
                    ..out_schema.clone()
                };
                Ok(LTy::new(
                    Ty::Result {
                        ok_ty: Box::new(Ty::Table(out_tt)),
                        err_ty: Box::new(Ty::Text),
                    },
                    ctx_ts,
                ))
            } else {
                err(if matches!(op, HostOp::ReadArrow(_)) {
                    "invalid schema in readArrow"
                } else {
                    "invalid schema in readParquet"
                })
            }
        }
        (
            HostOp::WriteParquet | HostOp::WriteArrow | HostOp::WriteXlsx,
            [
                LTy {
                    ty: Ty::WriteFiles { root, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: p_ts,
                },
                LTy {
                    ty: Ty::Table(src_tt),
                    tags: src_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::WriteFiles {
                    root: root.clone(),
                    allows: allows.clone(),
                },
            )?;
            let ctx_ts = pc.union(cap_ts).union(p_ts);
            let eff = ctx_ts.union(src_ts).union(&src_tt.full_tags(&prog.datas));
            if tags_allowed_in_mode(mode, &eff, allows) {
                Ok(LTy::new(
                    Ty::Result {
                        ok_ty: Box::new(Ty::Unit),
                        err_ty: Box::new(Ty::Text),
                    },
                    ctx_ts,
                ))
            } else {
                table_sink_err(
                    &src_tt.all_col_tags(),
                    allows,
                    format!("WriteFiles(\"{root}\") unauthorized for Parquet/XLSX table tags"),
                )
            }
        }
        (HostOp::FakeConsole(allows), []) => {
            if check_in_spec_in_mode(mode, in_spec) && valid_tag_set(prog, allows) {
                Ok(LTy::new(Ty::Console(allows.clone()), pc.clone()))
            } else {
                err("fakeConsole is only permitted in spec functions (test/example/promise)")
            }
        }
        (HostOp::FakeFiles(allows), []) => {
            if check_in_spec_in_mode(mode, in_spec) && valid_tag_set(prog, allows) {
                Ok(LTy::new(
                    Ty::WriteFiles {
                        root: "mem://".to_string(),
                        allows: allows.clone(),
                    },
                    pc.clone(),
                ))
            } else {
                err("fakeFiles is only permitted in spec functions")
            }
        }
        (HostOp::FakeDB(db), []) => {
            if check_in_spec_in_mode(mode, in_spec) {
                Ok(LTy::new(Ty::ReadDB(db.clone()), pc.clone()))
            } else {
                err("fakeDB is only permitted in spec functions")
            }
        }
        (HostOp::FakeHttps { host, allows }, []) => {
            if check_in_spec_in_mode(mode, in_spec) && valid_tag_set(prog, allows) {
                Ok(LTy::new(
                    Ty::HttpsAllow {
                        host: host.clone(),
                        allows: allows.clone(),
                    },
                    pc.clone(),
                ))
            } else {
                err("fakeHttps is only permitted in spec functions")
            }
        }
        (
            HostOp::FakeSecret(name),
            [
                LTy {
                    ty: Ty::Text,
                    tags: val_ts,
                },
            ],
        ) => {
            if check_in_spec_in_mode(mode, in_spec)
                && (mode == HostCheckMode::LoweringShape || val_ts.is_empty())
            {
                Ok(LTy::new(
                    Ty::Secret(name.clone()),
                    pc.union(&TagSet::singleton("secret")),
                ))
            } else {
                err("fakeSecret is only permitted in spec functions with public fixture text")
            }
        }
        (HostOp::Ext(ext_op), _) => {
            check_ext_host_op_with_mode(prog, pc, in_spec, ext_op, args, mode)
        }
        _ => err("ill-typed HostOp"),
    }
}

fn check_ext_host_op_write_private(
    prog: &Program,
    pc: &TagSet,
    tg: WritePrivateTarget,
    args: &[LTy],
    mode: HostCheckMode,
) -> Result<LTy, CheckError> {
    let ok_unit_res = |eff| {
        Ok(LTy::new(
            Ty::Result {
                ok_ty: Box::new(Ty::Unit),
                err_ty: Box::new(Ty::Text),
            },
            eff,
        ))
    };
    match (tg, args) {
        (
            WritePrivateTarget::WriteFile,
            [
                LTy {
                    ty: Ty::WriteFiles { root, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: p_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: c_ts,
                },
                LTy {
                    ty: Ty::Bool,
                    tags: priv_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::WriteFiles {
                    root: root.clone(),
                    allows: allows.clone(),
                },
            )?;
            let ctx_ts = pc.union(cap_ts).union(p_ts).union(priv_ts);
            let eff = ctx_ts.union(c_ts);
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_unit_res(ctx_ts)
            } else {
                flow_err(format!(
                    "WriteFiles(\"{root}\") unauthorized for sensitivity tags"
                ))
            }
        }
        (
            WritePrivateTarget::WriteReportHtml,
            [
                LTy {
                    ty: Ty::WriteFiles { root, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: p_ts,
                },
                LTy {
                    ty: Ty::Report(r_ts),
                    tags: ro_ts,
                },
                LTy {
                    ty: Ty::Bool,
                    tags: priv_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::WriteFiles {
                    root: root.clone(),
                    allows: allows.clone(),
                },
            )?;
            let ctx_ts = pc.union(cap_ts).union(p_ts).union(priv_ts);
            let eff = ctx_ts.union(r_ts).union(ro_ts);
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_unit_res(ctx_ts)
            } else {
                flow_err(format!(
                    "WriteFiles(\"{root}\") unauthorized for Report sensitivity tags"
                ))
            }
        }
        (
            format @ (WritePrivateTarget::WriteParquet | WritePrivateTarget::WriteArrow),
            [
                LTy {
                    ty: Ty::WriteFiles { root, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: p_ts,
                },
                LTy {
                    ty: Ty::Table(src_tt),
                    tags: src_ts,
                },
                LTy {
                    ty: Ty::Bool,
                    tags: priv_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::WriteFiles {
                    root: root.clone(),
                    allows: allows.clone(),
                },
            )?;
            let ctx_ts = pc.union(cap_ts).union(p_ts).union(priv_ts);
            let eff = ctx_ts.union(src_ts).union(&src_tt.full_tags(&prog.datas));
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_unit_res(ctx_ts)
            } else {
                table_sink_err(
                    &src_tt.all_col_tags(),
                    allows,
                    format!(
                        "WriteFiles(\"{root}\") unauthorized for {} table tags",
                        if format == WritePrivateTarget::WriteArrow {
                            "Arrow"
                        } else {
                            "Parquet"
                        }
                    ),
                )
            }
        }
        (
            WritePrivateTarget::WriteXlsx,
            [
                LTy {
                    ty: Ty::WriteFiles { root, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: p_ts,
                },
                LTy {
                    ty: Ty::Table(src_tt),
                    tags: src_ts,
                },
                priv_lty,
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::WriteFiles {
                    root: root.clone(),
                    allows: allows.clone(),
                },
            )?;
            if has_cap_or_fn_ty(&priv_lty.ty) {
                return err("write option/private flag cannot be a capability or function");
            }
            let ctx_ts = pc
                .union(cap_ts)
                .union(p_ts)
                .union(&prog.lty_full_tags(priv_lty));
            let eff = ctx_ts.union(src_ts).union(&src_tt.full_tags(&prog.datas));
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_unit_res(ctx_ts)
            } else {
                table_sink_err(
                    &src_tt.all_col_tags(),
                    allows,
                    format!("WriteFiles(\"{root}\") unauthorized for XLSX table tags"),
                )
            }
        }
        (
            WritePrivateTarget::WriteXlsx,
            [
                LTy {
                    ty: Ty::WriteFiles { root, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: p_ts,
                },
                LTy {
                    ty: Ty::Tuple(sheets),
                    tags: src_ts,
                },
                priv_lty,
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::WriteFiles {
                    root: root.clone(),
                    allows: allows.clone(),
                },
            )?;
            let tup_ty = Ty::Tuple(sheets.clone());
            if has_cap_or_fn_ty(&tup_ty) || has_cap_or_fn_ty(&priv_lty.ty) {
                return err("write sheets/private flag cannot contain a capability or function");
            }
            let sheets_lty = LTy::public(tup_ty);
            let ctx_ts = pc
                .union(cap_ts)
                .union(p_ts)
                .union(&prog.lty_full_tags(priv_lty));
            let eff = ctx_ts.union(src_ts).union(&prog.lty_full_tags(&sheets_lty));
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_unit_res(ctx_ts)
            } else {
                err(format!(
                    "WriteFiles(\"{root}\") unauthorized for XLSX sheets tags"
                ))
            }
        }
        _ => err("ill-typed ExtHostOp"),
    }
}

fn check_ext_host_op_fake_io_and_net(
    prog: &Program,
    pc: &TagSet,
    in_spec: bool,
    op: &ExtHostOp,
    args: &[LTy],
    mode: HostCheckMode,
) -> Result<LTy, CheckError> {
    let spec_ok = check_in_spec_in_mode(mode, in_spec);
    match (op, args) {
        (
            ExtHostOp::FakeClock,
            [
                LTy {
                    ty: Ty::Timestamp,
                    tags,
                },
            ],
        ) if spec_ok => Ok(LTy::new(Ty::Clock, tags.union(pc))),
        (
            ExtHostOp::FakeArgsOf,
            [
                LTy {
                    ty: Ty::List(el),
                    tags: l_ts,
                },
            ],
        ) if el.ty == Ty::Text => {
            if spec_ok {
                Ok(LTy::new(Ty::Args, el.tags.union(l_ts).union(pc)))
            } else {
                err("fakeArgsOf is only permitted in spec functions")
            }
        }
        (
            ExtHostOp::ArgsFirst,
            [
                LTy {
                    ty: Ty::Args,
                    tags: cap_ts,
                },
            ],
        ) => Ok(LTy::new(Ty::Option(Box::new(Ty::Text)), cap_ts.union(pc))),
        (
            ExtHostOp::FakeFilesInMemory,
            [
                LTy {
                    ty: Ty::Map { key, val },
                    tags: m_ts,
                },
            ],
        ) if key.ty == Ty::Text && (val.ty == Ty::Text || val.ty == Ty::Bytes) => {
            if spec_ok {
                Ok(LTy::new(
                    Ty::ReadFiles,
                    m_ts.union(&key.tags).union(&val.tags).union(pc),
                ))
            } else {
                err("fakeFilesInMemory requires Map(Text, Text|Bytes) in spec functions")
            }
        }
        (
            ExtHostOp::FakeFilesInMemory,
            [
                LTy {
                    ty: Ty::Unit,
                    tags: m_ts,
                },
            ],
        ) => {
            if spec_ok {
                Ok(LTy::new(Ty::ReadFiles, m_ts.union(pc)))
            } else {
                err("fakeFilesInMemory is only permitted in spec functions")
            }
        }
        (ExtHostOp::FakeWriteFiles { root, allows }, []) => {
            if spec_ok && valid_tag_set(prog, allows) {
                Ok(LTy::new(
                    Ty::WriteFiles {
                        root: root.clone(),
                        allows: allows.clone(),
                    },
                    pc.clone(),
                ))
            } else {
                err("fakeWriteFiles is only permitted in spec functions")
            }
        }
        (
            ExtHostOp::FakeFilesMakeWriter { root, allows },
            [
                LTy {
                    ty: Ty::ReadFiles,
                    tags: cap_ts,
                },
            ],
        ) => {
            if spec_ok && valid_tag_set(prog, allows) {
                Ok(LTy::new(
                    Ty::WriteFiles {
                        root: root.clone(),
                        allows: allows.clone(),
                    },
                    cap_ts.union(pc),
                ))
            } else {
                err("fakeFilesMakeWriter is only permitted in spec functions")
            }
        }
        (
            ExtHostOp::FakeWriteFilesMap,
            [
                LTy {
                    ty: Ty::WriteFiles { .. },
                    tags: cap_ts,
                },
            ],
        ) => {
            if spec_ok {
                Ok(LTy::new(
                    Ty::Map {
                        key: Box::new(LTy::public(Ty::Text)),
                        val: Box::new(LTy::public(Ty::Text)),
                    },
                    cap_ts.union(pc),
                ))
            } else {
                err("fakeWriteFilesMap is only permitted in spec functions")
            }
        }
        (
            ExtHostOp::FakeWriteFilesPaths,
            [
                LTy {
                    ty: Ty::WriteFiles { .. },
                    tags: cap_ts,
                },
            ],
        ) => {
            if spec_ok {
                Ok(LTy::new(
                    Ty::List(Box::new(LTy::public(Ty::Text))),
                    cap_ts.union(pc),
                ))
            } else {
                err("fakeWriteFilesPaths is only permitted in spec functions")
            }
        }
        (ExtHostOp::FakeDbInMemory { db, table_names }, tbl_args) => {
            if spec_ok
                && tbl_args.len() == table_names.len()
                && tbl_args.iter().all(|a| matches!(a.ty, Ty::Table(_)))
            {
                let arg_tags = TagSet::union_list(tbl_args.iter().map(|a| &a.tags));
                Ok(LTy::new(Ty::ReadDB(db.clone()), arg_tags.union(pc)))
            } else {
                err("fakeDbInMemory requires Table arguments in spec functions")
            }
        }
        (
            ExtHostOp::FakeWriteTable {
                db,
                table,
                dest_cols,
                dest_row_tags,
                allows,
            },
            tbl_args,
        ) => {
            if spec_ok
                && valid_tag_set(prog, allows)
                && valid_tag_set(prog, dest_row_tags)
                && distinct_idents(&dest_cols.iter().map(|c| c.name.clone()).collect::<Vec<_>>())
                && dest_cols.iter().all(|c| valid_col_spec(prog, c))
                && tbl_args.iter().all(|a| matches!(a.ty, Ty::Table(_)))
            {
                let arg_tags = TagSet::union_list(tbl_args.iter().map(|a| &a.tags));
                Ok(LTy::new(
                    Ty::WriteTable {
                        db: db.clone(),
                        table_name: table.clone(),
                        dest_cols: dest_cols.clone(),
                        dest_row_tags: dest_row_tags.clone(),
                        allows: allows.clone(),
                    },
                    arg_tags.union(pc),
                ))
            } else {
                err("fakeWriteTable invalid schema or non-spec context")
            }
        }
        (
            ExtHostOp::FakeWriteTableUpsertCount | ExtHostOp::FakeWriteTableRowCount,
            [
                LTy {
                    ty: Ty::WriteTable { .. },
                    tags: cap_ts,
                },
            ],
        ) => {
            if spec_ok {
                Ok(LTy::new(Ty::Int, cap_ts.union(pc)))
            } else {
                err("fakeWriteTable inspection is only permitted in spec functions")
            }
        }
        (
            ExtHostOp::FakeConsoleLines | ExtHostOp::FakeConsoleErrors,
            [
                LTy {
                    ty: Ty::Console(_),
                    tags: cap_ts,
                },
            ],
        ) => {
            if spec_ok {
                Ok(LTy::new(
                    Ty::List(Box::new(LTy::public(Ty::Text))),
                    cap_ts.union(pc),
                ))
            } else {
                err("fakeConsole inspection is only permitted in spec functions")
            }
        }
        (
            ExtHostOp::FakeConsoleTables,
            [
                LTy {
                    ty: Ty::Console(_),
                    tags: cap_ts,
                },
            ],
        ) => {
            if spec_ok {
                Ok(LTy::new(
                    Ty::List(Box::new(LTy::public(Ty::DynamicTable(TagSet::empty())))),
                    cap_ts.union(pc),
                ))
            } else {
                err("fakeConsoleTables is only permitted in spec functions")
            }
        }
        (ExtHostOp::FakeHttps { host, allows }, []) => {
            if spec_ok && valid_tag_set(prog, allows) {
                Ok(LTy::new(
                    Ty::HttpsAllow {
                        host: host.clone(),
                        allows: allows.clone(),
                    },
                    pc.clone(),
                ))
            } else {
                err("fakeHttps invalid or outside spec function")
            }
        }
        (ExtHostOp::FakeHttps { host, allows }, [resp_lty]) => {
            if spec_ok && valid_tag_set(prog, allows) && !has_cap_or_fn_ty(&resp_lty.ty) {
                Ok(LTy::new(
                    Ty::HttpsAllow {
                        host: host.clone(),
                        allows: allows.clone(),
                    },
                    prog.lty_full_tags(resp_lty).union(pc),
                ))
            } else {
                err("fakeHttps invalid or outside spec function")
            }
        }
        (
            ExtHostOp::FakeHttpsRequests | ExtHostOp::FakeHttpsBodies,
            [
                LTy {
                    ty: Ty::HttpsAllow { .. },
                    tags: cap_ts,
                },
            ],
        ) => {
            if spec_ok {
                Ok(LTy::new(
                    Ty::List(Box::new(LTy::public(Ty::Text))),
                    cap_ts.union(pc),
                ))
            } else {
                err("fakeHttps inspection only permitted in spec functions")
            }
        }
        (ExtHostOp::FakeLocalHttp { target, allows }, []) => {
            if spec_ok && valid_tag_set(prog, allows) {
                Ok(LTy::new(
                    Ty::LocalHttpAllow {
                        target: target.clone(),
                        allows: allows.clone(),
                    },
                    pc.clone(),
                ))
            } else {
                err("fakeLocalHttp invalid or outside spec function")
            }
        }
        (ExtHostOp::FakeLocalHttp { target, allows }, [resp_lty]) => {
            if spec_ok && valid_tag_set(prog, allows) && !has_cap_or_fn_ty(&resp_lty.ty) {
                Ok(LTy::new(
                    Ty::LocalHttpAllow {
                        target: target.clone(),
                        allows: allows.clone(),
                    },
                    prog.lty_full_tags(resp_lty).union(pc),
                ))
            } else {
                err("fakeLocalHttp invalid or outside spec function")
            }
        }
        (ExtHostOp::FakeLocalSocket { target, allows }, []) => {
            if spec_ok && valid_tag_set(prog, allows) {
                Ok(LTy::new(
                    Ty::LocalSocketAllow {
                        target: target.clone(),
                        allows: allows.clone(),
                    },
                    pc.clone(),
                ))
            } else {
                err("fakeLocalSocket invalid or outside spec function")
            }
        }
        (ExtHostOp::FakeLocalSocket { target, allows }, [resp_lty]) => {
            if spec_ok && valid_tag_set(prog, allows) && !has_cap_or_fn_ty(&resp_lty.ty) {
                Ok(LTy::new(
                    Ty::LocalSocketAllow {
                        target: target.clone(),
                        allows: allows.clone(),
                    },
                    prog.lty_full_tags(resp_lty).union(pc),
                ))
            } else {
                err("fakeLocalSocket invalid or outside spec function")
            }
        }
        (
            ExtHostOp::FakeLocalHttpRequests | ExtHostOp::FakeLocalHttpBodies,
            [
                LTy {
                    ty: Ty::LocalHttpAllow { .. },
                    tags: cap_ts,
                },
            ],
        )
        | (
            ExtHostOp::FakeLocalSocketRequests | ExtHostOp::FakeLocalSocketBodies,
            [
                LTy {
                    ty: Ty::LocalSocketAllow { .. },
                    tags: cap_ts,
                },
            ],
        ) => {
            if spec_ok {
                Ok(LTy::new(
                    Ty::List(Box::new(LTy::public(Ty::Text))),
                    cap_ts.union(pc),
                ))
            } else {
                err("fake local net inspection only permitted in spec functions")
            }
        }
        (
            ExtHostOp::RebindFakeSecret(name),
            [
                LTy {
                    ty: Ty::Secret(_),
                    tags: s_ts,
                },
            ],
        ) => {
            if spec_ok {
                Ok(LTy::new(
                    Ty::Secret(name.clone()),
                    s_ts.union(&TagSet::singleton("secret")).union(pc),
                ))
            } else {
                err("rebindFakeSecret is only permitted in spec functions")
            }
        }
        (
            ExtHostOp::RebindFakeHttps { host, allows },
            [
                LTy {
                    ty: Ty::HttpsAllow { .. },
                    tags: h_ts,
                },
            ],
        ) => {
            if spec_ok && valid_tag_set(prog, allows) {
                Ok(LTy::new(
                    Ty::HttpsAllow {
                        host: host.clone(),
                        allows: allows.clone(),
                    },
                    h_ts.union(pc),
                ))
            } else {
                err("rebindFakeHttps is only permitted in spec functions")
            }
        }
        (
            ExtHostOp::RebindFakeLocalHttp { target, allows },
            [
                LTy {
                    ty: Ty::LocalHttpAllow { .. },
                    tags: h_ts,
                },
            ],
        ) => {
            if spec_ok && valid_tag_set(prog, allows) {
                Ok(LTy::new(
                    Ty::LocalHttpAllow {
                        target: target.clone(),
                        allows: allows.clone(),
                    },
                    h_ts.union(pc),
                ))
            } else {
                err("rebindFakeLocalHttp is only permitted in spec functions")
            }
        }
        (
            ExtHostOp::RebindFakeLocalSocket { target, allows },
            [
                LTy {
                    ty: Ty::LocalSocketAllow { .. },
                    tags: h_ts,
                },
            ],
        ) => {
            if spec_ok && valid_tag_set(prog, allows) {
                Ok(LTy::new(
                    Ty::LocalSocketAllow {
                        target: target.clone(),
                        allows: allows.clone(),
                    },
                    h_ts.union(pc),
                ))
            } else {
                err("rebindFakeLocalSocket is only permitted in spec functions")
            }
        }
        _ => err("ill-typed ExtHostOp"),
    }
}

fn check_ext_host_op_files_db_and_net(
    prog: &Program,
    pc: &TagSet,
    op: &ExtHostOp,
    args: &[LTy],
    mode: HostCheckMode,
) -> Result<LTy, CheckError> {
    let ok_unit_res = |eff| {
        Ok(LTy::new(
            Ty::Result {
                ok_ty: Box::new(Ty::Unit),
                err_ty: Box::new(Ty::Text),
            },
            eff,
        ))
    };
    let ok_json_res = |eff| {
        Ok(LTy::new(
            Ty::Result {
                ok_ty: Box::new(Ty::Data("__JsonResponse".to_string())),
                err_ty: Box::new(Ty::Text),
            },
            eff,
        ))
    };
    match (op, args) {
        (
            ExtHostOp::ConsolePrintDynamicTable,
            [
                LTy {
                    ty: Ty::Console(allows),
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::DynamicTable(dt_ts),
                    tags: val_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::Console(allows.clone()),
            )?;
            let eff = pc.union(cap_ts).union(dt_ts).union(val_ts);
            if tags_allowed_in_mode(mode, &eff, allows) {
                Ok(LTy::new(Ty::Unit, pc.clone()))
            } else {
                flow_err("Console.printTable unauthorized for DynamicTable sensitivity tags")
            }
        }
        (
            ExtHostOp::ConsolePrintChart,
            [
                LTy {
                    ty: Ty::Console(allows),
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Chart(c_ts),
                    tags: val_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::Console(allows.clone()),
            )?;
            let eff = pc.union(cap_ts).union(c_ts).union(val_ts);
            if tags_allowed_in_mode(mode, &eff, allows) {
                Ok(LTy::new(Ty::Unit, pc.clone()))
            } else {
                flow_err("Console.printChart unauthorized for Chart sensitivity tags")
            }
        }
        (
            ExtHostOp::ConsolePrintProfile,
            [
                LTy {
                    ty: Ty::Console(allows),
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Profile(p_ts),
                    tags: val_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::Console(allows.clone()),
            )?;
            let eff = pc.union(cap_ts).union(p_ts).union(val_ts);
            if tags_allowed_in_mode(mode, &eff, allows) {
                Ok(LTy::new(Ty::Unit, pc.clone()))
            } else {
                flow_err("Console.printProfile unauthorized for Profile sensitivity tags")
            }
        }
        (
            ExtHostOp::ReadJsonl(schema_name)
            | ExtHostOp::ReadCsvEx {
                schema: schema_name,
                ..
            },
            [
                LTy {
                    ty: Ty::ReadFiles,
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: path_ts,
                },
            ],
        ) => {
            let Some(s_decl) = prog.find_schema(schema_name) else {
                return err(format!(
                    "unknown schema '{schema_name}' in readJsonl/readCsvEx"
                ));
            };
            let ctx_ts = pc.union(cap_ts).union(path_ts);
            let good_tt = TableTy {
                row_tags: s_decl.schema.row_tags.union(&ctx_ts),
                order_tags: s_decl.schema.order_tags.union(&ctx_ts),
                ..s_decl.schema.clone()
            };
            let base_bad = quarantine_bad_row_table_ty(&s_decl.schema);
            let bad_tt = TableTy {
                row_tags: base_bad.row_tags.union(&ctx_ts),
                order_tags: base_bad.order_tags.union(&ctx_ts),
                ..base_bad
            };
            let tup = Ty::Tuple(vec![
                LTy::public(Ty::Table(good_tt)),
                LTy::public(Ty::Table(bad_tt)),
            ]);
            Ok(LTy::new(
                Ty::Result {
                    ok_ty: Box::new(tup),
                    err_ty: Box::new(Ty::Text),
                },
                ctx_ts,
            ))
        }
        (
            ExtHostOp::OpenSqlite,
            [
                LTy {
                    ty: Ty::ReadFiles,
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: path_ts,
                },
            ],
        ) => Ok(LTy::new(
            Ty::ReadDB("SqliteFile".to_string()),
            cap_ts.union(path_ts).union(pc),
        )),
        (
            ExtHostOp::ReadParquetVerified(schema_name),
            [
                LTy {
                    ty: Ty::ReadFiles,
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: path_ts,
                },
            ],
        ) => {
            let Some(s_decl) = prog.find_schema(schema_name) else {
                return err(format!(
                    "unknown schema '{schema_name}' in readParquetVerified"
                ));
            };
            let ctx_ts = pc.union(cap_ts).union(path_ts);
            let out_tt = TableTy {
                row_tags: s_decl.schema.row_tags.union(&ctx_ts),
                order_tags: s_decl.schema.order_tags.union(&ctx_ts),
                ..s_decl.schema.clone()
            };
            Ok(LTy::new(
                Ty::Result {
                    ok_ty: Box::new(Ty::Table(out_tt)),
                    err_ty: Box::new(Ty::Text),
                },
                ctx_ts,
            ))
        }
        (
            ExtHostOp::ReadXlsx {
                schema: schema_name,
                ..
            },
            [
                LTy {
                    ty: Ty::ReadFiles,
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: path_ts,
                },
            ],
        ) => {
            let Some(s_decl) = prog.find_schema(schema_name) else {
                return err(format!("unknown schema '{schema_name}' in readXlsx"));
            };
            let ctx_ts = pc.union(cap_ts).union(path_ts);
            let good_tt = TableTy {
                row_tags: s_decl.schema.row_tags.union(&ctx_ts),
                order_tags: s_decl.schema.order_tags.union(&ctx_ts),
                ..s_decl.schema.clone()
            };
            let base_bad = quarantine_bad_row_table_ty(&s_decl.schema);
            let bad_tt = TableTy {
                row_tags: base_bad.row_tags.union(&ctx_ts),
                order_tags: base_bad.order_tags.union(&ctx_ts),
                ..base_bad
            };
            let tup = Ty::Tuple(vec![
                LTy::public(Ty::Table(good_tt)),
                LTy::public(Ty::Table(bad_tt)),
            ]);
            Ok(LTy::new(
                Ty::Result {
                    ok_ty: Box::new(tup),
                    err_ty: Box::new(Ty::Text),
                },
                ctx_ts,
            ))
        }
        (
            ExtHostOp::ReadXlsx {
                schema: schema_name,
                ..
            },
            [
                LTy {
                    ty: Ty::ReadFiles,
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: path_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: s_ts,
                },
            ],
        ) => {
            let Some(s_decl) = prog.find_schema(schema_name) else {
                return err(format!("unknown schema '{schema_name}' in readXlsx"));
            };
            let ctx_ts = pc.union(cap_ts).union(path_ts).union(s_ts);
            let good_tt = TableTy {
                row_tags: s_decl.schema.row_tags.union(&ctx_ts),
                order_tags: s_decl.schema.order_tags.union(&ctx_ts),
                ..s_decl.schema.clone()
            };
            let base_bad = quarantine_bad_row_table_ty(&s_decl.schema);
            let bad_tt = TableTy {
                row_tags: base_bad.row_tags.union(&ctx_ts),
                order_tags: base_bad.order_tags.union(&ctx_ts),
                ..base_bad
            };
            let tup = Ty::Tuple(vec![
                LTy::public(Ty::Table(good_tt)),
                LTy::public(Ty::Table(bad_tt)),
            ]);
            Ok(LTy::new(
                Ty::Result {
                    ok_ty: Box::new(tup),
                    err_ty: Box::new(Ty::Text),
                },
                ctx_ts,
            ))
        }
        (
            ExtHostOp::WriteCsv,
            [
                LTy {
                    ty: Ty::WriteFiles { root, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: p_ts,
                },
                LTy {
                    ty: Ty::Table(src_tt),
                    tags: src_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::WriteFiles {
                    root: root.clone(),
                    allows: allows.clone(),
                },
            )?;
            let ctx_ts = pc.union(cap_ts).union(p_ts);
            let eff = ctx_ts.union(src_ts).union(&src_tt.full_tags(&prog.datas));
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_unit_res(ctx_ts)
            } else {
                table_sink_err(
                    &src_tt.all_col_tags(),
                    allows,
                    format!("WriteFiles(\"{root}\") unauthorized for CSV table tags"),
                )
            }
        }
        (
            ExtHostOp::WriteCsv,
            [
                LTy {
                    ty: Ty::WriteFiles { root, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: p_ts,
                },
                LTy {
                    ty: Ty::Table(src_tt),
                    tags: src_ts,
                },
                LTy {
                    ty: Ty::Bool,
                    tags: priv_ts,
                },
                LTy {
                    ty: Ty::Bool,
                    tags: san_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::WriteFiles {
                    root: root.clone(),
                    allows: allows.clone(),
                },
            )?;
            let ctx_ts = pc.union(cap_ts).union(p_ts).union(priv_ts).union(san_ts);
            let eff = ctx_ts.union(src_ts).union(&src_tt.full_tags(&prog.datas));
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_unit_res(ctx_ts)
            } else {
                table_sink_err(
                    &src_tt.all_col_tags(),
                    allows,
                    format!("WriteFiles(\"{root}\") unauthorized for CSV table tags"),
                )
            }
        }
        (
            ExtHostOp::WriteJsonl,
            [
                LTy {
                    ty: Ty::WriteFiles { root, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: p_ts,
                },
                LTy {
                    ty: Ty::Table(src_tt),
                    tags: src_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::WriteFiles {
                    root: root.clone(),
                    allows: allows.clone(),
                },
            )?;
            let ctx_ts = pc.union(cap_ts).union(p_ts);
            let eff = ctx_ts.union(src_ts).union(&src_tt.full_tags(&prog.datas));
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_unit_res(ctx_ts)
            } else {
                table_sink_err(
                    &src_tt.all_col_tags(),
                    allows,
                    format!("WriteFiles(\"{root}\") unauthorized for JSONL table tags"),
                )
            }
        }
        (
            ExtHostOp::WriteJsonl,
            [
                LTy {
                    ty: Ty::WriteFiles { root, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: p_ts,
                },
                LTy {
                    ty: Ty::Table(src_tt),
                    tags: src_ts,
                },
                LTy {
                    ty: Ty::Bool,
                    tags: priv_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::WriteFiles {
                    root: root.clone(),
                    allows: allows.clone(),
                },
            )?;
            let ctx_ts = pc.union(cap_ts).union(p_ts).union(priv_ts);
            let eff = ctx_ts.union(src_ts).union(&src_tt.full_tags(&prog.datas));
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_unit_res(ctx_ts)
            } else {
                table_sink_err(
                    &src_tt.all_col_tags(),
                    allows,
                    format!("WriteFiles(\"{root}\") unauthorized for JSONL table tags"),
                )
            }
        }
        (
            ExtHostOp::WriteReportMarkdown,
            [
                LTy {
                    ty: Ty::WriteFiles { root, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: p_ts,
                },
                LTy {
                    ty: Ty::Report(r_ts),
                    tags: ro_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::WriteFiles {
                    root: root.clone(),
                    allows: allows.clone(),
                },
            )?;
            let ctx_ts = pc.union(cap_ts).union(p_ts);
            let eff = ctx_ts.union(r_ts).union(ro_ts);
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_unit_res(ctx_ts)
            } else {
                flow_err(format!(
                    "WriteFiles(\"{root}\") unauthorized for Report sensitivity tags"
                ))
            }
        }
        (
            ExtHostOp::WriteReportMarkdown,
            [
                LTy {
                    ty: Ty::WriteFiles { root, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: p_ts,
                },
                LTy {
                    ty: Ty::Report(r_ts),
                    tags: ro_ts,
                },
                LTy {
                    ty: Ty::Bool,
                    tags: priv_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::WriteFiles {
                    root: root.clone(),
                    allows: allows.clone(),
                },
            )?;
            let ctx_ts = pc.union(cap_ts).union(p_ts).union(priv_ts);
            let eff = ctx_ts.union(r_ts).union(ro_ts);
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_unit_res(ctx_ts)
            } else {
                flow_err(format!(
                    "WriteFiles(\"{root}\") unauthorized for Report sensitivity tags"
                ))
            }
        }
        (
            ExtHostOp::WriteChartSvg,
            [
                LTy {
                    ty: Ty::WriteFiles { root, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: p_ts,
                },
                LTy {
                    ty: Ty::Chart(c_ts),
                    tags: co_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::WriteFiles {
                    root: root.clone(),
                    allows: allows.clone(),
                },
            )?;
            let ctx_ts = pc.union(cap_ts).union(p_ts);
            let eff = ctx_ts.union(c_ts).union(co_ts);
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_unit_res(ctx_ts)
            } else {
                flow_err(format!(
                    "WriteFiles(\"{root}\") unauthorized for Chart sensitivity tags"
                ))
            }
        }
        (
            ExtHostOp::WriteChartSvg,
            [
                LTy {
                    ty: Ty::WriteFiles { root, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: p_ts,
                },
                LTy {
                    ty: Ty::Chart(c_ts),
                    tags: co_ts,
                },
                LTy {
                    ty: Ty::Bool,
                    tags: priv_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::WriteFiles {
                    root: root.clone(),
                    allows: allows.clone(),
                },
            )?;
            let ctx_ts = pc.union(cap_ts).union(p_ts).union(priv_ts);
            let eff = ctx_ts.union(c_ts).union(co_ts);
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_unit_res(ctx_ts)
            } else {
                flow_err(format!(
                    "WriteFiles(\"{root}\") unauthorized for Chart sensitivity tags"
                ))
            }
        }
        (
            ExtHostOp::WriteTableUpsert { key_col, allows },
            [
                LTy {
                    ty:
                        cap_ty @ Ty::WriteTable {
                            db,
                            table_name: tbl,
                            allows: cap_allows,
                            ..
                        },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Table(src_tt),
                    tags: src_ts,
                },
            ],
        ) => {
            check_cap_against_policy_in_mode(mode, prog.policy.as_ref(), cap_ty)?;
            if prog.find_data("__UpsertStats").is_none() {
                return err("missing __UpsertStats data declaration");
            }
            if src_tt.find_col(key_col).is_none() {
                return err(format!("unknown upsert key column '{key_col}'"));
            }
            let ctx_ts = pc.union(cap_ts).union(src_ts);
            let eff_row = ctx_ts.union(&src_tt.row_tags.union(&src_tt.order_tags));
            let col_full = TagSet::union_owned(src_tt.cols.iter().map(|c| prog.col_full_tags(c)));
            let eff_all = eff_row.union(&col_full);
            if tags_allowed_in_mode(mode, &eff_all, allows)
                && tags_allowed_in_mode(mode, &eff_all, cap_allows)
            {
                Ok(LTy::new(
                    Ty::Result {
                        ok_ty: Box::new(Ty::Data("__UpsertStats".to_string())),
                        err_ty: Box::new(Ty::Text),
                    },
                    ctx_ts,
                ))
            } else {
                table_sink_err(
                    &src_tt.all_col_tags(),
                    allows,
                    format!(
                        "WriteTable.upsert({db}.{tbl}) unauthorized for source sensitivity tags"
                    ),
                )
            }
        }
        (
            ExtHostOp::RawSqlQuery {
                db: req_db,
                out_schema,
                ..
            },
            [
                LTy {
                    ty: Ty::RawReadDB(cap_db),
                    tags: cap_ts,
                },
                params_lty,
            ],
        ) => {
            check_cap_against_policy_in_mode(
                mode,
                prog.policy.as_ref(),
                &Ty::RawReadDB(cap_db.clone()),
            )?;
            if req_db != cap_db
                || !valid_table_ty(prog, out_schema)
                || has_cap_or_fn_ty(&params_lty.ty)
            {
                return err("rawSqlQuery DB mismatch, invalid schema, or invalid parameter type");
            }
            let ctx_ts = cap_ts.union(&prog.lty_full_tags(params_lty)).union(pc);
            let out_tt = TableTy {
                row_tags: out_schema.row_tags.union(&ctx_ts),
                order_tags: out_schema.order_tags.union(&ctx_ts),
                ..out_schema.clone()
            };
            Ok(LTy::new(
                Ty::Result {
                    ok_ty: Box::new(Ty::Table(out_tt)),
                    err_ty: Box::new(Ty::Text),
                },
                ctx_ts,
            ))
        }
        (
            ExtHostOp::HttpsGetJsonEx,
            [
                LTy {
                    ty: cap_ty @ Ty::HttpsAllow { host, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: url_ts,
                },
                hdr_lty,
            ],
        ) => {
            check_cap_against_policy_in_mode(mode, prog.policy.as_ref(), cap_ty)?;
            if has_cap_or_fn_ty(&hdr_lty.ty) || prog.find_data("__JsonResponse").is_none() {
                return err("invalid headers or missing __JsonResponse in httpsGetJsonEx");
            }
            let non_secret_hdr = prog
                .lty_full_tags(hdr_lty)
                .diff(&TagSet::singleton("secret".to_string()));
            let eff = pc.union(cap_ts).union(url_ts).union(&non_secret_hdr);
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_json_res(eff)
            } else {
                flow_err(format!(
                    "HttpsAllow(\"{host}\") unauthorized for request sensitivity tags"
                ))
            }
        }
        (
            ExtHostOp::HttpsPostJson | ExtHostOp::HttpsPutJson,
            [
                LTy {
                    ty: cap_ty @ Ty::HttpsAllow { host, allows },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: url_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: body_ts,
                },
                hdr_lty,
            ],
        ) => {
            check_cap_against_policy_in_mode(mode, prog.policy.as_ref(), cap_ty)?;
            if has_cap_or_fn_ty(&hdr_lty.ty) || prog.find_data("__JsonResponse").is_none() {
                return err("invalid headers or missing __JsonResponse in httpsPostJson/PutJson");
            }
            let non_secret_hdr = prog
                .lty_full_tags(hdr_lty)
                .diff(&TagSet::singleton("secret".to_string()));
            let eff = pc
                .union(cap_ts)
                .union(url_ts)
                .union(body_ts)
                .union(&non_secret_hdr);
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_json_res(eff)
            } else {
                flow_err(format!(
                    "HttpsAllow(\"{host}\") unauthorized for request sensitivity tags"
                ))
            }
        }
        (
            ExtHostOp::LocalHttpGetJson | ExtHostOp::LocalHttpDeleteJson,
            [
                LTy {
                    ty: cap_ty @ Ty::LocalHttpAllow { allows, .. },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: url_ts,
                },
                hdr_lty,
            ],
        ) => {
            check_cap_against_policy_in_mode(mode, prog.policy.as_ref(), cap_ty)?;
            if has_cap_or_fn_ty(&hdr_lty.ty) || prog.find_data("__JsonResponse").is_none() {
                return err("invalid headers or missing __JsonResponse in localHttp");
            }
            let non_secret_hdr = prog
                .lty_full_tags(hdr_lty)
                .diff(&TagSet::singleton("secret".to_string()));
            let eff = pc.union(cap_ts).union(url_ts).union(&non_secret_hdr);
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_json_res(eff)
            } else {
                flow_err("LocalHttpAllow unauthorized for request sensitivity tags")
            }
        }
        (
            ExtHostOp::LocalHttpPostJson | ExtHostOp::LocalHttpPutJson,
            [
                LTy {
                    ty: cap_ty @ Ty::LocalHttpAllow { allows, .. },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: url_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: body_ts,
                },
                hdr_lty,
            ],
        ) => {
            check_cap_against_policy_in_mode(mode, prog.policy.as_ref(), cap_ty)?;
            if has_cap_or_fn_ty(&hdr_lty.ty) || prog.find_data("__JsonResponse").is_none() {
                return err("invalid headers or missing __JsonResponse in localHttp");
            }
            let non_secret_hdr = prog
                .lty_full_tags(hdr_lty)
                .diff(&TagSet::singleton("secret".to_string()));
            let eff = pc
                .union(cap_ts)
                .union(url_ts)
                .union(body_ts)
                .union(&non_secret_hdr);
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_json_res(eff)
            } else {
                flow_err("LocalHttpAllow unauthorized for request sensitivity tags")
            }
        }
        (
            ExtHostOp::LocalSocketGetJson | ExtHostOp::LocalSocketDeleteJson,
            [
                LTy {
                    ty: cap_ty @ Ty::LocalSocketAllow { allows, .. },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: url_ts,
                },
                hdr_lty,
            ],
        ) => {
            check_cap_against_policy_in_mode(mode, prog.policy.as_ref(), cap_ty)?;
            if has_cap_or_fn_ty(&hdr_lty.ty) || prog.find_data("__JsonResponse").is_none() {
                return err("invalid headers or missing __JsonResponse in localSocket");
            }
            let non_secret_hdr = prog
                .lty_full_tags(hdr_lty)
                .diff(&TagSet::singleton("secret".to_string()));
            let eff = pc.union(cap_ts).union(url_ts).union(&non_secret_hdr);
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_json_res(eff)
            } else {
                flow_err("LocalSocketAllow unauthorized for request sensitivity tags")
            }
        }
        (
            ExtHostOp::LocalSocketPostJson | ExtHostOp::LocalSocketPutJson,
            [
                LTy {
                    ty: cap_ty @ Ty::LocalSocketAllow { allows, .. },
                    tags: cap_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: url_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: body_ts,
                },
                hdr_lty,
            ],
        ) => {
            check_cap_against_policy_in_mode(mode, prog.policy.as_ref(), cap_ty)?;
            if has_cap_or_fn_ty(&hdr_lty.ty) || prog.find_data("__JsonResponse").is_none() {
                return err("invalid headers or missing __JsonResponse in localSocket");
            }
            let non_secret_hdr = prog
                .lty_full_tags(hdr_lty)
                .diff(&TagSet::singleton("secret".to_string()));
            let eff = pc
                .union(cap_ts)
                .union(url_ts)
                .union(body_ts)
                .union(&non_secret_hdr);
            if tags_allowed_in_mode(mode, &eff, allows) {
                ok_json_res(eff)
            } else {
                flow_err("LocalSocketAllow unauthorized for request sensitivity tags")
            }
        }
        (
            ExtHostOp::JsonParseTable(schema_name),
            [
                LTy {
                    ty: Ty::Data(d_name),
                    tags: r_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: f_ts,
                },
                fields_lty,
            ],
        ) if d_name == "__JsonResponse" => {
            if has_cap_or_fn_ty(&fields_lty.ty) {
                return err("jsonParseTable fields cannot be capability or function");
            }
            let Some(s_decl) = prog.find_schema(schema_name) else {
                return err(format!("unknown schema '{schema_name}' in jsonParseTable"));
            };
            let ctx_ts = pc
                .union(r_ts)
                .union(f_ts)
                .union(&prog.lty_full_tags(fields_lty));
            let good_tt = TableTy {
                row_tags: s_decl.schema.row_tags.union(&ctx_ts),
                order_tags: s_decl.schema.order_tags.union(&ctx_ts),
                ..s_decl.schema.clone()
            };
            let base_bad = quarantine_bad_row_table_ty(&s_decl.schema);
            let bad_tt = TableTy {
                row_tags: base_bad.row_tags.union(&ctx_ts),
                order_tags: base_bad.order_tags.union(&ctx_ts),
                ..base_bad
            };
            let tup = Ty::Tuple(vec![
                LTy::public(Ty::Table(good_tt)),
                LTy::public(Ty::Table(bad_tt)),
            ]);
            Ok(LTy::new(tup, ctx_ts))
        }
        (
            ExtHostOp::JsonParseTable(schema_name),
            [
                LTy {
                    ty: Ty::Data(d_name),
                    tags: r_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: f_ts,
                },
            ],
        ) if d_name == "__JsonResponse" => {
            let Some(s_decl) = prog.find_schema(schema_name) else {
                return err(format!("unknown schema '{schema_name}' in jsonParseTable"));
            };
            let ctx_ts = pc.union(r_ts).union(f_ts);
            let good_tt = TableTy {
                row_tags: s_decl.schema.row_tags.union(&ctx_ts),
                order_tags: s_decl.schema.order_tags.union(&ctx_ts),
                ..s_decl.schema.clone()
            };
            let base_bad = quarantine_bad_row_table_ty(&s_decl.schema);
            let bad_tt = TableTy {
                row_tags: base_bad.row_tags.union(&ctx_ts),
                order_tags: base_bad.order_tags.union(&ctx_ts),
                ..base_bad
            };
            let tup = Ty::Tuple(vec![
                LTy::public(Ty::Table(good_tt)),
                LTy::public(Ty::Table(bad_tt)),
            ]);
            Ok(LTy::new(tup, ctx_ts))
        }
        (
            ExtHostOp::JsonHas | ExtHostOp::JsonBoolAt,
            [
                LTy {
                    ty: Ty::Data(d_name),
                    tags: r_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: f_ts,
                },
            ],
        ) if d_name == "__JsonResponse" => Ok(LTy::new(Ty::Bool, r_ts.union(f_ts).union(pc))),
        (
            ExtHostOp::JsonTextAt,
            [
                LTy {
                    ty: Ty::Data(d_name),
                    tags: r_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: f_ts,
                },
            ],
        ) if d_name == "__JsonResponse" => Ok(LTy::new(Ty::Text, r_ts.union(f_ts).union(pc))),
        (
            ExtHostOp::JsonIntAt,
            [
                LTy {
                    ty: Ty::Data(d_name),
                    tags: r_ts,
                },
                LTy {
                    ty: Ty::Text,
                    tags: f_ts,
                },
            ],
        ) if d_name == "__JsonResponse" => Ok(LTy::new(Ty::Int, r_ts.union(f_ts).union(pc))),
        _ => err("ill-typed ExtHostOp"),
    }
}

fn check_s3_op(
    prog: &Program,
    pc: &TagSet,
    in_spec: bool,
    op: &ExtHostOp,
    args: &[LTy],
    mode: HostCheckMode,
) -> Result<LTy, CheckError> {
    match (op, args) {
        (ExtHostOp::FakeS3 { target, allows }, [objects])
            if check_in_spec_in_mode(mode, in_spec)
                && crate::net::s3::Scope::parse(target).is_ok()
                && valid_tag_set(prog, allows)
                && (objects.ty == Ty::Unit
                    || matches!(&objects.ty,
                    Ty::Map { key, val } if key.ty == Ty::Text && val.ty == Ty::Text)) =>
        {
            Ok(LTy::new(
                Ty::S3Allow {
                    target: target.clone(),
                    allows: allows.clone(),
                },
                prog.lty_full_tags(objects).union(pc),
            ))
        }
        (
            ExtHostOp::S3List | ExtHostOp::S3ReadParquet(_),
            [
                LTy {
                    ty: Ty::S3Allow { target, allows },
                    tags: cap,
                },
                LTy {
                    ty: Ty::Text,
                    tags: path,
                },
            ],
        ) => {
            let operation = if matches!(op, ExtHostOp::S3List) {
                S3Operation::List
            } else {
                S3Operation::ReadParquet
            };
            if mode == HostCheckMode::Enforce
                && !in_spec
                && !s3_policy_allows(prog.policy.as_ref(), target, allows, operation)
            {
                return err("S3 operation exceeds dana.policy");
            }
            let effect = pc.union(cap).union(path);
            if !effect.is_subset(allows) {
                return flow_err("S3Allow unauthorized for request sensitivity tags");
            }
            let ok_ty = match op {
                ExtHostOp::S3List => Ty::List(Box::new(LTy::public(Ty::Text))),
                ExtHostOp::S3ReadParquet(table) if valid_table_ty(prog, table) => {
                    Ty::Table(TableTy {
                        row_tags: table.row_tags.union(&effect),
                        order_tags: table.order_tags.union(&effect),
                        ..table.clone()
                    })
                }
                _ => return err("invalid schema in S3 read_parquet"),
            };
            Ok(LTy::new(
                Ty::Result {
                    ok_ty: Box::new(ok_ty),
                    err_ty: Box::new(Ty::Text),
                },
                effect,
            ))
        }
        _ => err("ill-typed S3 operation or S3.fake outside spec"),
    }
}

fn check_ext_host_op_with_mode(
    prog: &Program,
    pc: &TagSet,
    in_spec: bool,
    op: &ExtHostOp,
    args: &[LTy],
    mode: HostCheckMode,
) -> Result<LTy, CheckError> {
    match op {
        ExtHostOp::FakeS3 { .. } | ExtHostOp::S3List | ExtHostOp::S3ReadParquet(_) => {
            check_s3_op(prog, pc, in_spec, op, args, mode)
        }
        ExtHostOp::WritePrivate(tg) => check_ext_host_op_write_private(prog, pc, *tg, args, mode),
        ExtHostOp::FakeClock
        | ExtHostOp::FakeArgsOf
        | ExtHostOp::ArgsFirst
        | ExtHostOp::FakeFilesInMemory
        | ExtHostOp::FakeWriteFiles { .. }
        | ExtHostOp::FakeFilesMakeWriter { .. }
        | ExtHostOp::FakeWriteFilesMap
        | ExtHostOp::FakeWriteFilesPaths
        | ExtHostOp::FakeDbInMemory { .. }
        | ExtHostOp::FakeWriteTable { .. }
        | ExtHostOp::FakeWriteTableUpsertCount
        | ExtHostOp::FakeWriteTableRowCount
        | ExtHostOp::FakeConsoleLines
        | ExtHostOp::FakeConsoleErrors
        | ExtHostOp::FakeConsoleTables
        | ExtHostOp::FakeHttps { .. }
        | ExtHostOp::FakeHttpsRequests
        | ExtHostOp::FakeHttpsBodies
        | ExtHostOp::FakeLocalHttp { .. }
        | ExtHostOp::FakeLocalSocket { .. }
        | ExtHostOp::FakeLocalHttpRequests
        | ExtHostOp::FakeLocalHttpBodies
        | ExtHostOp::FakeLocalSocketRequests
        | ExtHostOp::FakeLocalSocketBodies
        | ExtHostOp::RebindFakeSecret(_)
        | ExtHostOp::RebindFakeHttps { .. }
        | ExtHostOp::RebindFakeLocalHttp { .. }
        | ExtHostOp::RebindFakeLocalSocket { .. } => {
            check_ext_host_op_fake_io_and_net(prog, pc, in_spec, op, args, mode)
        }
        ExtHostOp::ConsolePrintDynamicTable
        | ExtHostOp::ConsolePrintChart
        | ExtHostOp::ConsolePrintProfile
        | ExtHostOp::ReadJsonl(_)
        | ExtHostOp::OpenSqlite
        | ExtHostOp::ReadCsvEx { .. }
        | ExtHostOp::ReadParquetVerified(_)
        | ExtHostOp::ReadXlsx { .. }
        | ExtHostOp::WriteCsv
        | ExtHostOp::WriteJsonl
        | ExtHostOp::WriteReportMarkdown
        | ExtHostOp::WriteChartSvg
        | ExtHostOp::WriteTableUpsert { .. }
        | ExtHostOp::RawSqlQuery { .. }
        | ExtHostOp::HttpsGetJsonEx
        | ExtHostOp::HttpsPostJson
        | ExtHostOp::HttpsPutJson
        | ExtHostOp::LocalHttpGetJson
        | ExtHostOp::LocalHttpPostJson
        | ExtHostOp::LocalHttpPutJson
        | ExtHostOp::LocalHttpDeleteJson
        | ExtHostOp::LocalSocketGetJson
        | ExtHostOp::LocalSocketPostJson
        | ExtHostOp::LocalSocketPutJson
        | ExtHostOp::LocalSocketDeleteJson
        | ExtHostOp::JsonParseTable(_)
        | ExtHostOp::JsonHas
        | ExtHostOp::JsonBoolAt
        | ExtHostOp::JsonTextAt
        | ExtHostOp::JsonIntAt => check_ext_host_op_files_db_and_net(prog, pc, op, args, mode),
    }
}

// ---------------------------------------------------------------------------
// Relational Plan Helper Functions
// ---------------------------------------------------------------------------

pub fn resolve_join_pairs(
    l_tt: &TableTy,
    r_tt: &TableTy,
    on: &JoinOn,
) -> Result<Vec<(ColSpec, ColSpec)>, CheckError> {
    let raw_pairs: Vec<(&str, &str)> = match on {
        JoinOn::SameKeys(ks) => ks.iter().map(|k| (k.as_str(), k.as_str())).collect(),
        JoinOn::Pairs(ps) => ps.iter().map(|(l, r)| (l.as_str(), r.as_str())).collect(),
    };
    if raw_pairs.is_empty() {
        return err("join requires at least one key pair");
    }
    let mut out = Vec::with_capacity(raw_pairs.len());
    for (lk, rk) in raw_pairs {
        match (l_tt.find_col(lk), r_tt.find_col(rk)) {
            (Some(lc), Some(rc)) => {
                if lc.ty == rc.ty && is_equatable_ty(&lc.ty.to_ty()) {
                    out.push((lc.clone(), rc.clone()));
                } else {
                    return err(format!("join key type mismatch between '{lk}' and '{rk}'"));
                }
            }
            _ => return err(format!("missing join key '{lk}' or '{rk}'")),
        }
    }
    Ok(out)
}

pub fn build_joined_cols(
    kind: JoinKind,
    l_cols: &[ColSpec],
    r_cols: &[ColSpec],
    on: &JoinOn,
    suffixes: &Option<(String, String)>,
) -> Result<Vec<ColSpec>, CheckError> {
    match kind {
        JoinKind::Semi | JoinKind::Anti => Ok(l_cols
            .iter()
            .map(|c| ColSpec {
                agg_kind: AggKind::Raw,
                ..c.clone()
            })
            .collect()),
        _ => {
            let same_key_names: &[Ident] = match on {
                JoinOn::SameKeys(ks) => ks,
                JoinOn::Pairs(_) => &[],
            };
            let r_filtered: Vec<&ColSpec> = r_cols
                .iter()
                .filter(|rc| !same_key_names.contains(&rc.name))
                .collect();
            let is_left_outer = matches!(
                kind,
                JoinKind::LeftOne | JoinKind::LeftManyToOne | JoinKind::LeftMany
            );
            let l_updated: Vec<ColSpec> = l_cols
                .iter()
                .map(|lc| {
                    if same_key_names.contains(&lc.name) {
                        match r_cols.iter().find(|rc| rc.name == lc.name) {
                            Some(rc) => ColSpec {
                                tags: lc.tags.union(&rc.tags),
                                bucketed: false,
                                agg_kind: AggKind::Raw,
                                ..lc.clone()
                            },
                            None => ColSpec {
                                agg_kind: AggKind::Raw,
                                ..lc.clone()
                            },
                        }
                    } else {
                        ColSpec {
                            agg_kind: AggKind::Raw,
                            ..lc.clone()
                        }
                    }
                })
                .collect();
            let r_prepared: Vec<ColSpec> = r_filtered
                .into_iter()
                .map(|rc| ColSpec {
                    ty: if is_left_outer {
                        ensure_option_scalar(&rc.ty)
                    } else {
                        rc.ty.clone()
                    },
                    bucketed: if is_left_outer { false } else { rc.bucketed },
                    agg_kind: AggKind::Raw,
                    ..rc.clone()
                })
                .collect();
            let l_names: Vec<Ident> = l_updated.iter().map(|c| c.name.clone()).collect();
            let r_names: Vec<Ident> = r_prepared.iter().map(|c| c.name.clone()).collect();
            let has_collision = l_names.iter().any(|n| r_names.contains(n));
            if !has_collision {
                let mut combined = l_updated;
                combined.extend(r_prepared);
                return Ok(combined);
            }
            match suffixes {
                None => err("overlapping non-key join columns require explicit suffixes"),
                Some((s_l, s_r)) => {
                    if s_l == s_r || (s_l.is_empty() && s_r.is_empty()) {
                        return err("join suffixes must be distinct");
                    }
                    let l_renamed: Vec<ColSpec> = l_updated
                        .into_iter()
                        .map(|c| {
                            if r_names.contains(&c.name) {
                                ColSpec {
                                    name: format!("{}{s_l}", c.name),
                                    ..c
                                }
                            } else {
                                c
                            }
                        })
                        .collect();
                    let r_renamed: Vec<ColSpec> = r_prepared
                        .into_iter()
                        .map(|c| {
                            if l_names.contains(&c.name) {
                                ColSpec {
                                    name: format!("{}{s_r}", c.name),
                                    ..c
                                }
                            } else {
                                c
                            }
                        })
                        .collect();
                    let mut combined = l_renamed;
                    combined.extend(r_renamed);
                    let names: Vec<Ident> = combined.iter().map(|c| c.name.clone()).collect();
                    if distinct_idents(&names) {
                        Ok(combined)
                    } else {
                        err("join suffixes still produced duplicate column names")
                    }
                }
            }
        }
    }
}

fn check_bucket_cuts(
    prog: &Program,
    src_ty: &ScalarTy,
    cuts: &[Literal],
    labels: &[String],
) -> bool {
    !cuts.is_empty()
        && labels.len() == cuts.len() + 1
        && is_ordered_scalar_ty(&src_ty.to_ty())
        && cuts.iter().all(|lit| {
            check_literal(prog, &TagSet::empty(), lit).is_ok_and(|lty| lty.ty == src_ty.to_ty())
        })
}

pub fn check_agg_item(
    prog: &Program,
    env: &[(Ident, LTy)],
    in_tt: &TableTy,
    item: &AggItem,
) -> Result<ColSpec, CheckError> {
    let arc_env = ArcTyEnv::from_slice(env);
    check_agg_item_arc(prog, &arc_env, in_tt, item)
}

fn check_agg_item_arc(
    prog: &Program,
    env: &ArcTyEnv,
    in_tt: &TableTy,
    item: &AggItem,
) -> Result<ColSpec, CheckError> {
    let kind = if item.op.is_blending() {
        AggKind::Blending
    } else {
        AggKind::NonBlending
    };
    let ord_tags = if item.op.is_order_sensitive() {
        in_tt.order_tags.clone()
    } else {
        TagSet::empty()
    };
    let base_ctx = in_tt.row_tags.union(&ord_tags);
    let mut spec = match (&item.op, &item.arg) {
        (AggOp::ArgExtremum { by, .. }, Some(re)) => {
            let (s_ty, r_tags) = check_row_expr_arc(prog, env, &in_tt.cols, re)?;
            let key = in_tt
                .find_col(by)
                .ok_or_else(|| CheckError::new(format!("unknown aggregate by column '{by}'")))?;
            if !is_ordered_scalar_ty(&base_of_scalar(&key.ty).to_ty()) {
                return err("arg_min/arg_max requires an ordered by column");
            }
            Ok(ColSpec {
                name: item.name.clone(),
                ty: ensure_option_scalar(&s_ty),
                tags: r_tags.union(&base_ctx).union(&key.tags),
                bucketed: false,
                agg_kind: kind,
            })
        }
        (AggOp::Count, None) => Ok(ColSpec {
            name: item.name.clone(),
            ty: ScalarTy::Int,
            tags: base_ctx,
            bucketed: false,
            agg_kind: kind,
        }),
        (AggOp::CountIf, Some(re)) => {
            let (s_ty, r_tags) = check_row_expr_arc(prog, env, &in_tt.cols, re)?;
            if s_ty == ScalarTy::Bool {
                Ok(ColSpec {
                    name: item.name.clone(),
                    ty: ScalarTy::Int,
                    tags: r_tags.union(&base_ctx),
                    bucketed: false,
                    agg_kind: kind,
                })
            } else {
                err("countIf requires Bool predicate argument")
            }
        }
        (AggOp::CountDistinct, Some(re)) => {
            let (s_ty, r_tags) = check_row_expr_arc(prog, env, &in_tt.cols, re)?;
            if is_equatable_ty(&s_ty.to_ty()) {
                Ok(ColSpec {
                    name: item.name.clone(),
                    ty: ScalarTy::Int,
                    tags: r_tags.union(&s_ty.full_tags(&prog.datas)).union(&base_ctx),
                    bucketed: false,
                    agg_kind: kind,
                })
            } else {
                err("countDistinct requires equatable argument")
            }
        }
        (crate::core::syntax::AggOp::Sum, Some(re)) => {
            let (s_ty, r_tags) = check_row_expr_arc(prog, env, &in_tt.cols, re)?;
            match numeric_core_of_scalar(&s_ty) {
                Some(num_ty) => Ok(ColSpec {
                    name: item.name.clone(),
                    ty: num_ty,
                    tags: r_tags.union(&base_ctx),
                    bucketed: false,
                    agg_kind: kind,
                }),
                None => err("sum requires numeric argument"),
            }
        }
        (crate::core::syntax::AggOp::Mean | crate::core::syntax::AggOp::Median, Some(re)) => {
            let (s_ty, r_tags) = check_row_expr_arc(prog, env, &in_tt.cols, re)?;
            match numeric_core_of_scalar(&s_ty) {
                Some(ScalarTy::Int) => Ok(ColSpec {
                    name: item.name.clone(),
                    ty: ScalarTy::Option(Box::new(ScalarTy::Float)),
                    tags: r_tags.union(&base_ctx),
                    bucketed: false,
                    agg_kind: kind,
                }),
                Some(num_ty) => Ok(ColSpec {
                    name: item.name.clone(),
                    ty: ScalarTy::Option(Box::new(num_ty)),
                    tags: r_tags.union(&base_ctx),
                    bucketed: false,
                    agg_kind: kind,
                }),
                None => err("mean/median requires numeric argument"),
            }
        }
        (crate::core::syntax::AggOp::Stddev | crate::core::syntax::AggOp::Variance, Some(re)) => {
            let (s_ty, r_tags) = check_row_expr_arc(prog, env, &in_tt.cols, re)?;
            if numeric_core_of_scalar(&s_ty).is_some() {
                Ok(ColSpec {
                    name: item.name.clone(),
                    ty: ScalarTy::Option(Box::new(ScalarTy::Float)),
                    tags: r_tags.union(&base_ctx),
                    bucketed: false,
                    agg_kind: kind,
                })
            } else {
                err("stddev/variance requires numeric argument")
            }
        }
        (crate::core::syntax::AggOp::Percentile(p), Some(re)) => {
            let (s_ty, r_tags) = check_row_expr_arc(prog, env, &in_tt.cols, re)?;
            let pf = p.to_f64();
            if pf.is_nan() || !(0.0..=1.0).contains(&pf) {
                err("percentile parameter p must be finite in [0.0, 1.0]")
            } else if numeric_core_of_scalar(&s_ty).is_some() {
                Ok(ColSpec {
                    name: item.name.clone(),
                    ty: ScalarTy::Option(Box::new(ScalarTy::Float)),
                    tags: r_tags.union(&base_ctx),
                    bucketed: false,
                    agg_kind: kind,
                })
            } else {
                err("percentile requires numeric argument")
            }
        }
        (crate::core::syntax::AggOp::Min | crate::core::syntax::AggOp::Max, Some(re)) => {
            let (s_ty, r_tags) = check_row_expr_arc(prog, env, &in_tt.cols, re)?;
            let b_ty = base_of_scalar(&s_ty).clone();
            if is_ordered_scalar_ty(&b_ty.to_ty()) {
                Ok(ColSpec {
                    name: item.name.clone(),
                    ty: ScalarTy::Option(Box::new(b_ty)),
                    tags: r_tags.union(&base_ctx),
                    bucketed: false,
                    agg_kind: kind,
                })
            } else {
                err("min/max requires ordered scalar argument")
            }
        }
        (AggOp::StringAgg(_), Some(expr)) => {
            let (ty, tags) = check_row_expr_arc(prog, env, &in_tt.cols, expr)?;
            if base_of_scalar(&ty) != &ScalarTy::Text {
                return err("string_agg requires Text or Text?");
            }
            Ok(ColSpec {
                name: item.name.clone(),
                ty: ScalarTy::Option(Box::new(ScalarTy::Text)),
                tags: tags.union(&base_ctx),
                bucketed: false,
                agg_kind: kind,
            })
        }
        (crate::core::syntax::AggOp::First | crate::core::syntax::AggOp::Last, Some(re)) => {
            let (s_ty, r_tags) = check_row_expr_arc(prog, env, &in_tt.cols, re)?;
            Ok(ColSpec {
                name: item.name.clone(),
                ty: ensure_option_scalar(&s_ty),
                tags: r_tags.union(&base_ctx),
                bucketed: false,
                agg_kind: kind,
            })
        }
        _ => err(format!(
            "invalid argument arity for aggregate '{}'",
            item.name
        )),
    }?;
    if item.op.validates_untrusted(&spec.ty) {
        spec.tags = spec.tags.remove("untrusted");
    }
    Ok(spec)
}

fn is_const_core_row_expr(re: &RowExpr) -> bool {
    match re {
        RowExpr::Lit(_) | RowExpr::ConstRef(_) => true,
        RowExpr::Prim {
            op: PrimOp::SomeVal(_),
            args,
        } => args.len() == 1 && is_const_core_row_expr(&args[0]),
        _ => false,
    }
}

fn is_core_row_expr_coarsened(re: &RowExpr) -> bool {
    match re {
        RowExpr::Prim { op, args } => match op {
            PrimOp::Ext(ext) => match ext.as_ref() {
                ExtPrimOp::RoundToFloat | ExtPrimOp::RoundToFloatEven => true,
                ExtPrimOp::ClampInt | ExtPrimOp::ClampFloat | ExtPrimOp::ClampDecimal => {
                    args.first().is_some_and(is_core_row_expr_coarsened)
                }
                _ => false,
            },
            PrimOp::SomeVal(_) => args.first().is_some_and(is_core_row_expr_coarsened),
            _ => false,
        },
        RowExpr::Coalesce {
            opt_expr,
            default_expr,
        } => {
            is_core_row_expr_coarsened(opt_expr)
                && (is_core_row_expr_coarsened(default_expr)
                    || is_const_core_row_expr(default_expr))
        }
        RowExpr::IfE {
            then_br, else_br, ..
        } => {
            let tc = is_core_row_expr_coarsened(then_br);
            let ec = is_core_row_expr_coarsened(else_br);
            (tc && ec)
                || (tc && is_const_core_row_expr(else_br))
                || (ec && is_const_core_row_expr(then_br))
        }
        _ => false,
    }
}

pub fn apply_derive_item(
    prog: &Program,
    env: &[(Ident, LTy)],
    cols: &[ColSpec],
    item: &DeriveItem,
) -> Result<Vec<ColSpec>, CheckError> {
    let arc_env = ArcTyEnv::from_slice(env);
    apply_derive_item_arc(prog, &arc_env, cols, item)
}

pub(crate) fn apply_derive_item_arc(
    prog: &Program,
    env: &ArcTyEnv,
    cols: &[ColSpec],
    item: &DeriveItem,
) -> Result<Vec<ColSpec>, CheckError> {
    match item {
        DeriveItem::ColExpr { name, expr } => {
            let (s_ty, r_tags) = check_row_expr_arc(prog, env, cols, expr)?;
            let is_bucketed = is_core_row_expr_coarsened(expr) && valid_bucketed_ty(&s_ty);
            let new_col = ColSpec {
                name: name.clone(),
                ty: s_ty,
                tags: r_tags,
                bucketed: is_bucketed,
                agg_kind: AggKind::Raw,
            };
            if cols.iter().any(|c| c.name == *name) {
                Ok(cols
                    .iter()
                    .map(|c| {
                        if c.name == *name {
                            new_col.clone()
                        } else {
                            c.clone()
                        }
                    })
                    .collect())
            } else {
                let mut out = cols.to_vec();
                out.push(new_col);
                Ok(out)
            }
        }
        DeriveItem::BucketCol {
            name,
            source,
            cuts,
            labels,
        } => match cols.iter().find(|c| c.name == *source) {
            Some(src_col) => {
                if check_bucket_cuts(prog, &src_col.ty, cuts, labels) {
                    let new_col = ColSpec {
                        name: name.clone(),
                        ty: ScalarTy::Text,
                        tags: src_col.tags.remove("untrusted"),
                        bucketed: true,
                        agg_kind: AggKind::Raw,
                    };
                    if cols.iter().any(|c| c.name == *name) {
                        Ok(cols
                            .iter()
                            .map(|c| {
                                if c.name == *name {
                                    new_col.clone()
                                } else {
                                    c.clone()
                                }
                            })
                            .collect())
                    } else {
                        let mut out = cols.to_vec();
                        out.push(new_col);
                        Ok(out)
                    }
                } else {
                    err(format!("invalid cuts/labels in bucketCol '{name}'"))
                }
            }
            None => err(format!("unknown source column '{source}' in bucketCol")),
        },
        DeriveItem::CoarsenCol {
            name,
            source,
            allow,
            ..
        } => match cols.iter().find(|c| c.name == *source) {
            Some(src_col) => {
                let is_text = matches!(&src_col.ty, ScalarTy::Text)
                    || matches!(&src_col.ty, ScalarTy::Option(inner) if matches!(inner.as_ref(), ScalarTy::Text));
                if !is_text {
                    return err(format!(
                        "coarsen requires a Text or Text? column, found {:?} on '{source}'",
                        src_col.ty
                    ));
                }
                if allow.is_empty() {
                    return err("coarsen requires a non-empty allow list");
                }
                let new_col = ColSpec {
                    name: name.clone(),
                    ty: ScalarTy::Text,
                    tags: src_col.tags.remove("untrusted"),
                    bucketed: true,
                    agg_kind: AggKind::Raw,
                };
                if cols.iter().any(|c| c.name == *name) {
                    Ok(cols
                        .iter()
                        .map(|c| {
                            if c.name == *name {
                                new_col.clone()
                            } else {
                                c.clone()
                            }
                        })
                        .collect())
                } else {
                    let mut out = cols.to_vec();
                    out.push(new_col);
                    Ok(out)
                }
            }
            None => err(format!("unknown source column '{source}' in coarsen")),
        },
    }
}

pub(crate) fn row_expr_col_refs(re: &RowExpr) -> Vec<Ident> {
    let mut out = Vec::new();
    let mut stack = vec![re];
    while let Some(cur) = stack.pop() {
        match cur {
            RowExpr::Col(name) => out.push(name.clone()),
            RowExpr::Prim { args, .. } | RowExpr::CallPure { args, .. } => {
                for a in args {
                    stack.push(a);
                }
            }
            RowExpr::IfE {
                cond,
                then_br,
                else_br,
            } => {
                stack.push(cond);
                stack.push(then_br);
                stack.push(else_br);
            }
            RowExpr::Coalesce {
                opt_expr,
                default_expr,
            } => {
                stack.push(opt_expr);
                stack.push(default_expr);
            }
            RowExpr::Lit(_) | RowExpr::OuterVar(_) | RowExpr::ConstRef(_) => {}
        }
    }
    out
}

pub(crate) fn apply_summary_derives_arc(
    prog: &Program,
    env: &ArcTyEnv,
    init_cols: &[ColSpec],
    derives: &[(Ident, RowExpr, AggKind)],
) -> Result<Vec<ColSpec>, CheckError> {
    let mut cols = init_cols.to_vec();
    for (name, re, kind) in derives {
        if *kind == AggKind::GroupKey
            || cols
                .iter()
                .any(|c| c.name == *name && c.agg_kind == AggKind::GroupKey)
        {
            return err(format!(
                "summaryPost cannot manufacture or overwrite groupKey column '{name}'"
            ));
        }
        let (s_ty, r_tags) = check_row_expr_arc(prog, env, &cols, re)?;
        if *kind == AggKind::Blending {
            let ok = row_expr_col_refs(re).iter().all(|u| {
                cols.iter().find(|c| c.name == *u).is_some_and(|uc| {
                    uc.agg_kind == AggKind::Blending
                        || (uc.agg_kind == AggKind::GroupKey && uc.bucketed)
                })
            });
            if !ok {
                return err(format!(
                    "summaryPost blending column '{name}' cannot depend on non-blending inputs"
                ));
            }
        }
        let new_col = ColSpec {
            name: name.clone(),
            ty: s_ty,
            tags: r_tags,
            bucketed: false,
            agg_kind: *kind,
        };
        if let Some(slot) = cols.iter_mut().find(|c| c.name == *name) {
            *slot = new_col;
        } else {
            cols.push(new_col);
        }
    }
    Ok(cols)
}

pub fn apply_window_item(
    cols: &[ColSpec],
    order_tags: &TagSet,
    item: &WindowItem,
) -> Result<Vec<ColSpec>, CheckError> {
    let over_ok = item.over.iter().all(|k| cols.iter().any(|c| c.name == *k));
    let order_ok = item.order.iter().all(|(k, _)| {
        cols.iter()
            .find(|c| c.name == *k)
            .is_some_and(|c| is_ordered_scalar_ty(&base_of_scalar(&c.ty).to_ty()))
    });
    if !over_ok || !order_ok {
        return err(format!(
            "window item '{}' references invalid partition/order columns",
            item.name
        ));
    }
    let over_tags = TagSet::union_list(
        item.over
            .iter()
            .filter_map(|k| cols.iter().find(|c| c.name == *k).map(|c| &c.tags)),
    );
    let ord_key_tags = TagSet::union_list(
        item.order
            .iter()
            .filter_map(|(k, _)| cols.iter().find(|c| c.name == *k).map(|c| &c.tags)),
    );
    let ctx_tags = over_tags.union(&ord_key_tags).union(order_tags);
    let fn_spec: Option<(ScalarTy, TagSet)> = match &item.win_fn {
        WindowFn::RowNumber => Some((ScalarTy::Int, ctx_tags)),
        WindowFn::Rank { col } => cols.iter().find(|c| c.name == *col).and_then(|c| {
            if is_ordered_scalar_ty(&base_of_scalar(&c.ty).to_ty()) {
                Some((ScalarTy::Int, c.tags.union(&ctx_tags)))
            } else {
                None
            }
        }),
        WindowFn::Lag { col, .. } | WindowFn::Lead { col, .. } => cols
            .iter()
            .find(|c| c.name == *col)
            .map(|c| (ensure_option_scalar(&c.ty), c.tags.union(&ctx_tags))),
        WindowFn::RunningSum { col } => cols.iter().find(|c| c.name == *col).and_then(|c| {
            numeric_core_of_scalar(&c.ty).map(|n_ty| (n_ty, c.tags.union(&ctx_tags)))
        }),
        WindowFn::RollingMean { col, window_size } => {
            if window_size.is_zero() {
                None
            } else {
                cols.iter().find(|c| c.name == *col).and_then(|c| {
                    numeric_core_of_scalar(&c.ty).map(|_| {
                        (
                            ScalarTy::Option(Box::new(ScalarTy::Float)),
                            c.tags.union(&ctx_tags),
                        )
                    })
                })
            }
        }
    };
    match fn_spec {
        None => err(format!("ill-typed window function in '{}'", item.name)),
        Some((w_ty, w_tags)) => {
            let new_col = ColSpec {
                name: item.name.clone(),
                ty: w_ty,
                tags: w_tags,
                bucketed: false,
                agg_kind: AggKind::Raw,
            };
            if cols.iter().any(|c| c.name == item.name) {
                Ok(cols
                    .iter()
                    .map(|c| {
                        if c.name == item.name {
                            new_col.clone()
                        } else {
                            c.clone()
                        }
                    })
                    .collect())
            } else {
                let mut out = cols.to_vec();
                out.push(new_col);
                Ok(out)
            }
        }
    }
}

fn apply_derive_items_arc(
    prog: &Program,
    env: &ArcTyEnv,
    init_cols: Vec<ColSpec>,
    items: &[DeriveItem],
) -> Result<Vec<ColSpec>, CheckError> {
    let mut cols = init_cols;
    for item in items {
        cols = apply_derive_item_arc(prog, env, &cols, item)?;
    }
    Ok(cols)
}

fn apply_window_items(
    order_tags: &TagSet,
    init_cols: Vec<ColSpec>,
    items: &[WindowItem],
) -> Result<Vec<ColSpec>, CheckError> {
    let mut cols = init_cols;
    for item in items {
        cols = apply_window_item(&cols, order_tags, item)?;
    }
    Ok(cols)
}

fn fill_gaps_core_out_cols(
    tt: &TableTy,
    t_col: &ColSpec,
    col: &str,
    over: &[Ident],
    fill: &[(Ident, Literal)],
) -> (Vec<ColSpec>, TagSet) {
    let over_tags = TagSet::union_list(over.iter().filter_map(|k| tt.find_col(k).map(|c| &c.tags)));
    let new_row_tags = tt.row_tags.union(&t_col.tags).union(&over_tags);
    let out_cols = tt
        .cols
        .iter()
        .map(|c| {
            if c.name == col || over.contains(&c.name) {
                ColSpec {
                    agg_kind: AggKind::Raw,
                    bucketed: false,
                    ..c.clone()
                }
            } else {
                let is_filled = fill.iter().any(|(fn_, _)| *fn_ == c.name);
                ColSpec {
                    ty: if is_filled {
                        c.ty.clone()
                    } else {
                        ensure_option_scalar(&c.ty)
                    },
                    tags: c.tags.union(&new_row_tags).union(&tt.order_tags),
                    agg_kind: AggKind::Raw,
                    bucketed: false,
                    ..c.clone()
                }
            }
        })
        .collect();
    (out_cols, new_row_tags)
}

fn check_agg_item_list_arc(
    prog: &Program,
    env: &ArcTyEnv,
    in_tt: &TableTy,
    aggs: &[AggItem],
) -> Result<Vec<ColSpec>, CheckError> {
    aggs.iter()
        .map(|a| check_agg_item_arc(prog, env, in_tt, a))
        .collect()
}

#[must_use]
pub fn merge_union_cols(l_cols: &[ColSpec], r_cols: &[ColSpec]) -> Option<Vec<ColSpec>> {
    if l_cols.len() != r_cols.len() {
        return None;
    }
    let mut out = Vec::with_capacity(l_cols.len());
    for (lc, rc) in l_cols.iter().zip(r_cols) {
        if lc.name == rc.name && lc.ty == rc.ty {
            out.push(ColSpec {
                name: lc.name.clone(),
                ty: lc.ty.clone(),
                tags: lc.tags.union(&rc.tags),
                bucketed: lc.bucketed && rc.bucketed,
                agg_kind: AggKind::Raw,
            });
        } else {
            return None;
        }
    }
    Some(out)
}

// ---------------------------------------------------------------------------
// Case Arm Exhaustiveness & Heuristic Join Inference
// ---------------------------------------------------------------------------

fn expected_case_specs(
    prog: &Program,
    scrut_ty: &Ty,
    scrut_tags: &TagSet,
) -> Result<Vec<(Ident, Vec<LTy>)>, CheckError> {
    match scrut_ty {
        Ty::Bool => Ok(vec![
            ("true".to_string(), vec![]),
            ("false".to_string(), vec![]),
        ]),
        Ty::Option(inner) => Ok(vec![
            ("None".to_string(), vec![]),
            (
                "Some".to_string(),
                vec![LTy::new(inner.as_ref().clone(), scrut_tags.clone())],
            ),
        ]),
        Ty::Result { ok_ty, err_ty } => Ok(vec![
            (
                "Ok".to_string(),
                vec![LTy::new(ok_ty.as_ref().clone(), scrut_tags.clone())],
            ),
            (
                "Error".to_string(),
                vec![LTy::new(err_ty.as_ref().clone(), scrut_tags.clone())],
            ),
        ]),
        Ty::Data(d_name) => match prog.find_data(d_name) {
            Some(d_decl) => Ok(d_decl
                .ctors
                .iter()
                .map(|c| {
                    (
                        c.name.clone(),
                        c.fields.iter().map(|f| f.add_tags(scrut_tags)).collect(),
                    )
                })
                .collect()),
            None => err(format!("unknown data type '{d_name}' in Case")),
        },
        _ => err("Case scrutinee must be Bool, Option, Result, or Data"),
    }
}

#[must_use]
pub fn infer_jump_pc(
    prog: &Program,
    target: &str,
    env: &[(Ident, LTy)],
    cur_pc: &TagSet,
    expr: &Expr,
) -> TagSet {
    let arc_env = ArcTyEnv::from_slice(env);
    infer_jump_pc_arc(prog, target, &arc_env, cur_pc, expr)
}

enum JumpPcTask<'a> {
    Eval {
        target: &'a str,
        env: ArcTyEnv,
        cur_pc: TagSet,
        expr: &'a Expr,
    },
    JoinAfterSub {
        outer_target: &'a str,
        env: ArcTyEnv,
        cur_pc: TagSet,
        params: &'a [(Ident, LTy)],
        rhs: &'a Expr,
        body: &'a Expr,
    },
}

pub(crate) fn infer_jump_pc_arc(
    prog: &Program,
    target: &str,
    env: &ArcTyEnv,
    cur_pc: &TagSet,
    expr: &Expr,
) -> TagSet {
    let mut acc_stack = vec![TagSet::empty()];
    let mut tasks = vec![JumpPcTask::Eval {
        target,
        env: env.clone(),
        cur_pc: cur_pc.clone(),
        expr,
    }];
    while let Some(task) = tasks.pop() {
        match task {
            JumpPcTask::Eval {
                target,
                env,
                cur_pc,
                expr,
            } => match expr {
                Expr::Lit(_)
                | Expr::Var(_)
                | Expr::ConstRef(_)
                | Expr::TableLit { .. }
                | Expr::Lam { .. }
                | Expr::App { .. }
                | Expr::Call { .. }
                | Expr::Tuple(_)
                | Expr::Proj { .. }
                | Expr::Ctor { .. }
                | Expr::Prim { .. }
                | Expr::Rel(_)
                | Expr::Host { .. }
                | Expr::Stop { .. }
                | Expr::Fail(_) => {}
                Expr::LetE {
                    name,
                    lty,
                    bound,
                    body,
                } => {
                    let body_env = ArcTyEnv::cons(name.clone(), lty.clone(), env.clone());
                    tasks.push(JumpPcTask::Eval {
                        target,
                        env: body_env,
                        cur_pc: cur_pc.clone(),
                        expr: body,
                    });
                    tasks.push(JumpPcTask::Eval {
                        target,
                        env,
                        cur_pc,
                        expr: bound,
                    });
                }
                Expr::IfE {
                    cond,
                    then_br,
                    else_br,
                } => {
                    let cond_guess = expr_quick_outer_tags_arc(prog, &env, cond);
                    let br_pc = cur_pc.union(&cond_guess);
                    tasks.push(JumpPcTask::Eval {
                        target,
                        env: env.clone(),
                        cur_pc: br_pc.clone(),
                        expr: else_br,
                    });
                    tasks.push(JumpPcTask::Eval {
                        target,
                        env,
                        cur_pc: br_pc,
                        expr: then_br,
                    });
                }
                Expr::CaseE { scrut, arms } => {
                    let scrut_guess = expr_quick_outer_tags_arc(prog, &env, scrut);
                    let arm_pc = cur_pc.union(&scrut_guess);
                    for a in arms.iter().rev() {
                        tasks.push(JumpPcTask::Eval {
                            target,
                            env: env.clone(),
                            cur_pc: arm_pc.clone(),
                            expr: &a.body,
                        });
                    }
                }
                Expr::Join {
                    label,
                    params,
                    rhs,
                    body,
                } => {
                    if label != target {
                        tasks.push(JumpPcTask::JoinAfterSub {
                            outer_target: target,
                            env: env.clone(),
                            cur_pc: cur_pc.clone(),
                            params,
                            rhs,
                            body,
                        });
                        tasks.push(JumpPcTask::Eval {
                            target: label,
                            env,
                            cur_pc,
                            expr: body,
                        });
                        acc_stack.push(TagSet::empty());
                    }
                }
                Expr::Jump { label, .. } => {
                    if label == target
                        && let Some(acc) = acc_stack.last_mut()
                    {
                        *acc = acc.union(&cur_pc);
                    }
                }
            },
            JumpPcTask::JoinAfterSub {
                outer_target,
                env,
                cur_pc,
                params,
                rhs,
                body,
            } => {
                let Some(sub_pc) = acc_stack.pop() else {
                    unreachable!("acc_stack balanced");
                };
                let rhs_env = env.extend_slice(params);
                let rhs_pc = cur_pc.union(&sub_pc);
                tasks.push(JumpPcTask::Eval {
                    target: outer_target,
                    env: rhs_env,
                    cur_pc: rhs_pc,
                    expr: rhs,
                });
                tasks.push(JumpPcTask::Eval {
                    target: outer_target,
                    env,
                    cur_pc,
                    expr: body,
                });
            }
        }
    }
    acc_stack.pop().unwrap_or_default()
}

fn expr_quick_outer_tags_arc(prog: &Program, env: &ArcTyEnv, expr: &Expr) -> TagSet {
    expr_quick_outer_tags_worklist(prog, vec![(env.clone(), expr)])
}

fn expr_quick_outer_tags_worklist(prog: &Program, mut stack: Vec<(ArcTyEnv, &Expr)>) -> TagSet {
    let mut acc = TagSet::empty();
    while let Some((env, expr)) = stack.pop() {
        match expr {
            Expr::Lit(_)
            | Expr::TableLit { .. }
            | Expr::Lam { .. }
            | Expr::Tuple(_)
            | Expr::Rel(_)
            | Expr::Stop { .. }
            | Expr::Fail(_) => {}
            Expr::Var(x) => {
                if let Some(lty) = env.lookup(x) {
                    acc = acc.union(&lty.tags);
                }
            }
            Expr::ConstRef(c) => {
                if let Some(d) = prog.find_const(c) {
                    acc = acc.union(&d.lty.tags);
                }
            }
            Expr::LetE {
                name,
                lty,
                bound,
                body,
            } => {
                let body_env = ArcTyEnv::cons(name.clone(), lty.clone(), env.clone());
                stack.push((body_env, body));
                stack.push((env, bound));
            }
            Expr::IfE {
                cond,
                then_br,
                else_br,
            } => {
                stack.push((env.clone(), else_br));
                stack.push((env.clone(), then_br));
                stack.push((env, cond));
            }
            Expr::CaseE { scrut, .. } => {
                stack.push((env, scrut));
            }
            Expr::App { fn_expr, args } => {
                if let Expr::Var(fv) = fn_expr.as_ref()
                    && let Some(LTy {
                        ty: Ty::Fn { ret, .. },
                        ..
                    }) = env.lookup(fv)
                {
                    acc = acc.union(&ret.tags);
                }
                for a in args {
                    stack.push((env.clone(), a));
                }
                stack.push((env, fn_expr));
            }
            Expr::Call { fn_name, args } => {
                if let Some(d) = prog.find_fun(fn_name) {
                    acc = acc.union(&d.ret.tags);
                }
                for a in args {
                    stack.push((env.clone(), a));
                }
            }
            Expr::Join { rhs, body, .. } => {
                stack.push((env.clone(), body));
                stack.push((env, rhs));
            }
            Expr::Jump { args, .. } | Expr::Ctor { args, .. } | Expr::Host { args, .. } => {
                for a in args {
                    stack.push((env.clone(), a));
                }
            }
            Expr::Proj { tup, .. } => {
                stack.push((env, tup));
            }
            Expr::Prim { op, args } => {
                if matches!(
                    op,
                    PrimOp::SomeVal(_)
                        | PrimOp::OkVal(_)
                        | PrimOp::ErrVal(_)
                        | PrimOp::ListLit(_)
                        | PrimOp::MapLit { .. }
                        | PrimOp::TableConcat(_)
                        | PrimOp::UpcastLTy(_)
                ) {
                    for a in args {
                        stack.push((env.clone(), a));
                    }
                } else {
                    acc = acc.union(&expr_quick_tags_list_arc(prog, &env, args));
                }
            }
        }
    }
    acc
}

fn expr_quick_tags_list_arc(prog: &Program, env: &ArcTyEnv, exprs: &[Expr]) -> TagSet {
    let stack = exprs.iter().map(|e| (env.clone(), e)).collect();
    expr_quick_tags_worklist(prog, stack)
}

fn expr_quick_tags_worklist(prog: &Program, mut stack: Vec<(ArcTyEnv, &Expr)>) -> TagSet {
    let mut acc = TagSet::empty();
    while let Some((env, expr)) = stack.pop() {
        match expr {
            Expr::Lit(_)
            | Expr::TableLit { .. }
            | Expr::Lam { .. }
            | Expr::Rel(_)
            | Expr::Stop { .. }
            | Expr::Fail(_) => {}
            Expr::Var(x) => {
                if let Some(lty) = env.lookup(x) {
                    acc = acc.union(&prog.lty_full_tags(lty));
                }
            }
            Expr::ConstRef(c) => {
                if let Some(d) = prog.find_const(c) {
                    acc = acc.union(&prog.lty_full_tags(&d.lty));
                }
            }
            Expr::LetE {
                name,
                lty,
                bound,
                body,
            } => {
                let body_env = ArcTyEnv::cons(name.clone(), lty.clone(), env.clone());
                stack.push((body_env, body));
                stack.push((env, bound));
            }
            Expr::IfE {
                cond,
                then_br,
                else_br,
            } => {
                stack.push((env.clone(), else_br));
                stack.push((env.clone(), then_br));
                stack.push((env, cond));
            }
            Expr::CaseE { scrut, .. } => {
                stack.push((env, scrut));
            }
            Expr::App { fn_expr, args } => {
                for a in args {
                    stack.push((env.clone(), a));
                }
                stack.push((env, fn_expr));
            }
            Expr::Call { fn_name, args } => {
                if let Some(d) = prog.find_fun(fn_name) {
                    acc = acc.union(&prog.lty_full_tags(&d.ret));
                }
                for a in args {
                    stack.push((env.clone(), a));
                }
            }
            Expr::Join { rhs, body, .. } => {
                stack.push((env.clone(), body));
                stack.push((env, rhs));
            }
            Expr::Jump { args, .. }
            | Expr::Tuple(args)
            | Expr::Ctor { args, .. }
            | Expr::Prim { args, .. }
            | Expr::Host { args, .. } => {
                for a in args {
                    stack.push((env.clone(), a));
                }
            }
            Expr::Proj { tup, .. } => {
                stack.push((env, tup));
            }
        }
    }
    acc
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PlanTy {
    Table(TableTy),
    Dynamic(TagSet),
}

impl PlanTy {
    #[must_use]
    pub fn to_lty(&self, pc: &TagSet) -> LTy {
        match self {
            Self::Table(tt) => {
                let tt_out = TableTy {
                    row_tags: tt.row_tags.union(pc),
                    order_tags: tt.order_tags.union(pc),
                    ..tt.clone()
                };
                LTy::new(Ty::Table(tt_out), pc.clone())
            }
            Self::Dynamic(ts) => LTy::new(Ty::DynamicTable(ts.union(pc)), pc.clone()),
        }
    }
}

enum InferBuild<'a> {
    If(TagSet),
    CaseArms(usize, TagSet),
    App(TagSet),
    Tuple(usize, TagSet),
    Proj(&'a BigInt, TagSet),
    Prim(&'a PrimOp, usize, TagSet),
    Host(&'a HostOp, usize, TagSet),
    PlanSourceExpr(TagSet),
    PlanSourceDB(&'a TableTy, TagSet),
    PlanJoin {
        kind: JoinKind,
        on: &'a JoinOn,
        suffixes: &'a Option<(String, String)>,
        cur_pc: TagSet,
    },
    PlanUnion(TagSet),
    PlanShuffle(TagSet),
    PlanUnary(&'a Plan, ArcTyEnv, TagSet),
}

enum InferTask<'a> {
    Expr {
        env: ArcTyEnv,
        jenv: ArcJoinEnv,
        cur_pc: TagSet,
        skip_labels: Arc<Vec<Ident>>,
        expr: &'a Expr,
    },
    Plan {
        env: ArcTyEnv,
        cur_pc: TagSet,
        skip_labels: Arc<Vec<Ident>>,
        plan: &'a Plan,
    },
    JoinAfterRhs {
        env: ArcTyEnv,
        jenv: ArcJoinEnv,
        cur_pc: TagSet,
        skip_labels: Arc<Vec<Ident>>,
        body: &'a Expr,
    },
    Finish(InferBuild<'a>),
}

fn infer_branch_lty_arc(
    prog: &Program,
    env: &ArcTyEnv,
    jenv: &ArcJoinEnv,
    cur_pc: &TagSet,
    skip_labels: Arc<Vec<Ident>>,
    expr: &Expr,
) -> Option<LTy> {
    let mut tasks = vec![InferTask::Expr {
        env: env.clone(),
        jenv: jenv.clone(),
        cur_pc: cur_pc.clone(),
        skip_labels,
        expr,
    }];
    let mut vals: Vec<Option<LTy>> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            InferTask::Expr {
                env,
                jenv,
                cur_pc,
                skip_labels,
                expr,
            } => match expr {
                Expr::Lit(v) => vals.push(check_literal(prog, &cur_pc, v).ok()),
                Expr::Var(x) => vals.push(env.lookup(x).map(|l| l.add_tags(&cur_pc))),
                Expr::ConstRef(c) => {
                    vals.push(prog.find_const(c).map(|d| d.lty.add_tags(&cur_pc)));
                }
                Expr::LetE {
                    name, lty, body, ..
                } => {
                    let next_env = ArcTyEnv::cons(name.clone(), lty.add_tags(&cur_pc), env);
                    tasks.push(InferTask::Expr {
                        env: next_env,
                        jenv,
                        cur_pc,
                        skip_labels,
                        expr: body,
                    });
                }
                Expr::IfE {
                    cond,
                    then_br,
                    else_br,
                } => {
                    let br_pc = cur_pc.union(&expr_quick_outer_tags_arc(prog, &env, cond));
                    tasks.push(InferTask::Finish(InferBuild::If(br_pc.clone())));
                    tasks.push(InferTask::Expr {
                        env: env.clone(),
                        jenv: jenv.clone(),
                        cur_pc: br_pc.clone(),
                        skip_labels: Arc::clone(&skip_labels),
                        expr: else_br,
                    });
                    tasks.push(InferTask::Expr {
                        env,
                        jenv,
                        cur_pc: br_pc,
                        skip_labels,
                        expr: then_br,
                    });
                }
                Expr::CaseE { scrut, arms } => {
                    let arm_pc = cur_pc.union(&expr_quick_outer_tags_arc(prog, &env, scrut));
                    tasks.push(InferTask::Finish(InferBuild::CaseArms(
                        arms.len(),
                        arm_pc.clone(),
                    )));
                    for arm in arms.iter().rev() {
                        tasks.push(InferTask::Expr {
                            env: env.clone(),
                            jenv: jenv.clone(),
                            cur_pc: arm_pc.clone(),
                            skip_labels: Arc::clone(&skip_labels),
                            expr: &arm.body,
                        });
                    }
                }
                Expr::Lam {
                    params, pc, ret, ..
                } => vals.push(Some(LTy::new(
                    Ty::Fn {
                        params: params.iter().map(|(_, l)| l.clone()).collect(),
                        pc: pc.clone(),
                        ret: Box::new(ret.clone()),
                    },
                    cur_pc,
                ))),
                Expr::Call { fn_name, .. } => {
                    vals.push(prog.find_fun(fn_name).map(|d| d.ret.add_tags(&cur_pc)));
                }
                Expr::App { fn_expr, .. } => {
                    tasks.push(InferTask::Finish(InferBuild::App(cur_pc.clone())));
                    tasks.push(InferTask::Expr {
                        env,
                        jenv,
                        cur_pc,
                        skip_labels,
                        expr: fn_expr,
                    });
                }
                Expr::Join {
                    label,
                    params,
                    rhs,
                    body,
                } => {
                    let sub_env = env.extend_slice(params);
                    let mut next_skip_vec = Vec::with_capacity(skip_labels.len() + 1);
                    next_skip_vec.push(label.clone());
                    next_skip_vec.extend(skip_labels.iter().cloned());
                    let next_skip = Arc::new(next_skip_vec);
                    tasks.push(InferTask::JoinAfterRhs {
                        env,
                        jenv: jenv.clone(),
                        cur_pc: cur_pc.clone(),
                        skip_labels: Arc::clone(&next_skip),
                        body,
                    });
                    tasks.push(InferTask::Expr {
                        env: sub_env,
                        jenv,
                        cur_pc,
                        skip_labels: next_skip,
                        expr: rhs,
                    });
                }
                Expr::Jump { label, .. } => {
                    if skip_labels.contains(label) {
                        vals.push(None);
                    } else {
                        vals.push(jenv.lookup(label).map(|sig| sig.ret_lty.clone()));
                    }
                }
                Expr::Tuple(es) => {
                    tasks.push(InferTask::Finish(InferBuild::Tuple(
                        es.len(),
                        cur_pc.clone(),
                    )));
                    for e in es.iter().rev() {
                        tasks.push(InferTask::Expr {
                            env: env.clone(),
                            jenv: jenv.clone(),
                            cur_pc: cur_pc.clone(),
                            skip_labels: Arc::clone(&skip_labels),
                            expr: e,
                        });
                    }
                }
                Expr::Proj { tup, idx } => {
                    tasks.push(InferTask::Finish(InferBuild::Proj(idx, cur_pc.clone())));
                    tasks.push(InferTask::Expr {
                        env,
                        jenv,
                        cur_pc,
                        skip_labels,
                        expr: tup,
                    });
                }
                Expr::Ctor {
                    type_name, args, ..
                } => vals.push(Some(LTy::new(
                    Ty::Data(type_name.clone()),
                    expr_quick_tags_list_arc(prog, &env, args).union(&cur_pc),
                ))),
                Expr::TableLit { schema, .. } => {
                    vals.push(Some(LTy::new(Ty::Table(schema.clone()), cur_pc)));
                }
                Expr::Prim { op, args } => {
                    tasks.push(InferTask::Finish(InferBuild::Prim(
                        op,
                        args.len(),
                        cur_pc.clone(),
                    )));
                    for e in args.iter().rev() {
                        tasks.push(InferTask::Expr {
                            env: env.clone(),
                            jenv: jenv.clone(),
                            cur_pc: cur_pc.clone(),
                            skip_labels: Arc::clone(&skip_labels),
                            expr: e,
                        });
                    }
                }
                Expr::Rel(plan) => {
                    tasks.push(InferTask::Plan {
                        env,
                        cur_pc,
                        skip_labels,
                        plan,
                    });
                }
                Expr::Host { op, args } => {
                    tasks.push(InferTask::Finish(InferBuild::Host(
                        op,
                        args.len(),
                        cur_pc.clone(),
                    )));
                    for e in args.iter().rev() {
                        tasks.push(InferTask::Expr {
                            env: env.clone(),
                            jenv: jenv.clone(),
                            cur_pc: cur_pc.clone(),
                            skip_labels: Arc::clone(&skip_labels),
                            expr: e,
                        });
                    }
                }
                Expr::Stop { .. } | Expr::Fail(_) => vals.push(Some(LTy::new(Ty::Unit, cur_pc))),
            },
            InferTask::JoinAfterRhs {
                env,
                jenv,
                cur_pc,
                skip_labels,
                body,
            } => {
                let Some(rhs_opt) = vals.pop() else {
                    unreachable!("stack balanced");
                };
                if rhs_opt.is_some() {
                    vals.push(rhs_opt);
                } else {
                    tasks.push(InferTask::Expr {
                        env,
                        jenv,
                        cur_pc,
                        skip_labels,
                        expr: body,
                    });
                }
            }
            InferTask::Plan {
                env,
                cur_pc,
                skip_labels,
                plan,
            } => match plan {
                Plan::SourceExpr(e) => {
                    tasks.push(InferTask::Finish(InferBuild::PlanSourceExpr(
                        cur_pc.clone(),
                    )));
                    tasks.push(InferTask::Expr {
                        env,
                        jenv: ArcJoinEnv::empty(),
                        cur_pc,
                        skip_labels,
                        expr: e,
                    });
                }
                Plan::SourceDB { cap, schema, .. } => {
                    tasks.push(InferTask::Finish(InferBuild::PlanSourceDB(
                        schema,
                        cur_pc.clone(),
                    )));
                    tasks.push(InferTask::Expr {
                        env,
                        jenv: ArcJoinEnv::empty(),
                        cur_pc,
                        skip_labels,
                        expr: cap,
                    });
                }
                Plan::Join {
                    kind,
                    left,
                    right,
                    on,
                    suffixes,
                } => {
                    tasks.push(InferTask::Finish(InferBuild::PlanJoin {
                        kind: *kind,
                        on,
                        suffixes,
                        cur_pc: cur_pc.clone(),
                    }));
                    tasks.push(InferTask::Plan {
                        env: env.clone(),
                        cur_pc: cur_pc.clone(),
                        skip_labels: Arc::clone(&skip_labels),
                        plan: right,
                    });
                    tasks.push(InferTask::Plan {
                        env,
                        cur_pc,
                        skip_labels,
                        plan: left,
                    });
                }
                Plan::Union { left, right } => {
                    tasks.push(InferTask::Finish(InferBuild::PlanUnion(cur_pc.clone())));
                    tasks.push(InferTask::Plan {
                        env: env.clone(),
                        cur_pc: cur_pc.clone(),
                        skip_labels: Arc::clone(&skip_labels),
                        plan: right,
                    });
                    tasks.push(InferTask::Plan {
                        env,
                        cur_pc,
                        skip_labels,
                        plan: left,
                    });
                }
                Plan::Shuffle { input, seed } => {
                    tasks.push(InferTask::Finish(InferBuild::PlanShuffle(cur_pc.clone())));
                    tasks.push(InferTask::Expr {
                        env: env.clone(),
                        jenv: ArcJoinEnv::empty(),
                        cur_pc: cur_pc.clone(),
                        skip_labels: Arc::clone(&skip_labels),
                        expr: seed,
                    });
                    tasks.push(InferTask::Plan {
                        env,
                        cur_pc,
                        skip_labels,
                        plan: input,
                    });
                }
                Plan::Select { input, .. }
                | Plan::Drop { input, .. }
                | Plan::Rename { input, .. }
                | Plan::Derive { input, .. }
                | Plan::Filter { input, .. }
                | Plan::Distinct { input, .. }
                | Plan::DedupeBy { input, .. }
                | Plan::Sort { input, .. }
                | Plan::Limit { input, .. }
                | Plan::GroupBy { input, .. }
                | Plan::Summarize { input, .. }
                | Plan::SummaryPost { input, .. }
                | Plan::SuppressSmallGroups { input, .. }
                | Plan::SuppressSmallCells { input, .. }
                | Plan::Window { input, .. }
                | Plan::FillGaps { input, .. }
                | Plan::PivotWider { input, .. }
                | Plan::Unnest { input, .. }
                | Plan::PivotLonger { input, .. }
                | Plan::Crosstab { input, .. }
                | Plan::Redact { input, .. }
                | Plan::Pseudonymize { input, .. } => {
                    tasks.push(InferTask::Finish(InferBuild::PlanUnary(
                        plan,
                        env.clone(),
                        cur_pc.clone(),
                    )));
                    tasks.push(InferTask::Plan {
                        env,
                        cur_pc,
                        skip_labels,
                        plan: input,
                    });
                }
            },
            InferTask::Finish(build) => match build {
                InferBuild::If(br_pc) => {
                    let (Some(e_opt), Some(t_opt)) = (vals.pop(), vals.pop()) else {
                        unreachable!("stack balanced");
                    };
                    let res = match (t_opt, e_opt) {
                        (Some(l1), Some(l2)) => {
                            Some(LTy::new(l1.ty, l1.tags.union(&l2.tags).union(&br_pc)))
                        }
                        (Some(l1), None) => Some(l1.add_tags(&br_pc)),
                        (None, Some(l2)) => Some(l2.add_tags(&br_pc)),
                        (None, None) => None,
                    };
                    vals.push(res);
                }
                InferBuild::CaseArms(n, arm_pc) => {
                    let arm_opts = vals.split_off(vals.len() - n);
                    let mut acc: Option<LTy> = None;
                    for cur in arm_opts.into_iter().rev() {
                        acc = match (cur, acc) {
                            (Some(l1), Some(l2)) => {
                                Some(LTy::new(l1.ty, l1.tags.union(&l2.tags).union(&arm_pc)))
                            }
                            (Some(l1), None) => Some(l1.add_tags(&arm_pc)),
                            (None, Some(l2)) => Some(l2.add_tags(&arm_pc)),
                            (None, None) => None,
                        };
                    }
                    vals.push(acc);
                }
                InferBuild::App(cur_pc) => {
                    let Some(fn_opt) = vals.pop() else {
                        unreachable!("stack balanced");
                    };
                    let res = match fn_opt {
                        Some(LTy {
                            ty: Ty::Fn { ref ret, .. },
                            tags: f_ts,
                        }) => Some(ret.add_tags(&cur_pc.union(&f_ts))),
                        _ => None,
                    };
                    vals.push(res);
                }
                InferBuild::Tuple(n, cur_pc) => {
                    let opts = vals.split_off(vals.len() - n);
                    let res = opts
                        .into_iter()
                        .collect::<Option<Vec<LTy>>>()
                        .map(|ls| LTy::new(Ty::Tuple(ls), cur_pc));
                    vals.push(res);
                }
                InferBuild::Proj(idx, cur_pc) => {
                    let Some(tup_opt) = vals.pop() else {
                        unreachable!("stack balanced");
                    };
                    let res = match tup_opt {
                        Some(LTy {
                            ty: Ty::Tuple(ref ls),
                            tags: t_ts,
                        }) => idx
                            .to_usize()
                            .and_then(|i| ls.get(i))
                            .map(|e| e.add_tags(&t_ts.union(&cur_pc))),
                        _ => None,
                    };
                    vals.push(res);
                }
                InferBuild::Prim(op, n, cur_pc) => {
                    let opts = vals.split_off(vals.len() - n);
                    let res = opts
                        .into_iter()
                        .collect::<Option<Vec<LTy>>>()
                        .and_then(|ltys| check_prim_op(prog, &cur_pc, op, &ltys).ok());
                    vals.push(res);
                }
                InferBuild::Host(op, n, cur_pc) => {
                    let opts = vals.split_off(vals.len() - n);
                    let res = opts
                        .into_iter()
                        .collect::<Option<Vec<LTy>>>()
                        .and_then(|ltys| check_host_op(prog, &cur_pc, true, op, &ltys).ok());
                    vals.push(res);
                }
                InferBuild::PlanSourceExpr(cur_pc) => {
                    let Some(e_opt) = vals.pop() else {
                        unreachable!("stack balanced");
                    };
                    let res = e_opt.and_then(|lty| {
                        let extra = lty.tags.union(&cur_pc);
                        let tt = lty.ty.into_table()?;
                        Some(
                            PlanTy::Table(TableTy {
                                row_tags: tt.row_tags.union(&extra),
                                order_tags: tt.order_tags.union(&extra),
                                ..tt
                            })
                            .to_lty(&cur_pc),
                        )
                    });
                    vals.push(res);
                }
                InferBuild::PlanSourceDB(schema, cur_pc) => {
                    let Some(cap_opt) = vals.pop() else {
                        unreachable!("stack balanced");
                    };
                    let extra = match cap_opt {
                        Some(l) => l.tags.union(&cur_pc),
                        None => cur_pc.clone(),
                    };
                    vals.push(Some(
                        PlanTy::Table(TableTy {
                            row_tags: schema.row_tags.union(&extra),
                            order_tags: schema.order_tags.union(&extra),
                            ..schema.clone()
                        })
                        .to_lty(&cur_pc),
                    ));
                }
                InferBuild::PlanJoin {
                    kind,
                    on,
                    suffixes,
                    cur_pc,
                } => {
                    let (Some(r_opt), Some(l_opt)) = (vals.pop(), vals.pop()) else {
                        unreachable!("stack balanced");
                    };
                    let res = (|| {
                        let l_tt = l_opt?.ty.into_table()?;
                        let r_tt = r_opt?.ty.into_table()?;
                        let key_pairs = resolve_join_pairs(&l_tt, &r_tt, on).ok()?;
                        let joined_cols =
                            build_joined_cols(kind, &l_tt.cols, &r_tt.cols, on, suffixes).ok()?;
                        let on_tags =
                            TagSet::union_owned(key_pairs.iter().map(|(lc, rc)| {
                                prog.col_full_tags(lc).union(&prog.col_full_tags(rc))
                            }));
                        let new_order_tags = match kind {
                            JoinKind::Semi | JoinKind::Anti => l_tt.order_tags,
                            _ => l_tt.order_tags.union(&r_tt.order_tags),
                        };
                        Some(
                            PlanTy::Table(TableTy {
                                cols: joined_cols,
                                row_tags: l_tt.row_tags.union(&r_tt.row_tags).union(&on_tags),
                                order_tags: new_order_tags,
                                ..TableTy::default()
                            })
                            .to_lty(&cur_pc),
                        )
                    })();
                    vals.push(res);
                }
                InferBuild::PlanUnion(cur_pc) => {
                    let (Some(r_opt), Some(l_opt)) = (vals.pop(), vals.pop()) else {
                        unreachable!("stack balanced");
                    };
                    let res = (|| {
                        let l_tt = l_opt?.ty.into_table()?;
                        let r_tt = r_opt?.ty.into_table()?;
                        let out_cols = merge_union_cols(&l_tt.cols, &r_tt.cols)?;
                        Some(
                            PlanTy::Table(TableTy {
                                cols: out_cols,
                                row_tags: l_tt.row_tags.union(&r_tt.row_tags),
                                order_tags: l_tt.order_tags.union(&r_tt.order_tags),
                                ..TableTy::default()
                            })
                            .to_lty(&cur_pc),
                        )
                    })();
                    vals.push(res);
                }
                InferBuild::PlanShuffle(cur_pc) => {
                    let (Some(seed_opt), Some(in_opt)) = (vals.pop(), vals.pop()) else {
                        unreachable!("stack balanced");
                    };
                    let res = (|| {
                        let tt = in_opt?.ty.into_table()?;
                        let seed_lty = seed_opt?;
                        Some(
                            PlanTy::Table(TableTy {
                                cols: tt
                                    .cols
                                    .into_iter()
                                    .map(|c| ColSpec {
                                        agg_kind: AggKind::Raw,
                                        ..c
                                    })
                                    .collect(),
                                row_tags: tt.row_tags,
                                order_tags: seed_lty.tags.union(&cur_pc),
                                ..TableTy::default()
                            })
                            .to_lty(&cur_pc),
                        )
                    })();
                    vals.push(res);
                }
                InferBuild::PlanUnary(plan, env, cur_pc) => {
                    let Some(in_opt) = vals.pop() else {
                        unreachable!("stack balanced");
                    };
                    let res = in_opt
                        .and_then(|l| l.ty.into_table())
                        .and_then(|tt| infer_quick_plan_unary_step(prog, &env, &cur_pc, plan, tt));
                    vals.push(res);
                }
            },
        }
    }
    vals.pop().flatten()
}

fn infer_quick_plan_unary_step(
    prog: &Program,
    env: &ArcTyEnv,
    cur_pc: &TagSet,
    plan: &Plan,
    tt: TableTy,
) -> Option<LTy> {
    match plan {
        Plan::Select { cols, .. } => {
            let out_cols = cols
                .iter()
                .filter_map(|n| {
                    tt.find_col(n).map(|c| ColSpec {
                        agg_kind: AggKind::Raw,
                        ..c.clone()
                    })
                })
                .collect();
            Some(
                PlanTy::Table(TableTy {
                    cols: out_cols,
                    row_tags: tt.row_tags,
                    order_tags: tt.order_tags,
                    ..TableTy::default()
                })
                .to_lty(cur_pc),
            )
        }
        Plan::Drop { cols, .. } => {
            let out_cols = tt
                .cols
                .into_iter()
                .filter(|c| !cols.contains(&c.name))
                .map(|c| ColSpec {
                    agg_kind: AggKind::Raw,
                    ..c
                })
                .collect();
            Some(
                PlanTy::Table(TableTy {
                    cols: out_cols,
                    row_tags: tt.row_tags,
                    order_tags: tt.order_tags,
                    ..TableTy::default()
                })
                .to_lty(cur_pc),
            )
        }
        Plan::Rename { pairs, .. } => {
            let out_cols = tt
                .cols
                .into_iter()
                .map(|c| match pairs.iter().find(|(_, old_n)| *old_n == c.name) {
                    Some((new_n, _)) => ColSpec {
                        name: new_n.clone(),
                        agg_kind: AggKind::Raw,
                        ..c
                    },
                    None => ColSpec {
                        agg_kind: AggKind::Raw,
                        ..c
                    },
                })
                .collect();
            Some(
                PlanTy::Table(TableTy {
                    cols: out_cols,
                    row_tags: tt.row_tags,
                    order_tags: tt.order_tags,
                    ..TableTy::default()
                })
                .to_lty(cur_pc),
            )
        }
        Plan::Derive { items, .. } => {
            let raw_cols: Vec<ColSpec> = tt
                .cols
                .into_iter()
                .map(|c| ColSpec {
                    agg_kind: AggKind::Raw,
                    ..c
                })
                .collect();
            let out_cols = apply_derive_items_arc(prog, env, raw_cols, items).ok()?;
            Some(
                PlanTy::Table(TableTy {
                    cols: out_cols,
                    row_tags: tt.row_tags,
                    order_tags: tt.order_tags,
                    ..TableTy::default()
                })
                .to_lty(cur_pc),
            )
        }
        Plan::Filter { pred, .. } => {
            let p_tags = check_row_expr_arc(prog, env, &tt.cols, pred)
                .map(|(_, ts)| ts)
                .unwrap_or_default();
            Some(
                PlanTy::Table(TableTy {
                    cols: tt
                        .cols
                        .into_iter()
                        .map(|c| ColSpec {
                            agg_kind: AggKind::Raw,
                            ..c
                        })
                        .collect(),
                    row_tags: tt.row_tags.union(&p_tags),
                    order_tags: tt.order_tags,
                    ..TableTy::default()
                })
                .to_lty(cur_pc),
            )
        }
        Plan::Distinct { cols, .. } => {
            let key_names: Vec<Ident> = if cols.is_empty() {
                tt.col_names()
            } else {
                cols.clone()
            };
            let key_tags = TagSet::union_owned(
                key_names
                    .iter()
                    .filter_map(|k| tt.find_col(k).map(|c| prog.col_full_tags(c))),
            );
            let ord_dep = if key_names.len() == tt.cols.len() {
                TagSet::empty()
            } else {
                tt.order_tags.clone()
            };
            Some(
                PlanTy::Table(TableTy {
                    cols: tt
                        .cols
                        .into_iter()
                        .map(|c| ColSpec {
                            agg_kind: AggKind::Raw,
                            ..c
                        })
                        .collect(),
                    row_tags: tt.row_tags.union(&key_tags).union(&ord_dep),
                    order_tags: tt.order_tags,
                    ..TableTy::default()
                })
                .to_lty(cur_pc),
            )
        }
        Plan::DedupeBy { keys, order_by, .. } => {
            let key_tags = TagSet::union_owned(
                keys.iter()
                    .filter_map(|k| tt.find_col(k).map(|c| prog.col_full_tags(c))),
            );
            let ord_tags = TagSet::union_owned(
                order_by
                    .iter()
                    .filter_map(|(k, _)| tt.find_col(k).map(|c| prog.col_full_tags(c))),
            );
            Some(
                PlanTy::Table(TableTy {
                    cols: tt
                        .cols
                        .into_iter()
                        .map(|c| ColSpec {
                            agg_kind: AggKind::Raw,
                            ..c
                        })
                        .collect(),
                    row_tags: tt
                        .row_tags
                        .union(&key_tags)
                        .union(&ord_tags)
                        .union(&tt.order_tags),
                    order_tags: tt.order_tags,
                    ..TableTy::default()
                })
                .to_lty(cur_pc),
            )
        }
        Plan::Sort { keys, .. } => {
            let sort_key_tags = TagSet::union_owned(
                keys.iter()
                    .filter_map(|(k, _)| tt.find_col(k).map(|c| prog.col_full_tags(c))),
            );
            Some(
                PlanTy::Table(TableTy {
                    cols: tt
                        .cols
                        .into_iter()
                        .map(|c| ColSpec {
                            agg_kind: AggKind::Raw,
                            ..c
                        })
                        .collect(),
                    row_tags: tt.row_tags,
                    order_tags: tt.order_tags.union(&sort_key_tags),
                    ..TableTy::default()
                })
                .to_lty(cur_pc),
            )
        }
        Plan::Limit { .. } => {
            let row_tags = tt.row_tags.union(&tt.order_tags);
            Some(
                PlanTy::Table(TableTy {
                    cols: tt
                        .cols
                        .into_iter()
                        .map(|c| ColSpec {
                            agg_kind: AggKind::Raw,
                            ..c
                        })
                        .collect(),
                    row_tags,
                    order_tags: tt.order_tags,
                    ..TableTy::default()
                })
                .to_lty(cur_pc),
            )
        }
        Plan::GroupBy { keys, .. } => {
            let key_tags = TagSet::union_owned(
                keys.iter()
                    .filter_map(|k| tt.find_col(k).map(|c| prog.col_full_tags(c))),
            );
            let out_cols = tt
                .cols
                .into_iter()
                .map(|c| {
                    let agg_kind = if keys.contains(&c.name) {
                        AggKind::GroupKey
                    } else {
                        AggKind::Raw
                    };
                    ColSpec { agg_kind, ..c }
                })
                .collect();
            Some(
                PlanTy::Table(TableTy {
                    cols: out_cols,
                    row_tags: tt.row_tags.union(&key_tags),
                    order_tags: tt.order_tags,
                    grouped_by: Some(keys.clone()),
                    summarized: false,
                    distinct_by: None,
                })
                .to_lty(cur_pc),
            )
        }
        Plan::Summarize {
            aggs, distinct_key, ..
        } => {
            let group_keys = tt.grouped_by.clone().unwrap_or_default();
            let dk_tags = distinct_key
                .as_deref()
                .and_then(|dk| tt.find_col(dk).map(|c| prog.col_full_tags(c)))
                .unwrap_or_default();
            let key_cols: Vec<ColSpec> = tt
                .cols
                .iter()
                .filter(|c| group_keys.contains(&c.name))
                .map(|c| ColSpec {
                    agg_kind: AggKind::GroupKey,
                    ..c.clone()
                })
                .collect();
            let agg_cols = check_agg_item_list_arc(prog, env, &tt, aggs).ok()?;
            let mut cols = key_cols;
            cols.extend(agg_cols);
            Some(
                PlanTy::Table(TableTy {
                    cols,
                    row_tags: tt.row_tags.union(&dk_tags),
                    order_tags: TagSet::empty(),
                    grouped_by: Some(group_keys),
                    summarized: true,
                    distinct_by: distinct_key.clone(),
                })
                .to_lty(cur_pc),
            )
        }
        Plan::SummaryPost { derives, drops, .. } => {
            let mut cols = tt.cols;
            for (n, re, kind) in derives {
                let (s_ty, r_tags) = check_row_expr_arc(prog, env, &cols, re)
                    .unwrap_or((ScalarTy::Unit, TagSet::empty()));
                let nc = ColSpec {
                    name: n.clone(),
                    ty: s_ty,
                    tags: r_tags,
                    bucketed: false,
                    agg_kind: *kind,
                };
                if let Some(slot) = cols.iter_mut().find(|c| c.name == *n) {
                    *slot = nc;
                } else {
                    cols.push(nc);
                }
            }
            let out_cols = cols
                .into_iter()
                .filter(|c| !drops.contains(&c.name))
                .collect();
            Some(
                PlanTy::Table(TableTy {
                    cols: out_cols,
                    ..tt
                })
                .to_lty(cur_pc),
            )
        }
        Plan::SuppressSmallGroups { .. } => {
            let raw_key_tags = TagSet::union_owned(
                tt.cols
                    .iter()
                    .filter(|c| c.agg_kind == AggKind::GroupKey && !c.bucketed)
                    .map(|c| prog.col_full_tags(c)),
            );
            let out_cols = tt
                .cols
                .into_iter()
                .map(|c| match c.agg_kind {
                    AggKind::GroupKey => {
                        if c.bucketed {
                            ColSpec {
                                tags: cur_pc.clone(),
                                agg_kind: AggKind::Raw,
                                ..c
                            }
                        } else {
                            ColSpec {
                                agg_kind: AggKind::Raw,
                                ..c
                            }
                        }
                    }
                    AggKind::Blending => ColSpec {
                        tags: cur_pc.clone(),
                        agg_kind: AggKind::Raw,
                        ..c
                    },
                    AggKind::NonBlending | AggKind::Raw => ColSpec {
                        agg_kind: AggKind::Raw,
                        ..c
                    },
                })
                .collect();
            Some(
                PlanTy::Table(TableTy {
                    cols: out_cols,
                    row_tags: raw_key_tags.union(cur_pc),
                    order_tags: tt.order_tags,
                    ..TableTy::default()
                })
                .to_lty(cur_pc),
            )
        }
        Plan::Window { items, .. } => {
            let raw_cols: Vec<ColSpec> = tt
                .cols
                .into_iter()
                .map(|c| ColSpec {
                    agg_kind: AggKind::Raw,
                    ..c
                })
                .collect();
            let out_cols =
                apply_window_items(&tt.row_tags.union(&tt.order_tags), raw_cols, items).ok()?;
            Some(
                PlanTy::Table(TableTy {
                    cols: out_cols,
                    row_tags: tt.row_tags,
                    order_tags: tt.order_tags,
                    ..TableTy::default()
                })
                .to_lty(cur_pc),
            )
        }
        Plan::FillGaps {
            col, over, fill, ..
        } => {
            let t_col = tt.find_col(col)?;
            let (out_cols, new_row_tags) = fill_gaps_core_out_cols(&tt, t_col, col, over, fill);
            Some(
                PlanTy::Table(TableTy {
                    cols: out_cols,
                    row_tags: new_row_tags,
                    order_tags: TagSet::empty(),
                    ..TableTy::default()
                })
                .to_lty(cur_pc),
            )
        }
        Plan::PivotWider {
            names_from,
            values_from,
            static_cols,
            ..
        } => {
            let n_col = tt.find_col(names_from)?;
            let v_col = tt.find_col(values_from)?;
            let id_cols: Vec<ColSpec> = tt
                .cols
                .iter()
                .filter(|c| c.name != *names_from && c.name != *values_from)
                .map(|c| ColSpec {
                    agg_kind: AggKind::Raw,
                    ..c.clone()
                })
                .collect();
            let id_tags = TagSet::union_list(id_cols.iter().map(|c| &c.tags));
            let new_row_tags = tt.row_tags.union(&n_col.tags).union(&id_tags);
            let cell_tags = n_col
                .tags
                .union(&v_col.tags)
                .union(&new_row_tags)
                .union(&tt.order_tags);
            let mut cols = id_cols;
            cols.extend(static_cols.iter().map(|sc| ColSpec {
                name: sc.clone(),
                ty: v_col.ty.clone(),
                tags: cell_tags.clone(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            }));
            Some(
                PlanTy::Table(TableTy {
                    cols,
                    row_tags: new_row_tags,
                    order_tags: TagSet::empty(),
                    ..TableTy::default()
                })
                .to_lty(cur_pc),
            )
        }
        Plan::Crosstab {
            rows_col,
            cols_col,
            values_col,
            ..
        } => {
            let r_col = tt.find_col(rows_col)?;
            let c_col = tt.find_col(cols_col)?;
            let v_col = tt.find_col(values_col)?;
            let dt_tags = tt
                .row_tags
                .union(&tt.order_tags)
                .union(&r_col.tags)
                .union(&c_col.tags)
                .union(&v_col.tags)
                .union(cur_pc);
            Some(PlanTy::Dynamic(dt_tags).to_lty(cur_pc))
        }
        Plan::Redact { col, .. } => {
            let out_cols = tt
                .cols
                .into_iter()
                .map(|c| {
                    if c.name == *col {
                        ColSpec {
                            ty: ScalarTy::Text,
                            tags: c.tags.structurally_cleared(&c.tags).union(cur_pc),
                            bucketed: false,
                            agg_kind: AggKind::Raw,
                            ..c
                        }
                    } else {
                        ColSpec {
                            agg_kind: AggKind::Raw,
                            ..c
                        }
                    }
                })
                .collect();
            Some(
                PlanTy::Table(TableTy {
                    cols: out_cols,
                    row_tags: tt.row_tags,
                    order_tags: tt.order_tags,
                    ..TableTy::default()
                })
                .to_lty(cur_pc),
            )
        }
        Plan::Unnest { col, .. } => unnest_table_ty(tt, col)
            .ok()
            .map(|out| PlanTy::Table(out).to_lty(cur_pc)),
        Plan::PivotLonger {
            cols,
            names_to,
            values_to,
            value_ty,
            value_tags,
            ..
        } => {
            let mut out_cols: Vec<ColSpec> = tt
                .cols
                .into_iter()
                .filter(|c| !cols.contains(&c.name))
                .map(|c| ColSpec {
                    agg_kind: AggKind::Raw,
                    ..c
                })
                .collect();
            out_cols.push(ColSpec {
                name: names_to.clone(),
                ty: ScalarTy::Text,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            });
            out_cols.push(ColSpec {
                name: values_to.clone(),
                ty: value_ty.clone(),
                tags: value_tags.clone(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            });
            Some(
                PlanTy::Table(TableTy {
                    cols: out_cols,
                    row_tags: tt.row_tags,
                    order_tags: tt.order_tags,
                    ..TableTy::default()
                })
                .to_lty(cur_pc),
            )
        }
        Plan::Pseudonymize { col, clears, .. } => {
            let clear_set = TagSet::of_list(clears.clone());
            let out_cols = tt
                .cols
                .into_iter()
                .map(|c| {
                    if c.name == *col {
                        ColSpec {
                            ty: ScalarTy::Text,
                            tags: c.tags.structurally_cleared(&clear_set).union(cur_pc),
                            bucketed: false,
                            agg_kind: AggKind::Raw,
                            ..c
                        }
                    } else {
                        ColSpec {
                            agg_kind: AggKind::Raw,
                            ..c
                        }
                    }
                })
                .collect();
            Some(
                PlanTy::Table(TableTy {
                    cols: out_cols,
                    row_tags: tt.row_tags,
                    order_tags: tt.order_tags,
                    ..TableTy::default()
                })
                .to_lty(cur_pc),
            )
        }
        _ => unreachable!("non-unary plans handled by infer_branch_lty_arc"),
    }
}

fn infer_join_ret_lty_arc(
    prog: &Program,
    env: &ArcTyEnv,
    jenv: &ArcJoinEnv,
    cur_pc: &TagSet,
    skip_label: &Ident,
    rhs: &Expr,
    body: &Expr,
) -> Option<LTy> {
    let skip = Arc::new(vec![skip_label.clone()]);
    infer_branch_lty_arc(prog, env, jenv, cur_pc, Arc::clone(&skip), rhs)
        .or_else(|| infer_branch_lty_arc(prog, env, jenv, cur_pc, skip, body))
}

// ---------------------------------------------------------------------------
// Mutual Static Checker for `Expr` and `Plan` (100% Iterative Heap Stack)
// ---------------------------------------------------------------------------

enum CheckedIr {
    LTy(LTy),
    PlanTy(PlanTy),
}

impl CheckedIr {
    fn into_lty(self) -> LTy {
        match self {
            Self::LTy(l) => l,
            Self::PlanTy(_) => unreachable!("expected CheckedIr::LTy"),
        }
    }

    fn into_plan_ty(self) -> PlanTy {
        match self {
            Self::PlanTy(p) => p,
            Self::LTy(_) => unreachable!("expected CheckedIr::PlanTy"),
        }
    }
}

enum CheckTask<'a> {
    Expr {
        env: ArcTyEnv,
        jenv: ArcJoinEnv,
        pc: TagSet,
        expr: &'a Expr,
        verified_nfj: bool,
    },
    Plan {
        env: ArcTyEnv,
        pc: TagSet,
        plan: &'a Plan,
        verified_nfj: bool,
    },
    LetAfterBound {
        name: &'a Ident,
        decl_lty: &'a LTy,
        env: ArcTyEnv,
        jenv: ArcJoinEnv,
        pc: TagSet,
        body: &'a Expr,
        verified_nfj: bool,
    },
    IfAfterCond {
        env: ArcTyEnv,
        jenv: ArcJoinEnv,
        pc: TagSet,
        then_br: &'a Expr,
        else_br: &'a Expr,
        verified_nfj: bool,
    },
    FinishIf {
        br_pc: TagSet,
    },
    CaseAfterScrut {
        env: ArcTyEnv,
        jenv: ArcJoinEnv,
        pc: TagSet,
        arms: &'a [CaseArm],
        verified_nfj: bool,
    },
    CaseArmStep {
        env: ArcTyEnv,
        jenv: ArcJoinEnv,
        arm_pc: TagSet,
        specs: Arc<Vec<(Ident, Vec<LTy>)>>,
        arm: &'a CaseArm,
        verified_nfj: bool,
    },
    FinishCase {
        n_arms: usize,
        arm_pc: TagSet,
    },
    FinishLam {
        params: &'a [(Ident, LTy)],
        fn_pc: &'a TagSet,
        ret_lty: &'a LTy,
        outer_pc: TagSet,
    },
    FinishApp {
        n_args: usize,
        pc: TagSet,
    },
    FinishCall {
        fn_name: &'a Ident,
        n_args: usize,
        pc: TagSet,
    },
    JoinAfterPass1 {
        label: &'a Ident,
        params: &'a [(Ident, LTy)],
        env: ArcTyEnv,
        jenv: ArcJoinEnv,
        pc: TagSet,
        join_pc: TagSet,
        ret_lty: LTy,
        rhs: &'a Expr,
        body: &'a Expr,
        verified_nfj: bool,
    },
    JoinAfterPass2 {
        label: &'a Ident,
        final_ret: LTy,
    },
    FinishJump {
        label: &'a Ident,
        n_args: usize,
        jenv: ArcJoinEnv,
        pc: TagSet,
    },
    FinishTuple {
        n_elems: usize,
        pc: TagSet,
    },
    FinishProj {
        idx: &'a BigInt,
        pc: TagSet,
    },
    FinishCtor {
        type_name: &'a Ident,
        ctor_name: &'a Ident,
        n_args: usize,
        pc: TagSet,
    },
    FinishPrim {
        op: &'a PrimOp,
        sanitized: bool,
        n_args: usize,
        pc: TagSet,
    },
    FinishRel {
        pc: TagSet,
    },
    FinishHost {
        op: &'a HostOp,
        sanitized: bool,
        n_args: usize,
        pc: TagSet,
    },
    FinishStopDetail {
        pc: TagSet,
    },
    FinishFail {
        pc: TagSet,
    },
    FinishSourceExpr {
        pc: TagSet,
    },
    FinishSourceDB {
        schema: &'a TableTy,
        pc: TagSet,
    },
    FinishPlanJoin {
        kind: JoinKind,
        on: &'a JoinOn,
        suffixes: &'a Option<(String, String)>,
    },
    FinishPlanUnion,
    FinishPlanShuffle {
        pc: TagSet,
    },
    FinishPlanPseudo {
        col: &'a Ident,
        clears: &'a [Ident],
        pc: TagSet,
    },
    FinishPlanUnary {
        stage: &'a Plan,
        env: ArcTyEnv,
        pc: TagSet,
    },
}

fn check_ir_iter(
    prog: &Program,
    in_spec: bool,
    init: CheckTask<'_>,
) -> Result<CheckedIr, CheckError> {
    let mut tasks = vec![init];
    let mut vals: Vec<CheckedIr> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            CheckTask::Expr {
                env,
                jenv,
                pc,
                expr,
                verified_nfj,
            } => match expr {
                Expr::Lit(v) => vals.push(CheckedIr::LTy(check_literal(prog, &pc, v)?)),
                Expr::Var(name) => match env.lookup(name) {
                    Some(lty) => vals.push(CheckedIr::LTy(lty.add_tags(&pc))),
                    None => return err(format!("unbound variable '{name}'")),
                },
                Expr::ConstRef(name) => match prog.find_const(name) {
                    Some(c_decl) => vals.push(CheckedIr::LTy(c_decl.lty.add_tags(&pc))),
                    None => return err(format!("unknown constant '{name}'")),
                },
                Expr::LetE {
                    name,
                    lty: decl_lty,
                    bound,
                    body,
                } => {
                    if !valid_lty(prog, decl_lty) {
                        return err(format!("invalid type annotation on let '{name}'"));
                    }
                    if !verified_nfj && !no_free_jumps(&[], bound) {
                        return err(format!(
                            "non-tail jump inside bound expression of let '{name}'"
                        ));
                    }
                    tasks.push(CheckTask::LetAfterBound {
                        name,
                        decl_lty,
                        env: env.clone(),
                        jenv,
                        pc: pc.clone(),
                        body,
                        verified_nfj,
                    });
                    tasks.push(CheckTask::Expr {
                        env,
                        jenv: ArcJoinEnv::empty(),
                        pc,
                        expr: bound,
                        verified_nfj: true,
                    });
                }
                Expr::IfE {
                    cond,
                    then_br,
                    else_br,
                } => {
                    if !verified_nfj && !no_free_jumps(&[], cond) {
                        return err("non-tail jump inside if condition");
                    }
                    tasks.push(CheckTask::IfAfterCond {
                        env: env.clone(),
                        jenv,
                        pc: pc.clone(),
                        then_br,
                        else_br,
                        verified_nfj,
                    });
                    tasks.push(CheckTask::Expr {
                        env,
                        jenv: ArcJoinEnv::empty(),
                        pc,
                        expr: cond,
                        verified_nfj: true,
                    });
                }
                Expr::CaseE { scrut, arms } => {
                    if !verified_nfj && !no_free_jumps(&[], scrut) {
                        return err("non-tail jump inside case scrutinee");
                    }
                    tasks.push(CheckTask::CaseAfterScrut {
                        env: env.clone(),
                        jenv,
                        pc: pc.clone(),
                        arms,
                        verified_nfj,
                    });
                    tasks.push(CheckTask::Expr {
                        env,
                        jenv: ArcJoinEnv::empty(),
                        pc,
                        expr: scrut,
                        verified_nfj: true,
                    });
                }
                Expr::Lam {
                    params,
                    pc: fn_pc,
                    ret: ret_lty,
                    body,
                } => {
                    let p_names: Vec<Ident> = params.iter().map(|(n, _)| n.clone()).collect();
                    if !distinct_idents(&p_names)
                        || !params.iter().all(|(_, l)| valid_lty(prog, l))
                        || !valid_tag_set(prog, fn_pc)
                        || !valid_lty(prog, ret_lty)
                    {
                        return err("invalid lambda parameter or return types");
                    }
                    if !verified_nfj && !no_free_jumps(&[], body) {
                        return err("lambda cannot jump to enclosing outer join point");
                    }
                    if !fn_pc.is_subset(&ret_lty.effective_tags()) {
                        return err("lambda caller pc bound must be reflected in return type tags");
                    }
                    let body_env = env.extend_slice(params);
                    tasks.push(CheckTask::FinishLam {
                        params,
                        fn_pc,
                        ret_lty,
                        outer_pc: pc,
                    });
                    tasks.push(CheckTask::Expr {
                        env: body_env,
                        jenv: ArcJoinEnv::empty(),
                        pc: fn_pc.clone(),
                        expr: body,
                        verified_nfj: true,
                    });
                }
                Expr::App { fn_expr, args } => {
                    if !verified_nfj && (!no_free_jumps(&[], fn_expr) || !no_free_jumps_list(args))
                    {
                        return err("non-tail jump in function application");
                    }
                    tasks.push(CheckTask::FinishApp {
                        n_args: args.len(),
                        pc: pc.clone(),
                    });
                    for arg in args.iter().rev() {
                        tasks.push(CheckTask::Expr {
                            env: env.clone(),
                            jenv: ArcJoinEnv::empty(),
                            pc: pc.clone(),
                            expr: arg,
                            verified_nfj: true,
                        });
                    }
                    tasks.push(CheckTask::Expr {
                        env,
                        jenv: ArcJoinEnv::empty(),
                        pc,
                        expr: fn_expr,
                        verified_nfj: true,
                    });
                }
                Expr::Call { fn_name, args } => {
                    if !verified_nfj && !no_free_jumps_list(args) {
                        return err("non-tail jump in call arguments");
                    }
                    tasks.push(CheckTask::FinishCall {
                        fn_name,
                        n_args: args.len(),
                        pc: pc.clone(),
                    });
                    for arg in args.iter().rev() {
                        tasks.push(CheckTask::Expr {
                            env: env.clone(),
                            jenv: ArcJoinEnv::empty(),
                            pc: pc.clone(),
                            expr: arg,
                            verified_nfj: true,
                        });
                    }
                }
                Expr::Join {
                    label,
                    params,
                    rhs,
                    body,
                } => {
                    let p_names: Vec<Ident> = params.iter().map(|(n, _)| n.clone()).collect();
                    if !distinct_idents(&p_names) || !params.iter().all(|(_, l)| valid_lty(prog, l))
                    {
                        return err(format!("invalid parameters on join point '{label}'"));
                    }
                    let guess1 = pc.union(&infer_jump_pc_arc(prog, label, &env, &pc, body));
                    let rhs_env = env.extend_slice(params);
                    let join_pc =
                        guess1.union(&infer_jump_pc_arc(prog, label, &rhs_env, &guess1, rhs));
                    let Some(cand_ret_lty) =
                        infer_join_ret_lty_arc(prog, &rhs_env, &jenv, &join_pc, label, rhs, body)
                    else {
                        return err(format!(
                            "could not determine return type of join point '{label}'"
                        ));
                    };
                    let ret_lty = cand_ret_lty.add_tags(&join_pc);
                    if !valid_lty(prog, &ret_lty) {
                        return err(format!("invalid inferred return type for join '{label}'"));
                    }
                    let sig = JoinSig {
                        params: params.clone(),
                        join_pc: join_pc.clone(),
                        ret_lty: ret_lty.clone(),
                    };
                    let jenv_next = ArcJoinEnv::cons(label.clone(), sig, jenv.clone());
                    tasks.push(CheckTask::JoinAfterPass1 {
                        label,
                        params,
                        env: env.clone(),
                        jenv,
                        pc: pc.clone(),
                        join_pc: join_pc.clone(),
                        ret_lty,
                        rhs,
                        body,
                        verified_nfj,
                    });
                    tasks.push(CheckTask::Expr {
                        env,
                        jenv: jenv_next.clone(),
                        pc,
                        expr: body,
                        verified_nfj,
                    });
                    tasks.push(CheckTask::Expr {
                        env: rhs_env,
                        jenv: jenv_next,
                        pc: join_pc,
                        expr: rhs,
                        verified_nfj,
                    });
                }
                Expr::Jump { label, args } => {
                    if !verified_nfj && !no_free_jumps_list(args) {
                        return err("non-tail jump inside jump arguments");
                    }
                    tasks.push(CheckTask::FinishJump {
                        label,
                        n_args: args.len(),
                        jenv,
                        pc: pc.clone(),
                    });
                    for arg in args.iter().rev() {
                        tasks.push(CheckTask::Expr {
                            env: env.clone(),
                            jenv: ArcJoinEnv::empty(),
                            pc: pc.clone(),
                            expr: arg,
                            verified_nfj: true,
                        });
                    }
                }
                Expr::Tuple(elems) => {
                    if !verified_nfj && !no_free_jumps_list(elems) {
                        return err("non-tail jump inside tuple");
                    }
                    tasks.push(CheckTask::FinishTuple {
                        n_elems: elems.len(),
                        pc: pc.clone(),
                    });
                    for elem in elems.iter().rev() {
                        tasks.push(CheckTask::Expr {
                            env: env.clone(),
                            jenv: ArcJoinEnv::empty(),
                            pc: pc.clone(),
                            expr: elem,
                            verified_nfj: true,
                        });
                    }
                }
                Expr::Proj { tup, idx } => {
                    if !verified_nfj && !no_free_jumps(&[], tup) {
                        return err("non-tail jump inside tuple projection");
                    }
                    tasks.push(CheckTask::FinishProj {
                        idx,
                        pc: pc.clone(),
                    });
                    tasks.push(CheckTask::Expr {
                        env,
                        jenv: ArcJoinEnv::empty(),
                        pc,
                        expr: tup,
                        verified_nfj: true,
                    });
                }
                Expr::Ctor {
                    type_name,
                    ctor_name,
                    args,
                } => {
                    if !verified_nfj && !no_free_jumps_list(args) {
                        return err("non-tail jump inside constructor arguments");
                    }
                    tasks.push(CheckTask::FinishCtor {
                        type_name,
                        ctor_name,
                        n_args: args.len(),
                        pc: pc.clone(),
                    });
                    for arg in args.iter().rev() {
                        tasks.push(CheckTask::Expr {
                            env: env.clone(),
                            jenv: ArcJoinEnv::empty(),
                            pc: pc.clone(),
                            expr: arg,
                            verified_nfj: true,
                        });
                    }
                }
                Expr::TableLit { schema, rows } => {
                    if !valid_table_ty(prog, schema)
                        || schema.summarized
                        || schema.grouped_by.is_some()
                        || schema.distinct_by.is_some()
                    {
                        return err("invalid TableTy in tableLit");
                    }
                    if !schema
                        .cols
                        .iter()
                        .all(|c| !c.bucketed && c.agg_kind == AggKind::Raw)
                    {
                        return err(
                            "tableLit columns must have bucketed = false and aggKind = raw",
                        );
                    }
                    if !rows.iter().all(|r| check_row_lit(prog, &schema.cols, r)) {
                        return err("tableLit row cells do not match declared TableTy");
                    }
                    let out_schema = TableTy {
                        row_tags: schema.row_tags.union(&pc),
                        order_tags: schema.order_tags.union(&pc),
                        ..schema.clone()
                    };
                    vals.push(CheckedIr::LTy(LTy::new(Ty::Table(out_schema), pc)));
                }
                Expr::Prim { op, args } => {
                    if !verified_nfj && !no_free_jumps_list(args) {
                        return err("non-tail jump inside primitive arguments");
                    }
                    tasks.push(CheckTask::FinishPrim {
                        op,
                        sanitized: matches!(args.get(1), Some(Expr::Lit(Literal::Bool(true)))),
                        n_args: args.len(),
                        pc: pc.clone(),
                    });
                    for arg in args.iter().rev() {
                        tasks.push(CheckTask::Expr {
                            env: env.clone(),
                            jenv: ArcJoinEnv::empty(),
                            pc: pc.clone(),
                            expr: arg,
                            verified_nfj: true,
                        });
                    }
                }
                Expr::Rel(plan) => {
                    if !verified_nfj && !no_free_jumps_plan(plan) {
                        return err("non-tail jump inside relational plan");
                    }
                    tasks.push(CheckTask::FinishRel { pc: pc.clone() });
                    tasks.push(CheckTask::Plan {
                        env,
                        pc,
                        plan,
                        verified_nfj: true,
                    });
                }
                Expr::Host { op, args } => {
                    if !verified_nfj && !no_free_jumps_list(args) {
                        return err("non-tail jump inside host arguments");
                    }
                    tasks.push(CheckTask::FinishHost {
                        op,
                        sanitized: matches!(args.get(4), Some(Expr::Lit(Literal::Bool(true)))),
                        n_args: args.len(),
                        pc: pc.clone(),
                    });
                    for arg in args.iter().rev() {
                        tasks.push(CheckTask::Expr {
                            env: env.clone(),
                            jenv: ArcJoinEnv::empty(),
                            pc: pc.clone(),
                            expr: arg,
                            verified_nfj: true,
                        });
                    }
                }
                Expr::Stop { detail, .. } => match detail {
                    None => vals.push(CheckedIr::LTy(LTy::new(Ty::Unit, pc))),
                    Some(d) => {
                        if !verified_nfj && !no_free_jumps(&[], d) {
                            return err("non-tail jump inside stop detail");
                        }
                        tasks.push(CheckTask::FinishStopDetail { pc: pc.clone() });
                        tasks.push(CheckTask::Expr {
                            env,
                            jenv: ArcJoinEnv::empty(),
                            pc,
                            expr: d,
                            verified_nfj: true,
                        });
                    }
                },
                Expr::Fail(msg) => {
                    if !in_spec {
                        return err(
                            "Fail is only permitted inside spec functions (test/example/promise)",
                        );
                    }
                    if !verified_nfj && !no_free_jumps(&[], msg) {
                        return err("non-tail jump inside fail message");
                    }
                    tasks.push(CheckTask::FinishFail { pc: pc.clone() });
                    tasks.push(CheckTask::Expr {
                        env,
                        jenv: ArcJoinEnv::empty(),
                        pc,
                        expr: msg,
                        verified_nfj: true,
                    });
                }
            },
            CheckTask::Plan {
                env,
                pc,
                plan,
                verified_nfj,
            } => match plan {
                Plan::SourceExpr(e) => {
                    tasks.push(CheckTask::FinishSourceExpr { pc: pc.clone() });
                    tasks.push(CheckTask::Expr {
                        env,
                        jenv: ArcJoinEnv::empty(),
                        pc,
                        expr: e,
                        verified_nfj,
                    });
                }
                Plan::SourceDB { cap, schema, .. } => {
                    tasks.push(CheckTask::FinishSourceDB {
                        schema,
                        pc: pc.clone(),
                    });
                    tasks.push(CheckTask::Expr {
                        env,
                        jenv: ArcJoinEnv::empty(),
                        pc,
                        expr: cap,
                        verified_nfj,
                    });
                }
                Plan::Join {
                    kind,
                    left,
                    right,
                    on,
                    suffixes,
                } => {
                    tasks.push(CheckTask::FinishPlanJoin {
                        kind: *kind,
                        on,
                        suffixes,
                    });
                    tasks.push(CheckTask::Plan {
                        env: env.clone(),
                        pc: pc.clone(),
                        plan: right,
                        verified_nfj,
                    });
                    tasks.push(CheckTask::Plan {
                        env,
                        pc,
                        plan: left,
                        verified_nfj,
                    });
                }
                Plan::Union { left, right } => {
                    tasks.push(CheckTask::FinishPlanUnion);
                    tasks.push(CheckTask::Plan {
                        env: env.clone(),
                        pc: pc.clone(),
                        plan: right,
                        verified_nfj,
                    });
                    tasks.push(CheckTask::Plan {
                        env,
                        pc,
                        plan: left,
                        verified_nfj,
                    });
                }
                Plan::Shuffle { input, seed } => {
                    tasks.push(CheckTask::FinishPlanShuffle { pc: pc.clone() });
                    tasks.push(CheckTask::Expr {
                        env: env.clone(),
                        jenv: ArcJoinEnv::empty(),
                        pc: pc.clone(),
                        expr: seed,
                        verified_nfj,
                    });
                    tasks.push(CheckTask::Plan {
                        env,
                        pc,
                        plan: input,
                        verified_nfj,
                    });
                }
                Plan::Pseudonymize {
                    input,
                    col,
                    secret,
                    version: _,
                    clears,
                } => {
                    tasks.push(CheckTask::FinishPlanPseudo {
                        col,
                        clears,
                        pc: pc.clone(),
                    });
                    tasks.push(CheckTask::Expr {
                        env: env.clone(),
                        jenv: ArcJoinEnv::empty(),
                        pc: pc.clone(),
                        expr: secret,
                        verified_nfj,
                    });
                    tasks.push(CheckTask::Plan {
                        env,
                        pc,
                        plan: input,
                        verified_nfj,
                    });
                }
                Plan::Select { input, .. }
                | Plan::Drop { input, .. }
                | Plan::Rename { input, .. }
                | Plan::Derive { input, .. }
                | Plan::Filter { input, .. }
                | Plan::Distinct { input, .. }
                | Plan::DedupeBy { input, .. }
                | Plan::Sort { input, .. }
                | Plan::Limit { input, .. }
                | Plan::GroupBy { input, .. }
                | Plan::Summarize { input, .. }
                | Plan::SummaryPost { input, .. }
                | Plan::SuppressSmallGroups { input, .. }
                | Plan::SuppressSmallCells { input, .. }
                | Plan::Window { input, .. }
                | Plan::FillGaps { input, .. }
                | Plan::PivotWider { input, .. }
                | Plan::Unnest { input, .. }
                | Plan::PivotLonger { input, .. }
                | Plan::Crosstab { input, .. }
                | Plan::Redact { input, .. } => {
                    tasks.push(CheckTask::FinishPlanUnary {
                        stage: plan,
                        env: env.clone(),
                        pc: pc.clone(),
                    });
                    tasks.push(CheckTask::Plan {
                        env,
                        pc,
                        plan: input,
                        verified_nfj,
                    });
                }
            },
            CheckTask::LetAfterBound {
                name,
                decl_lty,
                env,
                jenv,
                pc,
                body,
                verified_nfj,
            } => {
                let Some(b_lty) = vals.pop().map(CheckedIr::into_lty) else {
                    unreachable!("stack balanced");
                };
                if !lty_subtype(&b_lty, decl_lty) {
                    return err(format!("let '{name}' bound type mismatch"));
                }
                let next_env = ArcTyEnv::cons(name.clone(), decl_lty.add_tags(&pc), env);
                tasks.push(CheckTask::Expr {
                    env: next_env,
                    jenv,
                    pc,
                    expr: body,
                    verified_nfj,
                });
            }
            CheckTask::IfAfterCond {
                env,
                jenv,
                pc,
                then_br,
                else_br,
                verified_nfj,
            } => {
                let Some(cond_lty) = vals.pop().map(CheckedIr::into_lty) else {
                    unreachable!("stack balanced");
                };
                if cond_lty.ty != Ty::Bool {
                    return err("if condition must have type Bool");
                }
                let br_pc = pc.union(&cond_lty.tags);
                tasks.push(CheckTask::FinishIf {
                    br_pc: br_pc.clone(),
                });
                tasks.push(CheckTask::Expr {
                    env: env.clone(),
                    jenv: jenv.clone(),
                    pc: br_pc.clone(),
                    expr: else_br,
                    verified_nfj,
                });
                tasks.push(CheckTask::Expr {
                    env,
                    jenv,
                    pc: br_pc,
                    expr: then_br,
                    verified_nfj,
                });
            }
            CheckTask::FinishIf { br_pc } => {
                let (Some(e_lty), Some(t_lty)) = (
                    vals.pop().map(CheckedIr::into_lty),
                    vals.pop().map(CheckedIr::into_lty),
                ) else {
                    unreachable!("stack balanced");
                };
                if t_lty.ty == e_lty.ty {
                    vals.push(CheckedIr::LTy(LTy::new(
                        t_lty.ty,
                        t_lty.tags.union(&e_lty.tags).union(&br_pc),
                    )));
                } else {
                    return err("if branches have mismatched structural types");
                }
            }
            CheckTask::CaseAfterScrut {
                env,
                jenv,
                pc,
                arms,
                verified_nfj,
            } => {
                let Some(scrut_lty) = vals.pop().map(CheckedIr::into_lty) else {
                    unreachable!("stack balanced");
                };
                let scrut_tags = scrut_lty.tags.clone();
                let arm_pc = pc.union(&scrut_tags);
                let specs = Arc::new(expected_case_specs(prog, &scrut_lty.ty, &scrut_tags)?);
                let arm_ctors: Vec<Ident> = arms.iter().map(|a| a.ctor.clone()).collect();
                if !distinct_idents(&arm_ctors) || arms.len() != specs.len() {
                    return err("case arms must be exhaustive and duplicate-free");
                }
                tasks.push(CheckTask::FinishCase {
                    n_arms: arms.len(),
                    arm_pc: arm_pc.clone(),
                });
                for arm in arms.iter().rev() {
                    tasks.push(CheckTask::CaseArmStep {
                        env: env.clone(),
                        jenv: jenv.clone(),
                        arm_pc: arm_pc.clone(),
                        specs: Arc::clone(&specs),
                        arm,
                        verified_nfj,
                    });
                }
            }
            CheckTask::CaseArmStep {
                env,
                jenv,
                arm_pc,
                specs,
                arm,
                verified_nfj,
            } => {
                let Some((_, field_ltys)) = specs.iter().find(|(sn, _)| *sn == arm.ctor) else {
                    return err(format!("unexpected constructor '{}' in Case", arm.ctor));
                };
                if !distinct_idents(&arm.binders) || arm.binders.len() != field_ltys.len() {
                    return err(format!(
                        "case arm '{}' binder count or duplicate mismatch",
                        arm.ctor
                    ));
                }
                let arm_bindings: Vec<(Ident, LTy)> = arm
                    .binders
                    .iter()
                    .cloned()
                    .zip(field_ltys.iter().map(|f| f.add_tags(&arm_pc)))
                    .collect();
                let arm_env = env.extend_slice(&arm_bindings);
                tasks.push(CheckTask::Expr {
                    env: arm_env,
                    jenv,
                    pc: arm_pc,
                    expr: &arm.body,
                    verified_nfj,
                });
            }
            CheckTask::FinishCase { n_arms, arm_pc } => {
                let arm_ltys: Vec<LTy> = vals
                    .split_off(vals.len() - n_arms)
                    .into_iter()
                    .map(CheckedIr::into_lty)
                    .collect();
                let Some((first_lty, rest_ltys)) = arm_ltys.split_first() else {
                    return err("empty case arms");
                };
                if rest_ltys.iter().all(|l| l.ty == first_lty.ty) {
                    let union_arm_tags = TagSet::union_list(arm_ltys.iter().map(|l| &l.tags));
                    vals.push(CheckedIr::LTy(LTy::new(
                        first_lty.ty.clone(),
                        union_arm_tags.union(&arm_pc),
                    )));
                } else {
                    return err("case arms have mismatched return types");
                }
            }
            CheckTask::FinishLam {
                params,
                fn_pc,
                ret_lty,
                outer_pc,
            } => {
                let Some(body_lty) = vals.pop().map(CheckedIr::into_lty) else {
                    unreachable!("stack balanced");
                };
                if lty_subtype(&body_lty, ret_lty) {
                    vals.push(CheckedIr::LTy(LTy::new(
                        Ty::Fn {
                            params: params.iter().map(|(_, l)| l.clone()).collect(),
                            pc: fn_pc.clone(),
                            ret: Box::new(ret_lty.clone()),
                        },
                        outer_pc,
                    )));
                } else {
                    return err("lambda body type/tags do not match declared return LTy");
                }
            }
            CheckTask::FinishApp { n_args, pc } => {
                let arg_ltys: Vec<LTy> = vals
                    .split_off(vals.len() - n_args)
                    .into_iter()
                    .map(CheckedIr::into_lty)
                    .collect();
                let Some(fn_lty) = vals.pop().map(CheckedIr::into_lty) else {
                    unreachable!("stack balanced");
                };
                match &fn_lty.ty {
                    Ty::Fn {
                        params: param_ltys,
                        pc: fn_pc,
                        ret: ret_lty,
                    } => {
                        let call_pc = pc.union(&fn_lty.tags);
                        if !call_pc.is_subset(fn_pc) {
                            return err("caller pc / closure taint exceeds function pc bound");
                        } else if arg_ltys.len() != param_ltys.len() {
                            return err("closure call arity mismatch");
                        } else if !arg_ltys
                            .iter()
                            .zip(param_ltys)
                            .all(|(a, p)| lty_subtype(a, p))
                        {
                            return err("closure call argument type/tag mismatch");
                        }
                        vals.push(CheckedIr::LTy(ret_lty.add_tags(&call_pc)));
                    }
                    _ => return err("application target is not a function"),
                }
            }
            CheckTask::FinishCall {
                fn_name,
                n_args,
                pc,
            } => {
                let arg_ltys: Vec<LTy> = vals
                    .split_off(vals.len() - n_args)
                    .into_iter()
                    .map(CheckedIr::into_lty)
                    .collect();
                match prog.find_fun(fn_name) {
                    Some(f_decl) => {
                        if f_decl.kind.is_spec() && !in_spec {
                            return err(format!(
                                "ordinary function cannot call spec function '{fn_name}'"
                            ));
                        } else if !pc.is_subset(&f_decl.pc) {
                            return err(format!("caller pc exceeds function '{fn_name}' pc bound"));
                        } else if arg_ltys.len() != f_decl.params.len() {
                            return err(format!("call to '{fn_name}' arity mismatch"));
                        } else if !arg_ltys
                            .iter()
                            .zip(&f_decl.params)
                            .all(|(a, (_, p))| lty_subtype(a, p))
                        {
                            return err(format!("call to '{fn_name}' argument type/tag mismatch"));
                        }
                        vals.push(CheckedIr::LTy(f_decl.ret.add_tags(&pc)));
                    }
                    None => return err(format!("unknown function '{fn_name}'")),
                }
            }
            CheckTask::JoinAfterPass1 {
                label,
                params,
                env,
                jenv,
                pc,
                join_pc,
                ret_lty,
                rhs,
                body,
                verified_nfj,
            } => {
                let (Some(body_lty), Some(rhs_lty)) = (
                    vals.pop().map(CheckedIr::into_lty),
                    vals.pop().map(CheckedIr::into_lty),
                ) else {
                    unreachable!("stack balanced");
                };
                if rhs_lty.ty != ret_lty.ty || body_lty.ty != ret_lty.ty {
                    return err(format!("join point '{label}' body and rhs types differ"));
                }
                let final_tags = ret_lty
                    .tags
                    .union(&rhs_lty.tags)
                    .union(&body_lty.tags.union(&pc));
                if final_tags.is_subset(&ret_lty.tags) {
                    vals.push(CheckedIr::LTy(ret_lty));
                } else {
                    let final_ret = LTy::new(ret_lty.ty, final_tags);
                    let sig2 = JoinSig {
                        params: params.to_vec(),
                        join_pc: join_pc.clone(),
                        ret_lty: final_ret.clone(),
                    };
                    let jenv2 = ArcJoinEnv::cons(label.clone(), sig2, jenv);
                    let rhs_env = env.extend_slice(params);
                    tasks.push(CheckTask::JoinAfterPass2 { label, final_ret });
                    tasks.push(CheckTask::Expr {
                        env,
                        jenv: jenv2.clone(),
                        pc,
                        expr: body,
                        verified_nfj,
                    });
                    tasks.push(CheckTask::Expr {
                        env: rhs_env,
                        jenv: jenv2,
                        pc: join_pc,
                        expr: rhs,
                        verified_nfj,
                    });
                }
            }
            CheckTask::JoinAfterPass2 { label, final_ret } => {
                let (Some(body_lty2), Some(rhs_lty2)) = (
                    vals.pop().map(CheckedIr::into_lty),
                    vals.pop().map(CheckedIr::into_lty),
                ) else {
                    unreachable!("stack balanced");
                };
                if lty_subtype(&rhs_lty2, &final_ret) && lty_subtype(&body_lty2, &final_ret) {
                    vals.push(CheckedIr::LTy(final_ret));
                } else {
                    return err(format!("join point '{label}' return label mismatch"));
                }
            }
            CheckTask::FinishJump {
                label,
                n_args,
                jenv,
                pc,
            } => {
                let arg_ltys: Vec<LTy> = vals
                    .split_off(vals.len() - n_args)
                    .into_iter()
                    .map(CheckedIr::into_lty)
                    .collect();
                match jenv.lookup(label) {
                    Some(sig) => {
                        if !pc.is_subset(&sig.join_pc) {
                            return flow_err(format!("jump to '{label}' from pc exceeding joinPc"));
                        } else if !pc.is_subset(&sig.ret_lty.effective_tags()) {
                            return err(format!(
                                "jump to '{label}' pc not reflected in join return tags"
                            ));
                        } else if arg_ltys.len() != sig.params.len() {
                            return err(format!("jump to '{label}' arity mismatch"));
                        } else if !arg_ltys.iter().zip(&sig.params).all(|(a, (_, p))| {
                            lty_subtype(&a.add_tags(&pc), p) && pc.is_subset(&p.tags)
                        }) {
                            return err(format!(
                                "jump to '{label}' argument type or pc-taint mismatch"
                            ));
                        }
                        vals.push(CheckedIr::LTy(sig.ret_lty.clone()));
                    }
                    None => return err(format!("jump to unbound or non-tail label '{label}'")),
                }
            }
            CheckTask::FinishTuple { n_elems, pc } => {
                let elem_ltys: Vec<LTy> = vals
                    .split_off(vals.len() - n_elems)
                    .into_iter()
                    .map(CheckedIr::into_lty)
                    .collect();
                vals.push(CheckedIr::LTy(LTy::new(Ty::Tuple(elem_ltys), pc)));
            }
            CheckTask::FinishProj { idx, pc } => {
                let Some(tup_lty) = vals.pop().map(CheckedIr::into_lty) else {
                    unreachable!("stack balanced");
                };
                match &tup_lty.ty {
                    Ty::Tuple(elem_ltys) => match idx.to_usize().and_then(|i| elem_ltys.get(i)) {
                        Some(e_lty) => {
                            vals.push(CheckedIr::LTy(e_lty.add_tags(&tup_lty.tags.union(&pc))));
                        }
                        None => return err(format!("tuple projection index {idx} out of bounds")),
                    },
                    _ => return err("projection requires Tuple operand"),
                }
            }
            CheckTask::FinishCtor {
                type_name,
                ctor_name,
                n_args,
                pc,
            } => {
                let arg_ltys: Vec<LTy> = vals
                    .split_off(vals.len() - n_args)
                    .into_iter()
                    .map(CheckedIr::into_lty)
                    .collect();
                let Some(d_decl) = prog.find_data(type_name) else {
                    return err(format!("unknown data type '{type_name}'"));
                };
                let Some(c_decl) = d_decl.ctors.iter().find(|c| c.name == *ctor_name) else {
                    return err(format!(
                        "unknown constructor '{ctor_name}' for '{type_name}'"
                    ));
                };
                if arg_ltys.len() != c_decl.fields.len() {
                    return err(format!("constructor '{ctor_name}' arity mismatch"));
                }
                if !arg_ltys
                    .iter()
                    .zip(&c_decl.fields)
                    .all(|(a, f)| a.ty == f.ty)
                {
                    return err(format!("constructor '{ctor_name}' field type mismatch"));
                }
                let extra_arg_tags = TagSet::union_owned(
                    arg_ltys
                        .iter()
                        .zip(&c_decl.fields)
                        .map(|(a, f)| a.tags.diff(&f.tags)),
                );
                vals.push(CheckedIr::LTy(LTy::new(
                    Ty::Data(type_name.clone()),
                    extra_arg_tags.union(&pc),
                )));
            }
            CheckTask::FinishPrim {
                op,
                sanitized,
                n_args,
                pc,
            } => {
                let arg_ltys: Vec<LTy> = vals
                    .split_off(vals.len() - n_args)
                    .into_iter()
                    .map(CheckedIr::into_lty)
                    .collect();
                if matches!(op, PrimOp::Ext(op) if **op == ExtPrimOp::FormatCsv) {
                    check_untrusted_csv(arg_ltys.first(), sanitized)?;
                }
                vals.push(CheckedIr::LTy(check_prim_op(prog, &pc, op, &arg_ltys)?));
            }
            CheckTask::FinishRel { pc } => {
                let Some(p_ty) = vals.pop().map(CheckedIr::into_plan_ty) else {
                    unreachable!("stack balanced");
                };
                vals.push(CheckedIr::LTy(p_ty.to_lty(&pc)));
            }
            CheckTask::FinishHost {
                op,
                sanitized,
                n_args,
                pc,
            } => {
                let arg_ltys: Vec<LTy> = vals
                    .split_off(vals.len() - n_args)
                    .into_iter()
                    .map(CheckedIr::into_lty)
                    .collect();
                if matches!(op, HostOp::Ext(op) if **op == ExtHostOp::WriteCsv) {
                    check_untrusted_csv(arg_ltys.get(2), sanitized)?;
                }
                vals.push(CheckedIr::LTy(check_host_op(
                    prog, &pc, in_spec, op, &arg_ltys,
                )?));
            }
            CheckTask::FinishStopDetail { pc } => {
                let Some(d_lty) = vals.pop().map(CheckedIr::into_lty) else {
                    unreachable!("stack balanced");
                };
                if is_equatable_ty(&d_lty.ty) {
                    vals.push(CheckedIr::LTy(LTy::new(Ty::Unit, pc)));
                } else {
                    return err("stop detail must be a printable/redacted value type");
                }
            }
            CheckTask::FinishFail { pc } => {
                let Some(m_lty) = vals.pop().map(CheckedIr::into_lty) else {
                    unreachable!("stack balanced");
                };
                if m_lty.ty == Ty::Text && prog.lty_full_tags(&m_lty).is_subset(&pc) {
                    vals.push(CheckedIr::LTy(LTy::new(Ty::Unit, pc)));
                } else {
                    return err("Fail message must be Text with tags bounded by pc");
                }
            }
            CheckTask::FinishSourceExpr { pc } => {
                let Some(lty) = vals.pop().map(CheckedIr::into_lty) else {
                    unreachable!("stack balanced");
                };
                let extra = lty.tags.union(&pc);
                match lty.ty.into_table() {
                    Some(tt) => vals.push(CheckedIr::PlanTy(PlanTy::Table(TableTy {
                        row_tags: tt.row_tags.union(&extra),
                        order_tags: tt.order_tags.union(&extra),
                        ..tt
                    }))),
                    None => return err("SourceExpr requires Table expression"),
                }
            }
            CheckTask::FinishSourceDB { schema, pc } => {
                let Some(cap_lty) = vals.pop().map(CheckedIr::into_lty) else {
                    unreachable!("stack balanced");
                };
                match cap_lty.ty {
                    Ty::ReadDB(_) => {
                        if valid_table_ty(prog, schema)
                            && !schema.summarized
                            && schema.grouped_by.is_none()
                            && schema.distinct_by.is_none()
                            && schema
                                .cols
                                .iter()
                                .all(|c| !c.bucketed && c.agg_kind == AggKind::Raw)
                        {
                            let extra = cap_lty.tags.union(&pc);
                            vals.push(CheckedIr::PlanTy(PlanTy::Table(TableTy {
                                row_tags: schema.row_tags.union(&extra),
                                order_tags: schema.order_tags.union(&extra),
                                ..schema.clone()
                            })));
                        } else {
                            return err("invalid initial schema in SourceDB");
                        }
                    }
                    _ => return err("SourceDB requires ReadDB capability"),
                }
            }
            CheckTask::FinishPlanJoin { kind, on, suffixes } => {
                let (Some(r_plan), Some(l_plan)) = (
                    vals.pop().map(CheckedIr::into_plan_ty),
                    vals.pop().map(CheckedIr::into_plan_ty),
                ) else {
                    unreachable!("stack balanced");
                };
                match (l_plan, r_plan) {
                    (PlanTy::Table(l_tt), PlanTy::Table(r_tt)) => {
                        let key_pairs = resolve_join_pairs(&l_tt, &r_tt, on)?;
                        let on_tags =
                            TagSet::union_owned(key_pairs.iter().map(|(lc, rc)| {
                                prog.col_full_tags(lc).union(&prog.col_full_tags(rc))
                            }));
                        let joined_cols =
                            build_joined_cols(kind, &l_tt.cols, &r_tt.cols, on, suffixes)?;
                        let new_row_tags = l_tt.row_tags.union(&r_tt.row_tags).union(&on_tags);
                        let new_order_tags = match kind {
                            JoinKind::Semi | JoinKind::Anti => l_tt.order_tags,
                            _ => l_tt.order_tags.union(&r_tt.order_tags),
                        };
                        vals.push(CheckedIr::PlanTy(PlanTy::Table(TableTy {
                            cols: joined_cols,
                            row_tags: new_row_tags,
                            order_tags: new_order_tags,
                            grouped_by: None,
                            summarized: false,
                            distinct_by: None,
                        })));
                    }
                    _ => return err("Join inputs must be statically typed Tables"),
                }
            }
            CheckTask::FinishPlanUnion => {
                let (Some(r_plan), Some(l_plan)) = (
                    vals.pop().map(CheckedIr::into_plan_ty),
                    vals.pop().map(CheckedIr::into_plan_ty),
                ) else {
                    unreachable!("stack balanced");
                };
                match (l_plan, r_plan) {
                    (PlanTy::Table(l_tt), PlanTy::Table(r_tt)) => {
                        match merge_union_cols(&l_tt.cols, &r_tt.cols) {
                            Some(out_cols) => {
                                vals.push(CheckedIr::PlanTy(PlanTy::Table(TableTy {
                                    cols: out_cols,
                                    row_tags: l_tt.row_tags.union(&r_tt.row_tags),
                                    order_tags: l_tt.order_tags.union(&r_tt.order_tags),
                                    grouped_by: None,
                                    summarized: false,
                                    distinct_by: None,
                                })))
                            }
                            None => return err("Union requires matching column names and types"),
                        }
                    }
                    _ => return err("Union inputs must be statically typed Tables"),
                }
            }
            CheckTask::FinishPlanShuffle { pc } => {
                let (Some(seed_lty), Some(in_plan)) = (
                    vals.pop().map(CheckedIr::into_lty),
                    vals.pop().map(CheckedIr::into_plan_ty),
                ) else {
                    unreachable!("stack balanced");
                };
                match (in_plan, seed_lty.ty) {
                    (PlanTy::Table(tt), Ty::Int) => {
                        let out_cols = tt
                            .cols
                            .into_iter()
                            .map(|c| ColSpec {
                                agg_kind: AggKind::Raw,
                                ..c
                            })
                            .collect();
                        vals.push(CheckedIr::PlanTy(PlanTy::Table(TableTy {
                            cols: out_cols,
                            row_tags: tt.row_tags,
                            order_tags: seed_lty.tags.union(&pc),
                            grouped_by: None,
                            summarized: false,
                            distinct_by: None,
                        })));
                    }
                    (PlanTy::Dynamic(_), _) => return err("cannot Shuffle on DynamicTable"),
                    _ => return err("Shuffle seed must have type Int"),
                }
            }
            CheckTask::FinishPlanPseudo { col, clears, pc } => {
                let (Some(sec_lty), Some(in_plan)) = (
                    vals.pop().map(CheckedIr::into_lty),
                    vals.pop().map(CheckedIr::into_plan_ty),
                ) else {
                    unreachable!("stack balanced");
                };
                let clear_set = TagSet::of_list(clears.to_vec());
                match (in_plan, sec_lty.ty) {
                    (PlanTy::Table(tt), Ty::Secret(_)) => {
                        if clears.is_empty() || !valid_tag_set(prog, &clear_set) {
                            return err("Pseudonymize clears list must be non-empty and valid");
                        }
                        let Some(target_col) = tt.find_col(col) else {
                            return err(format!("unknown column '{col}' in Pseudonymize"));
                        };
                        if is_equatable_ty(&target_col.ty.to_ty())
                            && sec_lty
                                .tags
                                .is_subset(&TagSet::singleton("secret").union(&pc))
                        {
                            let cleared_tags = prog
                                .col_full_tags(target_col)
                                .structurally_cleared(&clear_set)
                                .union(&pc);
                            let out_cols = tt
                                .cols
                                .into_iter()
                                .map(|c| {
                                    if c.name == *col {
                                        ColSpec {
                                            ty: ScalarTy::Text,
                                            tags: cleared_tags.clone(),
                                            bucketed: false,
                                            agg_kind: AggKind::Raw,
                                            ..c
                                        }
                                    } else {
                                        ColSpec {
                                            agg_kind: AggKind::Raw,
                                            ..c
                                        }
                                    }
                                })
                                .collect();
                            vals.push(CheckedIr::PlanTy(PlanTy::Table(TableTy {
                                cols: out_cols,
                                row_tags: tt.row_tags,
                                order_tags: tt.order_tags,
                                grouped_by: None,
                                summarized: false,
                                distinct_by: None,
                            })));
                        } else {
                            return err(format!("Pseudonymize column '{col}' must be equatable"));
                        }
                    }
                    (PlanTy::Dynamic(_), _) => return err("cannot Pseudonymize on DynamicTable"),
                    _ => {
                        return err(
                            "Pseudonymize requires a Secret capability key (hardcoded strings forbidden)",
                        );
                    }
                }
            }
            CheckTask::FinishPlanUnary { stage, env, pc } => {
                let Some(in_plan) = vals.pop().map(CheckedIr::into_plan_ty) else {
                    unreachable!("stack balanced");
                };
                vals.push(CheckedIr::PlanTy(check_plan_unary_step(
                    prog, &env, &pc, stage, in_plan,
                )?));
            }
        }
    }
    match vals.pop() {
        Some(res) => Ok(res),
        None => unreachable!("check_ir_iter always produces one result"),
    }
}

pub fn check_expr(
    prog: &Program,
    env: &[(Ident, LTy)],
    jenv: &[(Ident, JoinSig)],
    pc: &TagSet,
    in_spec: bool,
    expr: &Expr,
) -> Result<LTy, CheckError> {
    let arc_env = ArcTyEnv::from_slice(env);
    let arc_jenv = ArcJoinEnv::from_slice(jenv);
    check_ir_iter(
        prog,
        in_spec,
        CheckTask::Expr {
            env: arc_env,
            jenv: arc_jenv,
            pc: pc.clone(),
            expr,
            verified_nfj: false,
        },
    )
    .map(CheckedIr::into_lty)
}

pub(crate) fn check_expr_arc(
    prog: &Program,
    env: &ArcTyEnv,
    pc: &TagSet,
    in_spec: bool,
    expr: &Expr,
    verified_nfj: bool,
) -> Result<LTy, CheckError> {
    check_ir_iter(
        prog,
        in_spec,
        CheckTask::Expr {
            env: env.clone(),
            jenv: ArcJoinEnv::empty(),
            pc: pc.clone(),
            expr,
            verified_nfj,
        },
    )
    .map(CheckedIr::into_lty)
}

pub fn check_plan(
    prog: &Program,
    env: &[(Ident, LTy)],
    pc: &TagSet,
    in_spec: bool,
    plan: &Plan,
) -> Result<PlanTy, CheckError> {
    let arc_env = ArcTyEnv::from_slice(env);
    check_plan_arc(prog, &arc_env, pc, in_spec, plan, false)
}

pub(crate) fn check_plan_arc(
    prog: &Program,
    env: &ArcTyEnv,
    pc: &TagSet,
    in_spec: bool,
    plan: &Plan,
    verified_nfj: bool,
) -> Result<PlanTy, CheckError> {
    check_ir_iter(
        prog,
        in_spec,
        CheckTask::Plan {
            env: env.clone(),
            pc: pc.clone(),
            plan,
            verified_nfj,
        },
    )
    .map(CheckedIr::into_plan_ty)
}

pub(crate) fn unnest_table_ty(mut tt: TableTy, col: &str) -> Result<TableTy, CheckError> {
    let Some(source) = tt.find_col(col) else {
        return err("Unnest references missing column");
    };
    if source.ty != ScalarTy::Text
        && !matches!(&source.ty, ScalarTy::Option(inner) if **inner == ScalarTy::Text)
    {
        return err("Unnest requires a Text or Text? column");
    }
    tt.row_tags = tt.row_tags.union(&source.tags);
    tt.cols = tt
        .cols
        .into_iter()
        .map(|spec| spec.for_unnest(col))
        .collect();
    tt.grouped_by = None;
    tt.summarized = false;
    tt.distinct_by = None;
    Ok(tt)
}

fn check_plan_unary_step(
    prog: &Program,
    env: &ArcTyEnv,
    pc: &TagSet,
    stage: &Plan,
    in_plan: PlanTy,
) -> Result<PlanTy, CheckError> {
    match stage {
        Plan::Select { cols, .. } => match in_plan {
            PlanTy::Table(tt) => {
                if cols.is_empty() || !distinct_idents(cols) {
                    return err("Select requires non-empty distinct column list");
                }
                if !cols.iter().all(|n| tt.find_col(n).is_some()) {
                    return err("Select references missing column");
                }
                let out_cols = cols
                    .iter()
                    .filter_map(|n| {
                        tt.find_col(n).map(|c| ColSpec {
                            agg_kind: AggKind::Raw,
                            ..c.clone()
                        })
                    })
                    .collect();
                Ok(PlanTy::Table(TableTy {
                    cols: out_cols,
                    row_tags: tt.row_tags,
                    order_tags: tt.order_tags,
                    grouped_by: None,
                    summarized: false,
                    distinct_by: None,
                }))
            }
            PlanTy::Dynamic(_) => err("cannot Select on DynamicTable"),
        },
        Plan::Drop { cols, .. } => match in_plan {
            PlanTy::Table(tt) => {
                if !distinct_idents(cols) || !cols.iter().all(|n| tt.find_col(n).is_some()) {
                    return err("Drop references unknown or duplicate columns");
                }
                let out_cols: Vec<ColSpec> = tt
                    .cols
                    .into_iter()
                    .filter(|c| !cols.contains(&c.name))
                    .map(|c| ColSpec {
                        agg_kind: AggKind::Raw,
                        ..c
                    })
                    .collect();
                if out_cols.is_empty() {
                    err("Drop cannot remove every column of a Table")
                } else {
                    Ok(PlanTy::Table(TableTy {
                        cols: out_cols,
                        row_tags: tt.row_tags,
                        order_tags: tt.order_tags,
                        grouped_by: None,
                        summarized: false,
                        distinct_by: None,
                    }))
                }
            }
            PlanTy::Dynamic(_) => err("cannot Drop on DynamicTable"),
        },
        Plan::Rename { pairs, .. } => match in_plan {
            PlanTy::Table(tt) => {
                let new_names: Vec<Ident> = pairs.iter().map(|(nw, _)| nw.clone()).collect();
                let old_names: Vec<Ident> = pairs.iter().map(|(_, ol)| ol.clone()).collect();
                if !distinct_idents(&new_names)
                    || !distinct_idents(&old_names)
                    || !old_names.iter().all(|old_n| tt.find_col(old_n).is_some())
                {
                    return err("Rename has duplicate or missing columns");
                }
                let out_cols: Vec<ColSpec> = tt
                    .cols
                    .into_iter()
                    .map(|c| match pairs.iter().find(|(_, old_n)| *old_n == c.name) {
                        Some((new_n, _)) => ColSpec {
                            name: new_n.clone(),
                            agg_kind: AggKind::Raw,
                            ..c
                        },
                        None => ColSpec {
                            agg_kind: AggKind::Raw,
                            ..c
                        },
                    })
                    .collect();
                let names: Vec<Ident> = out_cols.iter().map(|c| c.name.clone()).collect();
                if distinct_idents(&names) {
                    Ok(PlanTy::Table(TableTy {
                        cols: out_cols,
                        row_tags: tt.row_tags,
                        order_tags: tt.order_tags,
                        grouped_by: None,
                        summarized: false,
                        distinct_by: None,
                    }))
                } else {
                    err("Rename produced colliding column names")
                }
            }
            PlanTy::Dynamic(_) => err("cannot Rename on DynamicTable"),
        },
        Plan::Derive { items, .. } => match in_plan {
            PlanTy::Table(tt) => {
                let raw_cols: Vec<ColSpec> = tt
                    .cols
                    .into_iter()
                    .map(|c| ColSpec {
                        agg_kind: AggKind::Raw,
                        ..c
                    })
                    .collect();
                let out_cols = apply_derive_items_arc(prog, env, raw_cols, items)?;
                let names: Vec<Ident> = out_cols.iter().map(|c| c.name.clone()).collect();
                if distinct_idents(&names) {
                    Ok(PlanTy::Table(TableTy {
                        cols: out_cols,
                        row_tags: tt.row_tags,
                        order_tags: tt.order_tags,
                        grouped_by: None,
                        summarized: false,
                        distinct_by: None,
                    }))
                } else {
                    err("Derive produced duplicate column names")
                }
            }
            PlanTy::Dynamic(_) => err("cannot Derive on DynamicTable"),
        },
        Plan::Filter { pred, .. } => match in_plan {
            PlanTy::Table(tt) => {
                let (p_ty, p_tags) = check_row_expr_arc(prog, env, &tt.cols, pred)?;
                if p_ty == ScalarTy::Bool {
                    Ok(PlanTy::Table(TableTy {
                        cols: tt
                            .cols
                            .into_iter()
                            .map(|c| ColSpec {
                                agg_kind: AggKind::Raw,
                                ..c
                            })
                            .collect(),
                        row_tags: tt.row_tags.union(&p_tags),
                        order_tags: tt.order_tags,
                        grouped_by: None,
                        summarized: false,
                        distinct_by: None,
                    }))
                } else {
                    err("Filter predicate must return Bool")
                }
            }
            PlanTy::Dynamic(_) => err("cannot Filter on DynamicTable"),
        },
        Plan::Distinct { cols, .. } => match in_plan {
            PlanTy::Table(tt) => {
                let key_names: Vec<Ident> = if cols.is_empty() {
                    tt.col_names()
                } else {
                    cols.clone()
                };
                let keys_ok = distinct_idents(&key_names)
                    && key_names.iter().all(|k| {
                        tt.find_col(k)
                            .is_some_and(|c| is_equatable_ty(&c.ty.to_ty()))
                    });
                if !keys_ok {
                    return err("Distinct references missing or non-equatable columns");
                }
                let key_tags = TagSet::union_owned(
                    key_names
                        .iter()
                        .filter_map(|k| tt.find_col(k).map(|c| prog.col_full_tags(c))),
                );
                let ord_dep = if key_names.len() == tt.cols.len() {
                    TagSet::empty()
                } else {
                    tt.order_tags.clone()
                };
                Ok(PlanTy::Table(TableTy {
                    cols: tt
                        .cols
                        .into_iter()
                        .map(|c| ColSpec {
                            agg_kind: AggKind::Raw,
                            ..c
                        })
                        .collect(),
                    row_tags: tt.row_tags.union(&key_tags).union(&ord_dep),
                    order_tags: tt.order_tags,
                    grouped_by: None,
                    summarized: false,
                    distinct_by: None,
                }))
            }
            PlanTy::Dynamic(_) => err("cannot Distinct on DynamicTable"),
        },
        Plan::DedupeBy { keys, order_by, .. } => match in_plan {
            PlanTy::Table(tt) => {
                let ord_names: Vec<Ident> = order_by.iter().map(|(k, _)| k.clone()).collect();
                if keys.is_empty() || !distinct_idents(keys) || !distinct_idents(&ord_names) {
                    return err(
                        "DedupeBy requires non-empty distinct keys and distinct order_by columns",
                    );
                }
                if !keys.iter().all(|k| {
                    tt.find_col(k)
                        .is_some_and(|c| is_equatable_ty(&c.ty.to_ty()))
                }) {
                    return err("DedupeBy keys must exist and be equatable");
                }
                if !ord_names.iter().all(|k| {
                    tt.find_col(k)
                        .is_some_and(|c| is_ordered_scalar_ty(&base_of_scalar(&c.ty).to_ty()))
                }) {
                    return err("DedupeBy order_by columns must exist and be ordered");
                }
                let key_tags = TagSet::union_owned(
                    keys.iter()
                        .filter_map(|k| tt.find_col(k).map(|c| prog.col_full_tags(c))),
                );
                let ord_tags = TagSet::union_owned(
                    ord_names
                        .iter()
                        .filter_map(|k| tt.find_col(k).map(|c| prog.col_full_tags(c))),
                );
                Ok(PlanTy::Table(TableTy {
                    cols: tt
                        .cols
                        .into_iter()
                        .map(|c| ColSpec {
                            agg_kind: AggKind::Raw,
                            ..c
                        })
                        .collect(),
                    row_tags: tt
                        .row_tags
                        .union(&key_tags)
                        .union(&ord_tags)
                        .union(&tt.order_tags),
                    order_tags: tt.order_tags,
                    grouped_by: None,
                    summarized: false,
                    distinct_by: None,
                }))
            }
            PlanTy::Dynamic(_) => err("cannot DedupeBy on DynamicTable"),
        },
        Plan::Sort { keys, .. } => match in_plan {
            PlanTy::Table(tt) => {
                let key_names: Vec<Ident> = keys.iter().map(|(k, _)| k.clone()).collect();
                let keys_ok = !keys.is_empty()
                    && distinct_idents(&key_names)
                    && key_names.iter().all(|k| {
                        tt.find_col(k)
                            .is_some_and(|c| is_ordered_scalar_ty(&base_of_scalar(&c.ty).to_ty()))
                    });
                if !keys_ok {
                    return err("Sort requires non-empty distinct ordered columns");
                }
                let sort_key_tags = TagSet::union_owned(
                    key_names
                        .iter()
                        .filter_map(|k| tt.find_col(k).map(|c| prog.col_full_tags(c))),
                );
                Ok(PlanTy::Table(TableTy {
                    cols: tt
                        .cols
                        .into_iter()
                        .map(|c| ColSpec {
                            agg_kind: AggKind::Raw,
                            ..c
                        })
                        .collect(),
                    row_tags: tt.row_tags,
                    order_tags: tt.order_tags.union(&sort_key_tags),
                    grouped_by: None,
                    summarized: false,
                    distinct_by: None,
                }))
            }
            PlanTy::Dynamic(_) => err("cannot Sort on DynamicTable"),
        },
        Plan::Limit { .. } => match in_plan {
            PlanTy::Table(tt) => {
                let row_tags = tt.row_tags.union(&tt.order_tags);
                Ok(PlanTy::Table(TableTy {
                    cols: tt
                        .cols
                        .into_iter()
                        .map(|c| ColSpec {
                            agg_kind: AggKind::Raw,
                            ..c
                        })
                        .collect(),
                    row_tags,
                    order_tags: tt.order_tags,
                    grouped_by: None,
                    summarized: false,
                    distinct_by: None,
                }))
            }
            PlanTy::Dynamic(_) => err("cannot Limit on DynamicTable"),
        },
        Plan::GroupBy { keys, .. } => match in_plan {
            PlanTy::Table(tt) => {
                let keys_ok = distinct_idents(keys)
                    && keys.iter().all(|k| {
                        tt.find_col(k).is_some_and(|c| {
                            is_ordered_scalar_ty(&base_of_scalar(&c.ty).to_ty())
                                || is_equatable_ty(&c.ty.to_ty())
                        })
                    });
                if !keys_ok {
                    return err(
                        "GroupBy references duplicate, missing, or non-equatable key columns",
                    );
                }
                let key_tags = TagSet::union_owned(
                    keys.iter()
                        .filter_map(|k| tt.find_col(k).map(|c| prog.col_full_tags(c))),
                );
                let out_cols = tt
                    .cols
                    .into_iter()
                    .map(|c| {
                        let agg_kind = if keys.contains(&c.name) {
                            AggKind::GroupKey
                        } else {
                            AggKind::Raw
                        };
                        ColSpec { agg_kind, ..c }
                    })
                    .collect();
                Ok(PlanTy::Table(TableTy {
                    cols: out_cols,
                    row_tags: tt.row_tags.union(&key_tags),
                    order_tags: tt.order_tags,
                    grouped_by: Some(keys.clone()),
                    summarized: false,
                    distinct_by: None,
                }))
            }
            PlanTy::Dynamic(_) => err("cannot GroupBy on DynamicTable"),
        },
        Plan::Summarize {
            aggs, distinct_key, ..
        } => match in_plan {
            PlanTy::Table(tt) => {
                let group_keys = tt.grouped_by.clone().unwrap_or_default();
                if aggs.is_empty() {
                    return err("Summarize requires at least one aggregate");
                }
                let dk_tags = match distinct_key {
                    None => TagSet::empty(),
                    Some(dk) => match tt.find_col(dk) {
                        Some(c) => {
                            if is_equatable_ty(&c.ty.to_ty()) {
                                prog.col_full_tags(c)
                            } else {
                                return err(format!("distinctKey '{dk}' must be equatable"));
                            }
                        }
                        None => return err(format!("unknown distinctKey '{dk}' in Summarize")),
                    },
                };
                let key_cols: Vec<ColSpec> = tt
                    .cols
                    .iter()
                    .filter(|c| group_keys.contains(&c.name))
                    .map(|c| ColSpec {
                        agg_kind: AggKind::GroupKey,
                        ..c.clone()
                    })
                    .collect();
                let agg_cols = check_agg_item_list_arc(prog, env, &tt, aggs)?;
                let mut out_cols = key_cols;
                out_cols.extend(agg_cols);
                let names: Vec<Ident> = out_cols.iter().map(|c| c.name.clone()).collect();
                if !distinct_idents(&names) {
                    return err("Summarize output column names must be strictly unique");
                }
                Ok(PlanTy::Table(TableTy {
                    cols: out_cols,
                    row_tags: tt.row_tags.union(&dk_tags),
                    order_tags: TagSet::empty(),
                    grouped_by: Some(group_keys),
                    summarized: true,
                    distinct_by: distinct_key.clone(),
                }))
            }
            PlanTy::Dynamic(_) => err("cannot Summarize on DynamicTable"),
        },
        Plan::SummaryPost { derives, drops, .. } => match in_plan {
            PlanTy::Table(tt) => {
                if !tt.summarized {
                    return err("summaryPost requires immediately summarized input table");
                }
                let out_cols0 = apply_summary_derives_arc(prog, env, &tt.cols, derives)?;
                let gks = tt.grouped_by.as_deref().unwrap_or(&[]);
                if !distinct_idents(drops)
                    || !drops
                        .iter()
                        .all(|d| !gks.contains(d) && out_cols0.iter().any(|c| c.name == *d))
                {
                    return err(
                        "summaryPost drops must be distinct existing non-group-key columns",
                    );
                }
                let out_cols: Vec<ColSpec> = out_cols0
                    .into_iter()
                    .filter(|c| !drops.contains(&c.name))
                    .collect();
                let out_names: Vec<Ident> = out_cols.iter().map(|c| c.name.clone()).collect();
                if out_cols.is_empty() || !distinct_idents(&out_names) {
                    return err("summaryPost output columns must be non-empty and distinct");
                }
                Ok(PlanTy::Table(TableTy {
                    cols: out_cols,
                    row_tags: tt.row_tags,
                    order_tags: tt.order_tags,
                    grouped_by: tt.grouped_by,
                    summarized: true,
                    distinct_by: tt.distinct_by,
                }))
            }
            PlanTy::Dynamic(_) => err("cannot summaryPost on DynamicTable"),
        },
        Plan::SuppressSmallGroups {
            min_k,
            distinct_by,
            mode,
            ..
        } => match in_plan {
            PlanTy::Table(tt) => {
                let floor = prog.min_group_floor();
                if !tt.summarized {
                    return err(
                        "SuppressSmallGroups requires immediately summarized input table (summarized = true)",
                    );
                }
                if *min_k < floor {
                    return err(format!(
                        "SuppressSmallGroups min_k ({min_k}) is below required minimum floor ({floor})"
                    ));
                }
                if distinct_by.is_some() && *distinct_by != tt.distinct_by {
                    return err(
                        "SuppressSmallGroups distinct_by must match Summarize distinct_key",
                    );
                }
                let raw_key_tags = TagSet::union_owned(
                    tt.cols
                        .iter()
                        .filter(|c| c.agg_kind == AggKind::GroupKey && !c.bucketed)
                        .map(|c| prog.col_full_tags(c)),
                );
                let new_row_tags = raw_key_tags.union(pc);
                let out_cols = tt
                    .cols
                    .into_iter()
                    .map(|c| {
                        let orig_kind = c.agg_kind;
                        let base = match orig_kind {
                            AggKind::GroupKey => {
                                if c.bucketed {
                                    ColSpec {
                                        tags: pc.clone(),
                                        agg_kind: AggKind::Raw,
                                        ..c
                                    }
                                } else {
                                    ColSpec {
                                        agg_kind: AggKind::Raw,
                                        ..c
                                    }
                                }
                            }
                            AggKind::Blending => ColSpec {
                                tags: pc.clone(),
                                agg_kind: AggKind::Raw,
                                ..c
                            },
                            AggKind::NonBlending | AggKind::Raw => ColSpec {
                                agg_kind: AggKind::Raw,
                                ..c
                            },
                        };
                        match (mode, orig_kind) {
                            (
                                crate::core::syntax::SuppressMode::MaskComplementary,
                                AggKind::Blending | AggKind::NonBlending,
                            ) => ColSpec {
                                ty: ensure_option_scalar(&base.ty),
                                bucketed: false,
                                ..base
                            },
                            _ => base,
                        }
                    })
                    .collect();
                Ok(PlanTy::Table(TableTy {
                    cols: out_cols,
                    row_tags: new_row_tags,
                    order_tags: tt.order_tags,
                    grouped_by: None,
                    summarized: false,
                    distinct_by: None,
                }))
            }
            PlanTy::Dynamic(_) => err("cannot SuppressSmallGroups on DynamicTable"),
        },
        Plan::SuppressSmallCells {
            by_cols,
            min_k,
            distinct_by,
            ..
        } => match in_plan {
            PlanTy::Table(tt) => {
                if by_cols.is_empty() || !distinct_idents(by_cols) {
                    return err("SuppressSmallCells requires a non-empty distinct by-column list");
                }
                for c in by_cols {
                    match tt.find_col(c) {
                        None => return err("SuppressSmallCells references a missing by-column"),
                        Some(col) if !is_equatable_ty(&col.ty.to_ty()) => {
                            return err("SuppressSmallCells by-columns must have equatable types");
                        }
                        Some(_) => {}
                    }
                }
                if let Some(d) = distinct_by {
                    match tt.find_col(d) {
                        None => {
                            return err(
                                "SuppressSmallCells references a missing distinct_by column",
                            );
                        }
                        Some(col) if !is_equatable_ty(&col.ty.to_ty()) => {
                            return err(
                                "SuppressSmallCells distinct_by column must have an equatable type",
                            );
                        }
                        Some(_) => {}
                    }
                }
                let floor = prog
                    .policy
                    .as_ref()
                    .map(|p| p.min_group_size.clone())
                    .unwrap_or_else(|| BigInt::from(2u64))
                    .max(BigInt::from(2u64));
                if *min_k < floor {
                    return err(format!(
                        "SuppressSmallCells min_k ({min_k}) is below required minimum floor ({floor})"
                    ));
                }
                if tt.row_tags.contains("pii") || tt.row_tags.contains("secret") {
                    return err(
                        "SuppressSmallCells cannot run while row-level [pii] or [secret] tags remain",
                    );
                }
                if tt.cols.iter().any(|c| {
                    let full = prog.col_full_tags(c);
                    full.contains("pii") || full.contains("secret")
                }) {
                    return err(
                        "SuppressSmallCells cannot run while any column still carries [pii] or [secret]",
                    );
                }
                let out_cols = suppress_small_cells_cols(pc, by_cols, &tt.cols);
                Ok(PlanTy::Table(TableTy {
                    cols: out_cols,
                    row_tags: cell_kept_tags(&tt.row_tags).union(pc),
                    order_tags: tt.order_tags,
                    grouped_by: None,
                    summarized: false,
                    distinct_by: None,
                }))
            }
            PlanTy::Dynamic(_) => err("cannot SuppressSmallCells on DynamicTable"),
        },
        Plan::Window { items, .. } => match in_plan {
            PlanTy::Table(tt) => {
                if items.is_empty() {
                    return err("Window requires at least one WindowItem");
                }
                let raw_cols: Vec<ColSpec> = tt
                    .cols
                    .into_iter()
                    .map(|c| ColSpec {
                        agg_kind: AggKind::Raw,
                        ..c
                    })
                    .collect();
                let out_cols =
                    apply_window_items(&tt.row_tags.union(&tt.order_tags), raw_cols, items)?;
                let names: Vec<Ident> = out_cols.iter().map(|c| c.name.clone()).collect();
                if distinct_idents(&names) {
                    Ok(PlanTy::Table(TableTy {
                        cols: out_cols,
                        row_tags: tt.row_tags,
                        order_tags: tt.order_tags,
                        grouped_by: None,
                        summarized: false,
                        distinct_by: None,
                    }))
                } else {
                    err("Window produced duplicate column names")
                }
            }
            PlanTy::Dynamic(_) => err("cannot Window on DynamicTable"),
        },
        Plan::FillGaps {
            col,
            step_micros,
            over,
            fill,
            ..
        } => match in_plan {
            PlanTy::Table(tt) => {
                if !step_micros.is_positive() || !distinct_idents(over) {
                    return err("FillGaps requires positive step and distinct partition keys");
                }
                let Some(t_col) = tt.find_col(col) else {
                    return err(format!("missing time column '{col}' in FillGaps"));
                };
                if !matches!(
                    t_col.ty,
                    ScalarTy::Date | ScalarTy::Timestamp | ScalarTy::Int
                ) {
                    return err("FillGaps column must be Date, Timestamp, or Int");
                }
                if !over.iter().all(|k| k != col && tt.find_col(k).is_some()) {
                    return err("FillGaps partition keys must exist and exclude the time column");
                }
                let fill_ok = tt
                    .cols
                    .iter()
                    .filter(|c| c.name != *col && !over.contains(&c.name))
                    .all(|c| match fill.iter().find(|(fn_, _)| *fn_ == c.name) {
                        Some((_, lit)) => {
                            check_literal(prog, &TagSet::empty(), lit).is_ok_and(|lty| {
                                lty.ty == c.ty.to_ty() || lty.ty == base_of_scalar(&c.ty).to_ty()
                            })
                        }
                        None => true,
                    });
                if !fill_ok {
                    return err(
                        "FillGaps requires type-matching fill literals for non-nullable non-key columns",
                    );
                }
                let (out_cols, new_row_tags) = fill_gaps_core_out_cols(&tt, t_col, col, over, fill);
                Ok(PlanTy::Table(TableTy {
                    cols: out_cols,
                    row_tags: new_row_tags,
                    order_tags: TagSet::empty(),
                    grouped_by: None,
                    summarized: false,
                    distinct_by: None,
                }))
            }
            PlanTy::Dynamic(_) => err("cannot FillGaps on DynamicTable"),
        },
        Plan::PivotWider {
            names_from,
            values_from,
            static_cols,
            fill,
            ..
        } => match in_plan {
            PlanTy::Table(tt) => {
                if static_cols.is_empty()
                    || !distinct_idents(static_cols)
                    || names_from == values_from
                {
                    return err(
                        "PivotWider requires distinct non-empty staticCols and distinct namesFrom/valuesFrom",
                    );
                }
                let (Some(n_col), Some(v_col)) =
                    (tt.find_col(names_from), tt.find_col(values_from))
                else {
                    return err("PivotWider missing namesFrom or valuesFrom column");
                };
                if n_col.ty != ScalarTy::Text {
                    return err("PivotWider namesFrom column must have type Text");
                }
                let fill_lty = check_literal(prog, &TagSet::empty(), fill)?;
                if fill_lty.ty != v_col.ty.to_ty() {
                    return err("PivotWider fill literal must match valuesFrom type");
                }
                let id_cols: Vec<ColSpec> = tt
                    .cols
                    .iter()
                    .filter(|c| c.name != *names_from && c.name != *values_from)
                    .map(|c| ColSpec {
                        agg_kind: AggKind::Raw,
                        ..c.clone()
                    })
                    .collect();
                let id_tags = TagSet::union_list(id_cols.iter().map(|c| &c.tags));
                let new_row_tags = tt.row_tags.union(&n_col.tags).union(&id_tags);
                let cell_tags = n_col
                    .tags
                    .union(&v_col.tags)
                    .union(&new_row_tags)
                    .union(&tt.order_tags);
                let mut out_cols = id_cols;
                out_cols.extend(static_cols.iter().map(|sc| ColSpec {
                    name: sc.clone(),
                    ty: v_col.ty.clone(),
                    tags: cell_tags.clone(),
                    bucketed: false,
                    agg_kind: AggKind::Raw,
                }));
                let names: Vec<Ident> = out_cols.iter().map(|c| c.name.clone()).collect();
                if distinct_idents(&names) {
                    Ok(PlanTy::Table(TableTy {
                        cols: out_cols,
                        row_tags: new_row_tags,
                        order_tags: TagSet::empty(),
                        grouped_by: None,
                        summarized: false,
                        distinct_by: None,
                    }))
                } else {
                    err("PivotWider staticCols collide with remaining id columns")
                }
            }
            PlanTy::Dynamic(_) => err("cannot PivotWider on DynamicTable"),
        },
        Plan::Unnest { col, separator, .. } => match in_plan {
            PlanTy::Table(tt) if !separator.as_ref().is_some_and(String::is_empty) => {
                unnest_table_ty(tt, col).map(PlanTy::Table)
            }
            PlanTy::Table(_) => err("Unnest requires a non-empty separator"),
            PlanTy::Dynamic(_) => err("cannot Unnest on DynamicTable"),
        },
        Plan::PivotLonger {
            cols,
            names_to,
            values_to,
            value_ty,
            value_tags,
            ..
        } => match in_plan {
            PlanTy::Table(tt) => {
                if cols.is_empty()
                    || !distinct_idents(cols)
                    || names_to.is_empty()
                    || values_to.is_empty()
                    || names_to == values_to
                {
                    return err(
                        "PivotLonger requires non-empty distinct cols and distinct non-empty namesTo/valuesTo",
                    );
                }
                if !valid_scalar_ty(prog, value_ty) || !valid_tag_set(prog, value_tags) {
                    return err("PivotLonger invalid value type or tags");
                }
                if !cols.iter().all(|cn| {
                    tt.find_col(cn).is_some_and(|c| {
                        can_coerce_scalar_ty(&c.ty, value_ty) && c.tags.is_subset(value_tags)
                    })
                }) {
                    return err("PivotLonger columns missing, non-coercible, or exceed valueTags");
                }
                let mut out_cols: Vec<ColSpec> = tt
                    .cols
                    .into_iter()
                    .filter(|c| !cols.contains(&c.name))
                    .map(|c| ColSpec {
                        agg_kind: AggKind::Raw,
                        ..c
                    })
                    .collect();
                out_cols.push(ColSpec {
                    name: names_to.clone(),
                    ty: ScalarTy::Text,
                    tags: TagSet::empty(),
                    bucketed: false,
                    agg_kind: AggKind::Raw,
                });
                out_cols.push(ColSpec {
                    name: values_to.clone(),
                    ty: value_ty.clone(),
                    tags: value_tags.clone(),
                    bucketed: false,
                    agg_kind: AggKind::Raw,
                });
                let names: Vec<Ident> = out_cols.iter().map(|c| c.name.clone()).collect();
                if distinct_idents(&names) {
                    Ok(PlanTy::Table(TableTy {
                        cols: out_cols,
                        row_tags: tt.row_tags,
                        order_tags: tt.order_tags,
                        grouped_by: None,
                        summarized: false,
                        distinct_by: None,
                    }))
                } else {
                    err("PivotLonger output names collide with retained ID columns")
                }
            }
            PlanTy::Dynamic(_) => err("cannot PivotLonger on DynamicTable"),
        },
        Plan::Crosstab {
            rows_col,
            cols_col,
            values_col,
            fill,
            ..
        } => match in_plan {
            PlanTy::Table(tt) => {
                let (Some(r_col), Some(c_col), Some(v_col)) = (
                    tt.find_col(rows_col),
                    tt.find_col(cols_col),
                    tt.find_col(values_col),
                ) else {
                    return err("Crosstab missing column");
                };
                let fill_lty = check_literal(prog, &TagSet::empty(), fill)?;
                if is_equatable_ty(&r_col.ty.to_ty())
                    && is_equatable_ty(&c_col.ty.to_ty())
                    && fill_lty.ty == v_col.ty.to_ty()
                {
                    let dt_tags = tt
                        .row_tags
                        .union(&tt.order_tags)
                        .union(&r_col.tags)
                        .union(&c_col.tags)
                        .union(&v_col.tags)
                        .union(pc);
                    Ok(PlanTy::Dynamic(dt_tags))
                } else {
                    err("Crosstab column or fill type mismatch")
                }
            }
            PlanTy::Dynamic(_) => err("cannot Crosstab on DynamicTable"),
        },
        Plan::Redact { col, .. } => match in_plan {
            PlanTy::Table(tt) => {
                let Some(target_col) = tt.find_col(col) else {
                    return err(format!("unknown column '{col}' in Redact"));
                };
                if target_col.ty == ScalarTy::Text
                    || target_col.ty == ScalarTy::Option(Box::new(ScalarTy::Text))
                {
                    let out_cols = tt
                        .cols
                        .into_iter()
                        .map(|c| {
                            if c.name == *col {
                                ColSpec {
                                    ty: ScalarTy::Text,
                                    tags: c.tags.structurally_cleared(&c.tags).union(pc),
                                    bucketed: false,
                                    agg_kind: AggKind::Raw,
                                    ..c
                                }
                            } else {
                                ColSpec {
                                    agg_kind: AggKind::Raw,
                                    ..c
                                }
                            }
                        })
                        .collect();
                    Ok(PlanTy::Table(TableTy {
                        cols: out_cols,
                        row_tags: tt.row_tags,
                        order_tags: tt.order_tags,
                        grouped_by: None,
                        summarized: false,
                        distinct_by: None,
                    }))
                } else {
                    err(format!("Redact column '{col}' must be Text or Text?"))
                }
            }
            PlanTy::Dynamic(_) => err("cannot Redact on DynamicTable"),
        },
        _ => unreachable!("non-unary plans handled by check_ir_iter"),
    }
}

// ---------------------------------------------------------------------------
// Whole-Program & Policy Verification (`check_program`)
// ---------------------------------------------------------------------------

fn check_data_decls(prog: &Program) -> Result<(), CheckError> {
    let names: Vec<Ident> = prog.datas.iter().map(|d| d.name.clone()).collect();
    if !distinct_idents(&names) {
        return err("duplicate data type names");
    }
    if !prog.is_data_tag_closed() {
        return err("data type recursive tag closure violated");
    }
    let ok = prog.datas.iter().all(|d| {
        let ctor_names: Vec<Ident> = d.ctors.iter().map(|c| c.name.clone()).collect();
        !d.ctors.is_empty()
            && distinct_idents(&ctor_names)
            && d.ctors.iter().all(|c| {
                c.fields
                    .iter()
                    .all(|f| valid_lty(prog, f) && is_equatable_ty(&f.ty))
            })
    });
    if ok {
        Ok(())
    } else {
        err("invalid DataDecl constructors or non-data fields")
    }
}

fn check_schema_decls(prog: &Program) -> Result<(), CheckError> {
    let names: Vec<Ident> = prog.schemas.iter().map(|s| s.name.clone()).collect();
    if !distinct_idents(&names) {
        return err("duplicate schema names");
    }
    let ok = prog.schemas.iter().all(|s| {
        valid_table_ty(prog, &s.schema)
            && s.keys.iter().all(|key| {
                !key.is_empty()
                    && distinct_idents(key)
                    && key.iter().all(|name| {
                        s.schema
                            .find_col(name)
                            .is_some_and(|col| is_equatable_ty(&col.ty.to_ty()))
                    })
            })
            && !s.schema.summarized
            && s.schema.grouped_by.is_none()
            && s.schema.distinct_by.is_none()
            && s.schema
                .cols
                .iter()
                .all(|c| !c.bucketed && c.agg_kind == AggKind::Raw)
    });
    if ok {
        Ok(())
    } else {
        err("invalid SchemaDecl")
    }
}

fn check_const_decls(prog: &Program) -> Result<(), CheckError> {
    let names: Vec<Ident> = prog.consts.iter().map(|c| c.name.clone()).collect();
    if !distinct_idents(&names) {
        return err("duplicate constant names");
    }
    for ConstDecl { name, lty, value } in &prog.consts {
        if !valid_lty(prog, lty) {
            return err(format!("invalid type on constant '{name}'"));
        }
        let v_lty = check_literal(prog, &TagSet::empty(), value)?;
        if !lty_subtype(&v_lty, lty) {
            return err(format!(
                "constant '{name}' value does not match declared LTy"
            ));
        }
    }
    Ok(())
}

enum PureWork<'a> {
    Expr(&'a Expr),
    Plan(&'a Plan),
}

fn run_is_pure(mut stack: Vec<PureWork<'_>>) -> bool {
    while let Some(item) = stack.pop() {
        match item {
            PureWork::Expr(expr) => match expr {
                Expr::Lit(_) | Expr::Var(_) | Expr::ConstRef(_) | Expr::TableLit { .. } => {}
                Expr::LetE { bound, body, .. } => {
                    stack.push(PureWork::Expr(body));
                    stack.push(PureWork::Expr(bound));
                }
                Expr::IfE {
                    cond,
                    then_br,
                    else_br,
                } => {
                    stack.push(PureWork::Expr(else_br));
                    stack.push(PureWork::Expr(then_br));
                    stack.push(PureWork::Expr(cond));
                }
                Expr::CaseE { scrut, arms } => {
                    for a in arms {
                        stack.push(PureWork::Expr(&a.body));
                    }
                    stack.push(PureWork::Expr(scrut));
                }
                Expr::Lam { body, .. } => {
                    stack.push(PureWork::Expr(body));
                }
                Expr::Proj { tup: body, .. } => {
                    stack.push(PureWork::Expr(body));
                }
                Expr::App { fn_expr, args } => {
                    for a in args {
                        stack.push(PureWork::Expr(a));
                    }
                    stack.push(PureWork::Expr(fn_expr));
                }
                Expr::Call { args, .. }
                | Expr::Jump { args, .. }
                | Expr::Tuple(args)
                | Expr::Ctor { args, .. }
                | Expr::Prim { args, .. } => {
                    for a in args {
                        stack.push(PureWork::Expr(a));
                    }
                }
                Expr::Join { rhs, body, .. } => {
                    stack.push(PureWork::Expr(body));
                    stack.push(PureWork::Expr(rhs));
                }
                Expr::Rel(plan) => stack.push(PureWork::Plan(plan)),
                Expr::Host { .. } | Expr::Fail(_) => return false,
                Expr::Stop { detail, .. } => {
                    if let Some(d) = detail {
                        stack.push(PureWork::Expr(d));
                    }
                }
            },
            PureWork::Plan(plan) => match plan {
                Plan::SourceExpr(e) => stack.push(PureWork::Expr(e)),
                Plan::SourceDB { .. } | Plan::Pseudonymize { .. } => return false,
                Plan::Select { input, .. }
                | Plan::Drop { input, .. }
                | Plan::Rename { input, .. }
                | Plan::Derive { input, .. }
                | Plan::Filter { input, .. }
                | Plan::Distinct { input, .. }
                | Plan::DedupeBy { input, .. }
                | Plan::Sort { input, .. }
                | Plan::Limit { input, .. }
                | Plan::GroupBy { input, .. }
                | Plan::Summarize { input, .. }
                | Plan::SummaryPost { input, .. }
                | Plan::SuppressSmallGroups { input, .. }
                | Plan::SuppressSmallCells { input, .. }
                | Plan::Window { input, .. }
                | Plan::FillGaps { input, .. }
                | Plan::PivotWider { input, .. }
                | Plan::Unnest { input, .. }
                | Plan::PivotLonger { input, .. }
                | Plan::Crosstab { input, .. }
                | Plan::Redact { input, .. } => stack.push(PureWork::Plan(input)),
                Plan::Shuffle { input, seed } => {
                    stack.push(PureWork::Expr(seed));
                    stack.push(PureWork::Plan(input));
                }
                Plan::Join { left, right, .. } | Plan::Union { left, right } => {
                    stack.push(PureWork::Plan(right));
                    stack.push(PureWork::Plan(left));
                }
            },
        }
    }
    true
}

#[must_use]
pub fn expr_is_pure(expr: &Expr) -> bool {
    run_is_pure(vec![PureWork::Expr(expr)])
}

#[must_use]
pub fn plan_is_pure(plan: &Plan) -> bool {
    run_is_pure(vec![PureWork::Plan(plan)])
}

#[must_use]
pub fn is_capability_ty(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::Args
            | Ty::Clock
            | Ty::Console(_)
            | Ty::ReadFiles
            | Ty::WriteFiles { .. }
            | Ty::ReadDB(_)
            | Ty::WriteTable { .. }
            | Ty::RawReadDB(_)
            | Ty::HttpsAllow { .. }
            | Ty::LocalHttpAllow { .. }
            | Ty::S3Allow { .. }
            | Ty::LocalSocketAllow { .. }
            | Ty::Secret(_)
            | Ty::Declassify(_)
    )
}

fn check_fun_decl(prog: &Program, f: &FunDecl) -> Result<(), CheckError> {
    let p_names: Vec<Ident> = f.params.iter().map(|(n, _)| n.clone()).collect();
    if !distinct_idents(&p_names) {
        return err(format!(
            "duplicate parameter names in function '{}'",
            f.name
        ));
    }
    if !f.params.iter().all(|(_, l)| valid_lty(prog, l))
        || !valid_tag_set(prog, &f.pc)
        || !valid_lty(prog, &f.ret)
    {
        return err(format!(
            "invalid types or undeclared sensitivity tags in function '{}'",
            f.name
        ));
    }
    if !f.pc.is_subset(&f.ret.effective_tags()) {
        return err(format!(
            "function '{}' caller pc bound must be reflected in return LTy",
            f.name
        ));
    }
    if !no_free_jumps(&[], &f.body) {
        return err(format!(
            "function '{}' contains jump to unbound label",
            f.name
        ));
    }
    if f.is_pure
        && (f.params.iter().any(|(_, l)| is_capability_ty(&l.ty)) || !expr_is_pure(&f.body))
    {
        return err(format!(
            "function '{}' marked pure contains host effects or capabilities",
            f.name
        ));
    }
    for (_, p_lty) in &f.params {
        check_cap_against_policy(prog.policy.as_ref(), &p_lty.ty)?;
    }
    let body_env: TyEnv = f.params.iter().rev().cloned().collect();
    let arc_env = ArcTyEnv::from_slice(&body_env);
    let body_lty = check_expr_arc(prog, &arc_env, &f.pc, f.kind.is_spec(), &f.body, true)?;
    if lty_subtype(&body_lty, &f.ret) {
        Ok(())
    } else {
        err(format!(
            "function '{}' body return LTy mismatch (body={body_lty:?}, expected={:?})",
            f.name, f.ret
        ))
    }
}

fn check_policy_wf(prog: &Program) -> Result<(), CheckError> {
    let Some(p) = &prog.policy else {
        return Ok(());
    };
    if p.min_group_size >= BigInt::one()
        && valid_tag_set(prog, &p.allow_console)
        && p.allow_export.iter().all(|(_, ts)| valid_tag_set(prog, ts))
        && p.allow_https.iter().all(|(_, ts)| valid_tag_set(prog, ts))
        && p.allow_local_http
            .iter()
            .all(|(_, ts)| valid_tag_set(prog, ts))
        && p.allow_local_socket
            .iter()
            .all(|(_, ts)| valid_tag_set(prog, ts))
        && p.allow_s3_list
            .iter()
            .chain(&p.allow_s3_read)
            .all(|(target, ts)| {
                crate::net::s3::Scope::parse(target).is_ok() && valid_tag_set(prog, ts)
            })
        && p.allow_write.iter().all(|r| valid_tag_set(prog, &r.tags))
    {
        Ok(())
    } else {
        err("invalid tags or min_group_size in Policy")
    }
}

/// Complete decidable static checker for Dana Core IR v0.1 programs.
/// Note: `prog.metadata` is intentionally never inspected.
pub fn check_program(prog: &Program) -> Result<(), CheckError> {
    with_large_stack(|| check_program_inner(prog))
}

fn check_program_inner(prog: &Program) -> Result<(), CheckError> {
    if !((prog.version.major == 1 && prog.version.minor == 0)
        || (prog.version.major == 0 && prog.version.minor == 1))
    {
        return err(format!(
            "unsupported Dana Core version {}.{}",
            prog.version.major, prog.version.minor
        ));
    }
    if !distinct_idents(&prog.tags)
        || prog
            .tags
            .iter()
            .any(|t| BUILT_IN_TAGS.contains(&t.as_str()))
    {
        return err("duplicate or built-in-shadowing custom tag declarations");
    }
    check_policy_wf(prog)?;
    check_data_decls(prog)?;
    check_schema_decls(prog)?;
    check_const_decls(prog)?;
    let fun_names: Vec<Ident> = prog.funs.iter().map(|f| f.name.clone()).collect();
    if !distinct_idents(&fun_names) {
        return err("duplicate function names");
    }
    for f in &prog.funs {
        check_fun_decl(prog, f).map_err(|e| CheckError {
            function: Some(f.name.clone()),
            ..e
        })?;
    }
    if let Some(main_name) = &prog.entry {
        let Some(main_fn) = prog.find_fun(main_name) else {
            return err(format!("declared entry '{main_name}' not found"));
        };
        if main_fn.kind.is_spec() {
            return err("program entry cannot be a spec function");
        }
        if !main_fn.pc.is_empty() {
            return err("program entry must have public caller pc = []");
        }
        let params_ok = main_fn.params.iter().all(|(_, l)| {
            is_capability_ty(&l.ty)
                && match &l.ty {
                    Ty::Secret(_) => l.tags.is_subset(&TagSet::singleton("secret")),
                    _ => l.tags.is_empty(),
                }
        });
        if !params_ok {
            return err("program entry parameters must be top-level capabilities");
        }
    }
    crate::core::grain::check_program_grain(prog)
}

#[must_use]
pub fn is_well_typed_program(prog: &Program) -> bool {
    check_program(prog).is_ok()
}
