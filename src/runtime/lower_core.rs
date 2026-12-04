#![forbid(unsafe_code)]
//! Total, stack-safe lowering from [`ExecProgram`] into Lean-verified Core IR v1.0 [`Program`].
//!
//! Eliminates all surface-only escape hatches:
//! - Rewrites synthetic internal types (`__InMemoryFiles`, `__UnresolvedListElem`, `__fake_net_default`).
//! - Converts all Phase 2–4 relational plans (`PivotLonger`, `Shuffle`, `DedupeBy`, `CountIf`,
//!   `SummaryPost`, `Pseudonymize` with explicit `version:`/`clears:`) and pure/host ops.
//! - Lowers `for`/`while` loops (including `break`/`continue`/`return`/`try`) into tail-position
//!   Core `Join`/`Jump` join points with exact loop-carried `pc` & sensitivity tags.
//! - Compiles nested, tuple, list, literal, atom, and wildcard `case` patterns into exhaustive
//!   1-level Core `CaseE` / `IfE` decision trees.
//! - Balances `Fail`/`Stop` branches against value arms and inserts type-directed
//!   `PrimOp::UpcastLTy` coercions so `core::check_program` accepts every valid Dana program.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::core::bigint::BigInt;
use crate::core::check::{
    PlanTy, apply_derive_item, check_host_op, check_literal, check_plan, check_prim_op,
    check_row_expr, extend_ty_env, infer_host_op_lty_for_lowering, infer_jump_pc, is_equatable_ty,
    lookup_ty_env, lty_subtype, valid_lty,
};
use crate::core::stack::with_large_stack;
use crate::core::syntax::{
    AggItem, AggKind, AggOp, BUILT_IN_TAGS, CaseArm, ColSpec, ConstDecl, CoreVersion, DataDecl,
    DedupeKeep, DeriveItem, Expr, ExtHostOp, ExtPrimOp, Float64, FunDecl, FunKind, HostOp, Ident,
    JoinKind, JoinOn, LTy, Literal, OutlierMethod, Plan, PrimOp, Program, RowExpr, ScalarTy,
    SortDir, Suffixes, TableTy, TagSet, Ty, WritePrivateTarget, has_cap_or_fn_ty, ty_tag_subtype,
};
use crate::runtime::ir::{
    AsofDirection, AsofJoin, ExecAggOp, ExecCaseArm, ExecDeriveItem, ExecExpr, ExecHostOp,
    ExecPattern, ExecPlan, ExecPrimOp, ExecProgram, ExecPromise, ExecRowExpr,
};

const TY_IN_MEMORY_FILES: &str = "__InMemoryFiles";
const TY_UNRESOLVED_LIST_ELEM: &str = "__UnresolvedElem";
const TY_UNRESOLVED_LIST_ELEM_ALT: &str = "__UnresolvedListElem";
const TAG_FAKE_NET_DEFAULT: &str = "__fake_net_default";

fn is_unresolved_elem_name(name: &str) -> bool {
    name == TY_UNRESOLVED_LIST_ELEM
        || name == TY_UNRESOLVED_LIST_ELEM_ALT
        || name == crate::runtime::ir::TY_UNRESOLVED_EMPTY
}

#[derive(Clone, Debug)]
struct LoopTarget {
    break_lbl: Ident,
    continue_lbl: Ident,
    idx_var: Option<Ident>,
}

#[derive(Clone, Debug)]
struct JoinTargetInfo {
    params: Vec<(Ident, LTy)>,
    ret_lty: Option<LTy>,
}

type FunSig = (Vec<(Ident, LTy)>, TagSet, LTy, bool);

struct LowerCtx {
    prog_shell: Program,
    db_primary_keys: HashMap<(Ident, Ident), Vec<Ident>>,
    fun_sigs: HashMap<Ident, FunSig>,
    counter: usize,
    resolved_var_ltys: HashMap<Ident, LTy>,
    hoisted_row_models: HashMap<Ident, (Ident, Ident, Ident)>,
    hoisted_row_stat_tests: HashMap<Ident, (Ident, Ident)>,
}

impl LowerCtx {
    fn new(prog_shell: Program, db_primary_keys: HashMap<(Ident, Ident), Vec<Ident>>) -> Self {
        Self {
            prog_shell,
            db_primary_keys,
            fun_sigs: HashMap::new(),
            counter: 0,
            resolved_var_ltys: HashMap::new(),
            hoisted_row_models: HashMap::new(),
            hoisted_row_stat_tests: HashMap::new(),
        }
    }

    fn fresh(&mut self, prefix: &str) -> Ident {
        self.counter += 1;
        format!("__core_{prefix}_{}", self.counter)
    }

    fn prog_view(&self) -> Program {
        self.prog_shell.clone()
    }
}

fn clean_fake_allows(ts: &TagSet) -> TagSet {
    ts.remove(TAG_FAKE_NET_DEFAULT)
}

fn lower_ty(ty: &Ty) -> Ty {
    match ty {
        Ty::Data(name) if name == TY_IN_MEMORY_FILES => Ty::ReadFiles,
        Ty::Data(name) if is_unresolved_elem_name(name) => Ty::Unit,
        Ty::Option(inner) => Ty::Option(Box::new(lower_ty(inner))),
        Ty::Result { ok_ty, err_ty } => Ty::Result {
            ok_ty: Box::new(lower_ty(ok_ty)),
            err_ty: Box::new(lower_ty(err_ty)),
        },
        Ty::Tuple(elems) => Ty::Tuple(elems.iter().map(lower_lty).collect()),
        Ty::List(elem) => Ty::List(Box::new(lower_lty(elem))),
        Ty::Map { key, val } => Ty::Map {
            key: Box::new(lower_lty(key)),
            val: Box::new(lower_lty(val)),
        },
        Ty::HttpsAllow { host, allows } => Ty::HttpsAllow {
            host: host.clone(),
            allows: clean_fake_allows(allows),
        },
        Ty::LocalHttpAllow { target, allows } => Ty::LocalHttpAllow {
            target: target.clone(),
            allows: clean_fake_allows(allows),
        },
        Ty::LocalSocketAllow { target, allows } => Ty::LocalSocketAllow {
            target: target.clone(),
            allows: clean_fake_allows(allows),
        },
        Ty::S3Allow { target, allows } => Ty::S3Allow {
            target: target.clone(),
            allows: clean_fake_allows(allows),
        },
        Ty::Fn { params, pc, ret } => Ty::Fn {
            params: params.iter().map(lower_lty).collect(),
            pc: pc.clone(),
            ret: Box::new(lower_lty(ret)),
        },
        Ty::Table(tt) => Ty::Table(lower_table_ty(tt)),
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
        | Ty::DynamicTable(_)
        | Ty::Chart(_)
        | Ty::Report(_)
        | Ty::Profile(_)
        | Ty::LinearModel
        | Ty::StatTest
        | Ty::Args
        | Ty::Clock
        | Ty::Console(_)
        | Ty::ReadFiles
        | Ty::WriteFiles { .. }
        | Ty::ReadDB(_)
        | Ty::WriteTable { .. }
        | Ty::RawReadDB(_)
        | Ty::Secret(_)
        | Ty::Declassify(_) => ty.clone(),
        Ty::FakeSecret => Ty::Secret("__FakeSecret".to_string()),
    }
}

fn lower_lty(lty: &LTy) -> LTy {
    let ty = lower_ty(&lty.ty);
    let mut tags = clean_fake_allows(&lty.tags);
    if matches!(ty, Ty::Secret(_)) {
        tags = tags.insert("secret");
    }
    LTy::new(ty, tags)
}

fn lower_scalar_ty(s: &ScalarTy) -> ScalarTy {
    match s {
        ScalarTy::Option(inner) => ScalarTy::Option(Box::new(lower_scalar_ty(inner))),
        ScalarTy::Data(name) if name == TY_IN_MEMORY_FILES || is_unresolved_elem_name(name) => {
            ScalarTy::Unit
        }
        other => other.clone(),
    }
}

fn raw_table_ty(tt: &TableTy) -> TableTy {
    TableTy {
        cols: tt
            .cols
            .iter()
            .map(|c| ColSpec {
                bucketed: false,
                agg_kind: AggKind::Raw,
                ..c.clone()
            })
            .collect(),
        row_tags: tt.row_tags.clone(),
        order_tags: tt.order_tags.clone(),
        grouped_by: None,
        summarized: false,
        distinct_by: None,
    }
}

fn lower_table_ty(tt: &TableTy) -> TableTy {
    TableTy {
        cols: tt
            .cols
            .iter()
            .map(|c| ColSpec {
                ty: lower_scalar_ty(&c.ty),
                ..c.clone()
            })
            .collect(),
        ..tt.clone()
    }
}

fn contains_unresolved_list(ty: &Ty) -> bool {
    match ty {
        Ty::Data(name) => is_unresolved_elem_name(name),
        Ty::List(el) => contains_unresolved_list(&el.ty),
        Ty::Option(inner) => contains_unresolved_list(inner),
        Ty::Result { ok_ty, err_ty } => {
            contains_unresolved_list(ok_ty) || contains_unresolved_list(err_ty)
        }
        Ty::Tuple(elems) => elems.iter().any(|e| contains_unresolved_list(&e.ty)),
        Ty::Map { key, val } => {
            contains_unresolved_list(&key.ty) || contains_unresolved_list(&val.ty)
        }
        _ => false,
    }
}

/// Collect concrete types for variables initially initialized with `var x = []` (unresolved element)
/// or `none` (`NoneLit(Unit)`) and refined in subsequent loop `state_vars`, `Join` params, or calls.
fn unwrap_surface_coerces(mut e: &ExecExpr) -> &ExecExpr {
    while let ExecExpr::Prim {
        op: ExecPrimOp::SurfaceTypeCoerce,
        args,
    } = e
        && args.len() == 1
    {
        e = &args[0];
    }
    e
}

fn record_var_ty_only(v: &str, ty: &Ty, out: &mut HashMap<Ident, LTy>) {
    if !contains_unresolved_list(ty) {
        let clean = LTy::public(lower_ty(ty));
        out.entry(v.to_string()).or_insert(clean);
    }
}

fn collect_refined_var_ltys(
    expr: &ExecExpr,
    expected_ret: Option<&Ty>,
    fun_sigs: &HashMap<Ident, FunSig>,
    out: &mut HashMap<Ident, LTy>,
) {
    let mut stack: Vec<(&ExecExpr, Option<Ty>)> = vec![(expr, expected_ret.map(lower_ty))];
    while let Some((cur, exp_ty)) = stack.pop() {
        if let Some(ref et) = exp_ty
            && let ExecExpr::Var(v) = unwrap_surface_coerces(cur)
        {
            record_var_ty_only(v, et, out);
        }
        match cur {
            ExecExpr::ForLoop {
                state_vars,
                iter_expr,
                body,
                after,
                ..
            } => {
                for (name, lty) in state_vars {
                    if !contains_unresolved_list(&lty.ty) {
                        let clean = lower_lty(lty);
                        out.entry(name.clone())
                            .and_modify(|prev| {
                                prev.tags = prev.tags.union(&clean.tags);
                                if contains_unresolved_list(&prev.ty) {
                                    prev.ty = clean.ty.clone();
                                }
                            })
                            .or_insert(clean);
                    }
                }
                stack.push((iter_expr, None));
                stack.push((body, None));
                stack.push((after, None));
            }
            ExecExpr::WhileLoop {
                cond,
                state_vars,
                body,
                after,
            } => {
                for (name, lty) in state_vars {
                    if !contains_unresolved_list(&lty.ty) {
                        let clean = lower_lty(lty);
                        out.entry(name.clone())
                            .and_modify(|prev| {
                                prev.tags = prev.tags.union(&clean.tags);
                                if contains_unresolved_list(&prev.ty) {
                                    prev.ty = clean.ty.clone();
                                }
                            })
                            .or_insert(clean);
                    }
                }
                stack.push((cond, None));
                stack.push((body, None));
                stack.push((after, None));
            }
            ExecExpr::Join {
                params, rhs, body, ..
            } => {
                for (name, lty) in params {
                    if !contains_unresolved_list(&lty.ty) {
                        out.insert(name.clone(), lower_lty(lty));
                    }
                }
                stack.push((rhs, exp_ty.clone()));
                stack.push((body, exp_ty));
            }
            ExecExpr::LetE {
                name,
                lty,
                bound,
                body,
            } => {
                let resolved_bound_ty = if !contains_unresolved_list(&lty.ty) {
                    out.entry(name.clone()).or_insert_with(|| lower_lty(lty));
                    Some(lower_ty(&lty.ty))
                } else {
                    None
                };
                stack.push((bound, resolved_bound_ty));
                stack.push((body, exp_ty));
            }
            ExecExpr::IfE {
                cond,
                then_br,
                else_br,
            } => {
                stack.push((cond, None));
                stack.push((then_br, exp_ty.clone()));
                stack.push((else_br, exp_ty));
            }
            ExecExpr::CaseE { scrut, arms } => {
                stack.push((scrut, None));
                for a in arms {
                    stack.push((&a.body, exp_ty.clone()));
                }
            }
            ExecExpr::App { fn_expr, args } => {
                stack.push((fn_expr, None));
                for a in args {
                    stack.push((a, None));
                }
            }
            ExecExpr::Call { fn_name, args } => {
                let params = fun_sigs.get(fn_name).map(|sig| &sig.0);
                for (idx, a) in args.iter().enumerate() {
                    let arg_exp = params
                        .and_then(|ps| ps.get(idx))
                        .filter(|(_, plty)| !contains_unresolved_list(&plty.ty))
                        .map(|(_, plty)| lower_ty(&plty.ty));
                    stack.push((a, arg_exp));
                }
            }
            ExecExpr::Prim {
                op: ExecPrimOp::SurfaceTypeCoerce,
                args,
            } if args.len() == 1 => {
                stack.push((&args[0], exp_ty));
            }
            ExecExpr::Jump { args, .. }
            | ExecExpr::Tuple(args)
            | ExecExpr::Ctor { args, .. }
            | ExecExpr::Prim { args, .. }
            | ExecExpr::Host { args, .. } => {
                for a in args {
                    stack.push((a, None));
                }
            }
            ExecExpr::Proj { tup, .. }
            | ExecExpr::Assert { cond: tup, .. }
            | ExecExpr::Fail(tup) => {
                stack.push((tup, None));
            }
            ExecExpr::Stop {
                detail: Some(d), ..
            } => stack.push((d, None)),
            ExecExpr::Stop { detail: None, .. }
            | ExecExpr::Lit(_)
            | ExecExpr::Var(_)
            | ExecExpr::ConstRef(_)
            | ExecExpr::TableLit { .. }
            | ExecExpr::Lam { .. }
            | ExecExpr::Rel(_)
            | ExecExpr::CheckPromise { .. } => {}
        }
    }
}

enum LoweredPrim {
    Identity,
    Prim(PrimOp),
    Host(HostOp),
}

fn lower_prim_op(op: &ExecPrimOp) -> LoweredPrim {
    let ext = |e: ExtPrimOp| LoweredPrim::Prim(PrimOp::Ext(Box::new(e)));
    match op {
        ExecPrimOp::SurfaceTypeCoerce => LoweredPrim::Identity,
        ExecPrimOp::Core(cop) => LoweredPrim::Prim(match cop {
            PrimOp::TableConcat(tt) => PrimOp::TableConcat(lower_table_ty(tt)),
            PrimOp::UpcastLTy(l) => PrimOp::UpcastLTy(lower_lty(l)),
            PrimOp::ListLit(l) => PrimOp::ListLit(lower_lty(l)),
            PrimOp::MapLit { key_lty, val_lty } => PrimOp::MapLit {
                key_lty: lower_lty(key_lty),
                val_lty: lower_lty(val_lty),
            },
            PrimOp::SomeVal(t) => PrimOp::SomeVal(lower_ty(t)),
            PrimOp::OkVal(t) => PrimOp::OkVal(lower_ty(t)),
            PrimOp::ErrVal(t) => PrimOp::ErrVal(lower_ty(t)),
            other => other.clone(),
        }),
        ExecPrimOp::RebindFakeSecret(name) => LoweredPrim::Host(HostOp::Ext(Box::new(
            ExtHostOp::RebindFakeSecret(name.clone()),
        ))),
        ExecPrimOp::AddFloat => ext(ExtPrimOp::AddFloat),
        ExecPrimOp::SubFloat => ext(ExtPrimOp::SubFloat),
        ExecPrimOp::MulFloat => ext(ExtPrimOp::MulFloat),
        ExecPrimOp::DivFloat => ext(ExtPrimOp::DivFloat),
        ExecPrimOp::NegFloat => ext(ExtPrimOp::NegFloat),
        ExecPrimOp::AbsFloat => ext(ExtPrimOp::AbsFloat),
        ExecPrimOp::AbsDecimal => ext(ExtPrimOp::AbsDecimal),
        ExecPrimOp::AbsInt => ext(ExtPrimOp::AbsInt),
        ExecPrimOp::RoundFloat => ext(ExtPrimOp::RoundFloat),
        ExecPrimOp::RoundFloatEven => ext(ExtPrimOp::RoundFloatEven),
        ExecPrimOp::RoundDecimal => ext(ExtPrimOp::RoundDecimal),
        ExecPrimOp::RoundDecimalEven => ext(ExtPrimOp::RoundDecimalEven),
        ExecPrimOp::CeilFloat => ext(ExtPrimOp::CeilFloat),
        ExecPrimOp::FloorFloat => ext(ExtPrimOp::FloorFloat),
        ExecPrimOp::TruncFloat => ext(ExtPrimOp::TruncFloat),
        ExecPrimOp::CeilDecimal => ext(ExtPrimOp::CeilDecimal),
        ExecPrimOp::FloorDecimal => ext(ExtPrimOp::FloorDecimal),
        ExecPrimOp::TruncDecimal => ext(ExtPrimOp::TruncDecimal),
        ExecPrimOp::IntToFloat => ext(ExtPrimOp::IntToFloat),
        ExecPrimOp::DecToFloat => ext(ExtPrimOp::DecToFloat),
        ExecPrimOp::ValToText => ext(ExtPrimOp::ValToText),
        ExecPrimOp::LowerText => ext(ExtPrimOp::LowerText),
        ExecPrimOp::UpperText => ext(ExtPrimOp::UpperText),
        ExecPrimOp::TextLen => ext(ExtPrimOp::TextLen),
        ExecPrimOp::SliceText => ext(ExtPrimOp::SliceText),
        ExecPrimOp::StartsWithText => ext(ExtPrimOp::StartsWithText),
        ExecPrimOp::EndsWithText => ext(ExtPrimOp::EndsWithText),
        ExecPrimOp::RegexMatch => ext(ExtPrimOp::RegexMatch),
        ExecPrimOp::RegexExtract => ext(ExtPrimOp::RegexExtract),
        ExecPrimOp::RegexReplace => ext(ExtPrimOp::RegexReplace),
        ExecPrimOp::JsonGet => ext(ExtPrimOp::JsonGet),
        ExecPrimOp::TryParseDate => ext(ExtPrimOp::TryParseDate),
        ExecPrimOp::TryParseInt => ext(ExtPrimOp::TryParseInt),
        ExecPrimOp::TryParseDecimal => ext(ExtPrimOp::TryParseDecimal),
        ExecPrimOp::TryParseFloat => ext(ExtPrimOp::TryParseFloat),
        ExecPrimOp::InList => ext(ExtPrimOp::InList),
        ExecPrimOp::IsVariant(n) => ext(ExtPrimOp::IsVariant(n.clone())),
        ExecPrimOp::ClampInt => ext(ExtPrimOp::ClampInt),
        ExecPrimOp::ClampFloat => ext(ExtPrimOp::ClampFloat),
        ExecPrimOp::ClampDecimal => ext(ExtPrimOp::ClampDecimal),
        ExecPrimOp::RoundToFloat => ext(ExtPrimOp::RoundToFloat),
        ExecPrimOp::RoundToFloatEven => ext(ExtPrimOp::RoundToFloatEven),
        ExecPrimOp::DateTruncUnit(u) => ext(ExtPrimOp::DateTruncUnit(u.clone())),
        ExecPrimOp::DateTruncDuration => ext(ExtPrimOp::DateTruncDuration),
        ExecPrimOp::MonthsBetween => ext(ExtPrimOp::MonthsBetween),
        ExecPrimOp::InTz => ext(ExtPrimOp::InTz),
        ExecPrimOp::DateInTz => ext(ExtPrimOp::DateInTz),
        ExecPrimOp::AddDays => ext(ExtPrimOp::AddDays),
        ExecPrimOp::DaysBetween => ext(ExtPrimOp::DaysBetween),
        ExecPrimOp::DateYear => ext(ExtPrimOp::DateYear),
        ExecPrimOp::AtMidnightInTz => ext(ExtPrimOp::AtMidnightInTz),
        ExecPrimOp::MakeDuration => ext(ExtPrimOp::MakeDuration),
        ExecPrimOp::ListFirst => ext(ExtPrimOp::ListFirst),
        ExecPrimOp::ListFirstBang => ext(ExtPrimOp::ListFirstBang),
        ExecPrimOp::TableEmpty => ext(ExtPrimOp::TableEmpty),
        ExecPrimOp::TableFirstBang(rt) => ext(ExtPrimOp::TableFirstBang(rt.clone())),
        ExecPrimOp::TableRowsToList(rt) => ext(ExtPrimOp::TableRowsToList(rt.clone())),
        ExecPrimOp::TableColSum(c) => ext(ExtPrimOp::TableColSum(c.clone())),
        ExecPrimOp::TableColMean(c) => ext(ExtPrimOp::TableColMean(c.clone())),
        ExecPrimOp::TableColStddev(c) => ext(ExtPrimOp::TableColStddev(c.clone())),
        ExecPrimOp::TableBuildDynamic(tt) => ext(ExtPrimOp::TableBuildDynamic(lower_table_ty(tt))),
        ExecPrimOp::TableCoerce(tt) => {
            ext(ExtPrimOp::TableCoerce(raw_table_ty(&lower_table_ty(tt))))
        }
        ExecPrimOp::RecordField {
            type_name,
            field_name,
            field_idx,
        } => ext(ExtPrimOp::RecordField {
            type_name: type_name.clone(),
            field_name: field_name.clone(),
            field_idx: BigInt::from(*field_idx as u64),
        }),
        ExecPrimOp::StatsWelchTTest { col } => ext(ExtPrimOp::StatsWelchTTest(col.clone())),
        ExecPrimOp::StatsCorrSpearman { col_x, col_y } => ext(ExtPrimOp::StatsCorrSpearman {
            col_x: col_x.clone(),
            col_y: col_y.clone(),
        }),
        ExecPrimOp::LinearModelPredict => ext(ExtPrimOp::LinearModelPredict),
        ExecPrimOp::StatsChiSquareIndependence { col_x, col_y } => {
            ext(ExtPrimOp::StatsChiSquareIndependence {
                col_x: col_x.clone(),
                col_y: col_y.clone(),
            })
        }
        ExecPrimOp::StatsChiSquareGof { observed, expected } => ext(ExtPrimOp::StatsChiSquareGof {
            observed: observed.clone(),
            expected: expected.clone(),
        }),
        ExecPrimOp::StatsOutliers {
            col,
            method,
            flag_col,
            flag_tags,
        } => ext(ExtPrimOp::StatsOutliers {
            col: col.clone(),
            method: match method {
                crate::stats::OutlierMethod::ZScore => OutlierMethod::ZScore,
                crate::stats::OutlierMethod::Iqr => OutlierMethod::Iqr,
            },
            flag_col: flag_col.clone(),
            flag_tags: flag_tags.clone(),
        }),
        ExecPrimOp::TableProfileEx { row_tags, col_tags } => ext(ExtPrimOp::TableProfileEx {
            row_tags: row_tags.clone(),
            col_tags: col_tags.clone(),
        }),
        ExecPrimOp::ChartMakeEx {
            kind,
            x_col,
            y_col,
            color_col,
            value_col,
            has_title_expr,
            has_trendline_expr,
            has_bins_expr,
        } => ext(ExtPrimOp::ChartMakeEx {
            kind: *kind,
            x_col: x_col.clone(),
            y_col: y_col.clone(),
            color_col: color_col.clone(),
            value_col: value_col.clone(),
            has_title_expr: *has_title_expr,
            has_trendline_expr: *has_trendline_expr,
            has_bins_expr: *has_bins_expr,
        }),
        ExecPrimOp::OptSubInt => ext(ExtPrimOp::OptSubInt),
        ExecPrimOp::OptSubDec => ext(ExtPrimOp::OptSubDec),
        ExecPrimOp::OptSubFloat => ext(ExtPrimOp::OptSubFloat),
        ExecPrimOp::TableEq => ext(ExtPrimOp::TableEq),
        ExecPrimOp::FormatCsv => ext(ExtPrimOp::FormatCsv),
        ExecPrimOp::JsonEncode { row_fields } => ext(ExtPrimOp::JsonEncode(row_fields.clone())),
        ExecPrimOp::ListJoin => ext(ExtPrimOp::ListJoin),
        ExecPrimOp::PromiseAll => ext(ExtPrimOp::PromiseAll),
        ExecPrimOp::ReportAddHeading { level } => {
            ext(ExtPrimOp::ReportAddHeading(BigInt::from(u64::from(*level))))
        }
        ExecPrimOp::ReportAddMarkdown => ext(ExtPrimOp::ReportAddMarkdown),
        ExecPrimOp::ReportAddKpiRow => ext(ExtPrimOp::ReportAddKpiRow),
        ExecPrimOp::ReportAddCallout { kind } => ext(ExtPrimOp::ReportAddCallout(kind.clone())),
        ExecPrimOp::ReportAddProfile => ext(ExtPrimOp::ReportAddProfile),
        ExecPrimOp::ReportAddTabs => ext(ExtPrimOp::ReportAddTabs),
        ExecPrimOp::PromiseUnique(cols) => LoweredPrim::Prim(PrimOp::PromiseUnique(cols.clone())),
    }
}

fn lower_host_op(op: &ExecHostOp, arg_count: usize) -> HostOp {
    let ext = |e: ExtHostOp| HostOp::Ext(Box::new(e));
    match op {
        ExecHostOp::Core(cop) => match cop {
            HostOp::HttpsGetJson if arg_count == 3 => ext(ExtHostOp::HttpsGetJsonEx),
            HostOp::FakeHttps { host, allows } => HostOp::FakeHttps {
                host: host.clone(),
                allows: clean_fake_allows(allows),
            },
            other => other.clone(),
        },
        ExecHostOp::WritePrivate { inner } => {
            let tg = match inner {
                HostOp::WriteReportHtml => WritePrivateTarget::WriteReportHtml,
                HostOp::WriteParquet => WritePrivateTarget::WriteParquet,
                HostOp::WriteArrow => WritePrivateTarget::WriteArrow,
                HostOp::WriteXlsx => WritePrivateTarget::WriteXlsx,
                _ => WritePrivateTarget::WriteFile,
            };
            ext(ExtHostOp::WritePrivate(tg))
        }
        ExecHostOp::FakeArgsOf => ext(ExtHostOp::FakeArgsOf),
        ExecHostOp::ArgsFirst => ext(ExtHostOp::ArgsFirst),
        ExecHostOp::FakeFilesInMemory => ext(ExtHostOp::FakeFilesInMemory),
        ExecHostOp::FakeWriteFiles { root, allows } => ext(ExtHostOp::FakeWriteFiles {
            root: root.clone(),
            allows: clean_fake_allows(allows),
        }),
        ExecHostOp::FakeFilesMakeWriter { root, allows } => ext(ExtHostOp::FakeFilesMakeWriter {
            root: root.clone(),
            allows: clean_fake_allows(allows),
        }),
        ExecHostOp::FakeWriteFilesMap => ext(ExtHostOp::FakeWriteFilesMap),
        ExecHostOp::FakeWriteFilesPaths => ext(ExtHostOp::FakeWriteFilesPaths),
        ExecHostOp::FakeDbInMemory { db, table_names } => ext(ExtHostOp::FakeDbInMemory {
            db: db.clone(),
            table_names: table_names.clone(),
        }),
        ExecHostOp::FakeWriteTable {
            db,
            table,
            dest_cols,
            dest_row_tags,
            allows,
        } => ext(ExtHostOp::FakeWriteTable {
            db: db.clone(),
            table: table.clone(),
            dest_cols: dest_cols.clone(),
            dest_row_tags: dest_row_tags.clone(),
            allows: clean_fake_allows(allows),
        }),
        ExecHostOp::FakeWriteTableUpsertCount => ext(ExtHostOp::FakeWriteTableUpsertCount),
        ExecHostOp::FakeWriteTableRowCount => ext(ExtHostOp::FakeWriteTableRowCount),
        ExecHostOp::FakeConsoleLines => ext(ExtHostOp::FakeConsoleLines),
        ExecHostOp::FakeConsoleErrors => ext(ExtHostOp::FakeConsoleErrors),
        ExecHostOp::FakeConsoleTables => ext(ExtHostOp::FakeConsoleTables),
        ExecHostOp::ConsolePrintDynamicTable => ext(ExtHostOp::ConsolePrintDynamicTable),
        ExecHostOp::ConsolePrintChart => ext(ExtHostOp::ConsolePrintChart),
        ExecHostOp::ConsolePrintProfile => ext(ExtHostOp::ConsolePrintProfile),
        ExecHostOp::ReadJsonl(s) => ext(ExtHostOp::ReadJsonl(s.clone())),
        ExecHostOp::OpenSqlite => ext(ExtHostOp::OpenSqlite),
        ExecHostOp::ReadCsvEx {
            schema,
            error_on_bad_rows,
            coerce_integral_floats,
            require_verified,
        } => ext(ExtHostOp::ReadCsvEx {
            schema: schema.clone(),
            error_on_bad_rows: *error_on_bad_rows,
            coerce_integral_floats: *coerce_integral_floats,
            require_verified: *require_verified,
        }),
        ExecHostOp::ReadParquetVerified(s) => ext(ExtHostOp::ReadParquetVerified(s.clone())),
        ExecHostOp::ReadParquet { table, .. } => HostOp::ReadParquet(table.clone()),
        ExecHostOp::ReadArrow { table, .. } => HostOp::ReadArrow(table.clone()),
        ExecHostOp::ReadXlsx { schema, sheet } => ext(ExtHostOp::ReadXlsx {
            schema: schema.clone(),
            sheet: sheet.clone(),
        }),
        ExecHostOp::WriteCsv => ext(ExtHostOp::WriteCsv),
        ExecHostOp::WriteJsonl => ext(ExtHostOp::WriteJsonl),
        ExecHostOp::WriteReportMarkdown => ext(ExtHostOp::WriteReportMarkdown),
        ExecHostOp::WriteChartSvg => ext(ExtHostOp::WriteChartSvg),
        ExecHostOp::WriteTableUpsert { key_col, allows } => ext(ExtHostOp::WriteTableUpsert {
            key_col: key_col.clone(),
            allows: clean_fake_allows(allows),
        }),
        ExecHostOp::RawSqlQuery {
            db,
            sql,
            out_schema,
        } => ext(ExtHostOp::RawSqlQuery {
            db: db.clone(),
            sql: sql.clone(),
            out_schema: lower_table_ty(out_schema),
        }),
        ExecHostOp::FakeHttps { host, allows } => ext(ExtHostOp::FakeHttps {
            host: host.clone(),
            allows: clean_fake_allows(allows),
        }),
        ExecHostOp::FakeHttpsRequests => ext(ExtHostOp::FakeHttpsRequests),
        ExecHostOp::FakeHttpsBodies => ext(ExtHostOp::FakeHttpsBodies),
        ExecHostOp::HttpsPostJson => ext(ExtHostOp::HttpsPostJson),
        ExecHostOp::HttpsPutJson => ext(ExtHostOp::HttpsPutJson),
        ExecHostOp::FakeLocalHttp { target, allows } => ext(ExtHostOp::FakeLocalHttp {
            target: target.clone(),
            allows: clean_fake_allows(allows),
        }),
        ExecHostOp::FakeLocalSocket { target, allows } => ext(ExtHostOp::FakeLocalSocket {
            target: target.clone(),
            allows: clean_fake_allows(allows),
        }),
        ExecHostOp::RebindFakeHttps { host, allows } => ext(ExtHostOp::RebindFakeHttps {
            host: host.clone(),
            allows: clean_fake_allows(allows),
        }),
        ExecHostOp::RebindFakeLocalHttp { target, allows } => ext(ExtHostOp::RebindFakeLocalHttp {
            target: target.clone(),
            allows: clean_fake_allows(allows),
        }),
        ExecHostOp::RebindFakeLocalSocket { target, allows } => {
            ext(ExtHostOp::RebindFakeLocalSocket {
                target: target.clone(),
                allows: clean_fake_allows(allows),
            })
        }
        ExecHostOp::FakeLocalHttpRequests => ext(ExtHostOp::FakeLocalHttpRequests),
        ExecHostOp::FakeLocalHttpBodies => ext(ExtHostOp::FakeLocalHttpBodies),
        ExecHostOp::FakeLocalSocketRequests => ext(ExtHostOp::FakeLocalSocketRequests),
        ExecHostOp::FakeLocalSocketBodies => ext(ExtHostOp::FakeLocalSocketBodies),
        ExecHostOp::LocalHttpGetJson => ext(ExtHostOp::LocalHttpGetJson),
        ExecHostOp::LocalHttpPostJson => ext(ExtHostOp::LocalHttpPostJson),
        ExecHostOp::LocalHttpPutJson => ext(ExtHostOp::LocalHttpPutJson),
        ExecHostOp::LocalHttpDeleteJson => ext(ExtHostOp::LocalHttpDeleteJson),
        ExecHostOp::FakeS3 { target, allows } => ext(ExtHostOp::FakeS3 {
            target: target.clone(),
            allows: allows.clone(),
        }),
        ExecHostOp::S3List => ext(ExtHostOp::S3List),
        ExecHostOp::S3ReadParquet { table, .. } => {
            ext(ExtHostOp::S3ReadParquet(lower_table_ty(table)))
        }
        ExecHostOp::LocalSocketGetJson => ext(ExtHostOp::LocalSocketGetJson),
        ExecHostOp::LocalSocketPostJson => ext(ExtHostOp::LocalSocketPostJson),
        ExecHostOp::LocalSocketPutJson => ext(ExtHostOp::LocalSocketPutJson),
        ExecHostOp::LocalSocketDeleteJson => ext(ExtHostOp::LocalSocketDeleteJson),
        ExecHostOp::JsonParseTable(s) => ext(ExtHostOp::JsonParseTable(s.clone())),
        ExecHostOp::JsonHas => ext(ExtHostOp::JsonHas),
        ExecHostOp::JsonBoolAt => ext(ExtHostOp::JsonBoolAt),
        ExecHostOp::JsonTextAt => ext(ExtHostOp::JsonTextAt),
        ExecHostOp::JsonIntAt => ext(ExtHostOp::JsonIntAt),
    }
}

fn collect_row_expr_outer_vars(re: &ExecRowExpr, out: &mut Vec<Ident>) {
    let mut stack = vec![re];
    while let Some(cur) = stack.pop() {
        match cur {
            ExecRowExpr::OuterVar(name) => {
                if !out.contains(name) {
                    out.push(name.clone());
                }
            }
            ExecRowExpr::Prim { args, .. } | ExecRowExpr::CallPure { args, .. } => {
                for a in args {
                    stack.push(a);
                }
            }
            ExecRowExpr::IfE {
                cond,
                then_br,
                else_br,
            } => {
                stack.push(cond);
                stack.push(then_br);
                stack.push(else_br);
            }
            ExecRowExpr::Coalesce {
                opt_expr,
                default_expr,
            } => {
                stack.push(opt_expr);
                stack.push(default_expr);
            }
            ExecRowExpr::Lit(_) | ExecRowExpr::Col(_) | ExecRowExpr::ConstRef(_) => {}
        }
    }
}

fn collect_plan_outer_vars(plan: &ExecPlan, out: &mut Vec<Ident>) {
    let mut stack = vec![plan];
    while let Some(cur) = stack.pop() {
        match cur {
            ExecPlan::SourceExpr(_) | ExecPlan::SourceDB { .. } => {}
            ExecPlan::Select { input, .. }
            | ExecPlan::Drop { input, .. }
            | ExecPlan::Rename { input, .. }
            | ExecPlan::Distinct { input, .. }
            | ExecPlan::DedupeBy { input, .. }
            | ExecPlan::Sort { input, .. }
            | ExecPlan::Limit { input, .. }
            | ExecPlan::GroupBy { input, .. }
            | ExecPlan::SuppressSmallGroups { input, .. }
            | ExecPlan::SuppressSmallCells { input, .. }
            | ExecPlan::Shuffle { input, .. }
            | ExecPlan::Window { input, .. }
            | ExecPlan::FillGaps { input, .. }
            | ExecPlan::PivotWider { input, .. }
            | ExecPlan::Unnest { input, .. }
            | ExecPlan::PivotLonger { input, .. }
            | ExecPlan::Crosstab { input, .. }
            | ExecPlan::Redact { input, .. }
            | ExecPlan::Pseudonymize { input, .. } => stack.push(input),
            ExecPlan::Derive { input, items } => {
                for item in items {
                    if let ExecDeriveItem::ColExpr { expr, .. }
                    | ExecDeriveItem::SummaryCol { expr, .. } = item
                    {
                        collect_row_expr_outer_vars(expr, out);
                    }
                }
                stack.push(input);
            }
            ExecPlan::Filter { input, pred } => {
                collect_row_expr_outer_vars(pred, out);
                stack.push(input);
            }
            ExecPlan::Summarize { input, aggs, .. } => {
                for agg in aggs {
                    if let Some(arg) = &agg.arg {
                        collect_row_expr_outer_vars(arg, out);
                    }
                }
                stack.push(input);
            }
            ExecPlan::Join { left, right, .. }
            | ExecPlan::AsofJoin { left, right, .. }
            | ExecPlan::Union { left, right } => {
                stack.push(left);
                stack.push(right);
            }
        }
    }
}

fn lower_row_expr(
    ctx: &LowerCtx,
    env: &[(Ident, LTy)],
    cols: &[ColSpec],
    re: &ExecRowExpr,
) -> Result<RowExpr, String> {
    enum RowWork<'a> {
        Visit(&'a ExecRowExpr),
        BuildInList {
            n_items: usize,
        },
        BuildPrim {
            op: &'a ExecPrimOp,
            argc: usize,
        },
        BuildLinearPredict {
            slope_var: Ident,
            intercept_var: Ident,
        },
        BuildIfE,
        BuildCoalesce,
        BuildCallPure {
            fn_name: &'a Ident,
            argc: usize,
        },
    }
    let mut work = vec![RowWork::Visit(re)];
    let mut out: Vec<RowExpr> = Vec::new();
    while let Some(task) = work.pop() {
        match task {
            RowWork::Visit(cur) => match cur {
                ExecRowExpr::Lit(l) => out.push(RowExpr::Lit(lower_literal(l))),
                ExecRowExpr::Col(c) => out.push(RowExpr::Col(c.clone())),
                ExecRowExpr::OuterVar(v) => out.push(RowExpr::OuterVar(v.clone())),
                ExecRowExpr::ConstRef(c) => out.push(RowExpr::ConstRef(c.clone())),
                ExecRowExpr::Prim { op, args } => {
                    if matches!(op, ExecPrimOp::LinearModelPredict)
                        && args.len() == 2
                        && let ExecRowExpr::OuterVar(m_name) = &args[0]
                        && let Some((slope_v, intercept_v, _)) = ctx.hoisted_row_models.get(m_name)
                    {
                        work.push(RowWork::BuildLinearPredict {
                            slope_var: slope_v.clone(),
                            intercept_var: intercept_v.clone(),
                        });
                        work.push(RowWork::Visit(&args[1]));
                    } else if let ExecPrimOp::RecordField { field_idx, .. } = op
                        && args.len() == 1
                        && let ExecRowExpr::OuterVar(v_name) = &args[0]
                        && let Some(hoisted_v) = ctx
                            .hoisted_row_models
                            .get(v_name)
                            .map(|(s, i, r)| match *field_idx {
                                0 => s.clone(),
                                1 => i.clone(),
                                _ => r.clone(),
                            })
                            .or_else(|| {
                                ctx.hoisted_row_stat_tests.get(v_name).map(|(st, pv)| {
                                    if *field_idx == 0 {
                                        st.clone()
                                    } else {
                                        pv.clone()
                                    }
                                })
                            })
                    {
                        out.push(RowExpr::OuterVar(hoisted_v));
                    } else if matches!(op, ExecPrimOp::InList)
                        && args.len() == 2
                        && let ExecRowExpr::Prim {
                            op: ExecPrimOp::Core(PrimOp::ListLit(_)),
                            args: items,
                        } = &args[1]
                    {
                        work.push(RowWork::BuildInList {
                            n_items: items.len(),
                        });
                        for item in items.iter().rev() {
                            work.push(RowWork::Visit(item));
                        }
                        work.push(RowWork::Visit(&args[0]));
                    } else {
                        if matches!(lower_prim_op(op), LoweredPrim::Host(_)) {
                            return Err(
                                "host operation cannot appear inside row expression".to_string()
                            );
                        }
                        work.push(RowWork::BuildPrim {
                            op,
                            argc: args.len(),
                        });
                        for arg in args.iter().rev() {
                            work.push(RowWork::Visit(arg));
                        }
                    }
                }
                ExecRowExpr::IfE {
                    cond,
                    then_br,
                    else_br,
                } => {
                    work.push(RowWork::BuildIfE);
                    work.push(RowWork::Visit(else_br));
                    work.push(RowWork::Visit(then_br));
                    work.push(RowWork::Visit(cond));
                }
                ExecRowExpr::Coalesce {
                    opt_expr,
                    default_expr,
                } => {
                    work.push(RowWork::BuildCoalesce);
                    work.push(RowWork::Visit(default_expr));
                    work.push(RowWork::Visit(opt_expr));
                }
                ExecRowExpr::CallPure { fn_name, args } => {
                    work.push(RowWork::BuildCallPure {
                        fn_name,
                        argc: args.len(),
                    });
                    for arg in args.iter().rev() {
                        work.push(RowWork::Visit(arg));
                    }
                }
            },
            RowWork::BuildInList { n_items } => {
                let start = out.len() - n_items;
                let items: Vec<RowExpr> = out.drain(start..).collect();
                let clhs = out.pop().ok_or("unreachable row in-list lhs")?;
                if items.is_empty() {
                    out.push(RowExpr::IfE {
                        cond: Box::new(RowExpr::Prim {
                            op: PrimOp::Eq,
                            args: vec![clhs.clone(), clhs],
                        }),
                        then_br: Box::new(RowExpr::Lit(Literal::Bool(false))),
                        else_br: Box::new(RowExpr::Lit(Literal::Bool(false))),
                    });
                } else {
                    let mut iter = items.into_iter();
                    let first = iter.next().ok_or("unreachable non-empty list")?;
                    let mut acc = RowExpr::Prim {
                        op: PrimOp::Eq,
                        args: vec![clhs.clone(), first],
                    };
                    for item in iter {
                        let cmp = RowExpr::Prim {
                            op: PrimOp::Eq,
                            args: vec![clhs.clone(), item],
                        };
                        acc = RowExpr::Prim {
                            op: PrimOp::OrBool,
                            args: vec![acc, cmp],
                        };
                    }
                    out.push(acc);
                }
            }
            RowWork::BuildPrim { op, argc } => {
                let start = out.len() - argc;
                let lowered_args: Vec<RowExpr> = out.drain(start..).collect();
                let LoweredPrim::Prim(cop) = lower_prim_op(op) else {
                    return Err("host operation cannot appear inside row expression".to_string());
                };
                out.push(RowExpr::Prim {
                    op: cop,
                    args: lowered_args,
                });
            }
            RowWork::BuildLinearPredict {
                slope_var,
                intercept_var,
            } => {
                let lx = out.pop().ok_or("row linear predict argument missing")?;
                let (x_sty, _) =
                    check_row_expr(&ctx.prog_shell, env, cols, &lx).map_err(|e| e.to_string())?;
                let lx_float = match x_sty {
                    ScalarTy::Int => RowExpr::Prim {
                        op: PrimOp::Ext(Box::new(ExtPrimOp::IntToFloat)),
                        args: vec![lx],
                    },
                    ScalarTy::Decimal => RowExpr::Prim {
                        op: PrimOp::Ext(Box::new(ExtPrimOp::DecToFloat)),
                        args: vec![lx],
                    },
                    _ => lx,
                };
                out.push(RowExpr::Prim {
                    op: PrimOp::Ext(Box::new(ExtPrimOp::AddFloat)),
                    args: vec![
                        RowExpr::Prim {
                            op: PrimOp::Ext(Box::new(ExtPrimOp::MulFloat)),
                            args: vec![RowExpr::OuterVar(slope_var), lx_float],
                        },
                        RowExpr::OuterVar(intercept_var),
                    ],
                });
            }
            RowWork::BuildIfE => {
                let else_br = out.pop().ok_or("row if else missing")?;
                let then_br = out.pop().ok_or("row if then missing")?;
                let cond = out.pop().ok_or("row if cond missing")?;
                out.push(RowExpr::IfE {
                    cond: Box::new(cond),
                    then_br: Box::new(then_br),
                    else_br: Box::new(else_br),
                });
            }
            RowWork::BuildCoalesce => {
                let default_expr = out.pop().ok_or("row coalesce default missing")?;
                let opt_expr = out.pop().ok_or("row coalesce opt missing")?;
                out.push(RowExpr::Coalesce {
                    opt_expr: Box::new(opt_expr),
                    default_expr: Box::new(default_expr),
                });
            }
            RowWork::BuildCallPure { fn_name, argc } => {
                let start = out.len() - argc;
                let lowered_args: Vec<RowExpr> = out.drain(start..).collect();
                out.push(RowExpr::CallPure {
                    fn_name: fn_name.clone(),
                    args: lowered_args,
                });
            }
        }
    }
    out.pop()
        .ok_or_else(|| "empty row expression output".to_string())
}

fn lower_literal(l: &Literal) -> Literal {
    match l {
        Literal::NoneLit(t) => Literal::NoneLit(lower_ty(t)),
        other => other.clone(),
    }
}

fn has_hoisted_row_outer_vars(ctx: &LowerCtx) -> bool {
    !ctx.hoisted_row_models.is_empty() || !ctx.hoisted_row_stat_tests.is_empty()
}

fn plan_cols_for_hoist(
    ctx: &LowerCtx,
    env: &[(Ident, LTy)],
    pc: &TagSet,
    in_spec: bool,
    plan: &Plan,
) -> Vec<ColSpec> {
    if !has_hoisted_row_outer_vars(ctx) {
        return Vec::new();
    }
    match check_plan(&ctx.prog_shell, env, pc, in_spec, plan) {
        Ok(PlanTy::Table(tt)) => tt.cols,
        _ => Vec::new(),
    }
}

fn has_summary_derive(items: &[ExecDeriveItem]) -> bool {
    items
        .iter()
        .any(|it| matches!(it, ExecDeriveItem::SummaryCol { .. }))
}

fn lower_summary_derives(
    ctx: &LowerCtx,
    env: &[(Ident, LTy)],
    init_cols: &[ColSpec],
    items: &[ExecDeriveItem],
) -> Result<Vec<(Ident, RowExpr, AggKind)>, String> {
    let track_cols = has_hoisted_row_outer_vars(ctx);
    let mut step_cols = if track_cols {
        init_cols.to_vec()
    } else {
        Vec::new()
    };
    let mut out = Vec::with_capacity(items.len());
    for it in items {
        let (name, re, kind) = match it {
            ExecDeriveItem::SummaryCol {
                name,
                expr,
                agg_kind,
                ..
            } => (
                name.clone(),
                lower_row_expr(ctx, env, &step_cols, expr)?,
                *agg_kind,
            ),
            ExecDeriveItem::ColExpr { name, expr, spec } => (
                name.clone(),
                lower_row_expr(ctx, env, &step_cols, expr)?,
                spec.agg_kind,
            ),
            ExecDeriveItem::BucketCol { .. } | ExecDeriveItem::CoarsenCol { .. } => {
                return Err("unexpected bucket/coarsen item inside SummaryPost".to_string());
            }
        };
        if track_cols
            && let Ok((s_ty, r_tags)) = check_row_expr(&ctx.prog_shell, env, &step_cols, &re)
        {
            let new_col = ColSpec {
                name: name.clone(),
                ty: s_ty,
                tags: r_tags,
                bucketed: false,
                agg_kind: kind,
            };
            if let Some(existing) = step_cols.iter_mut().find(|c| c.name == name) {
                *existing = new_col;
            } else {
                step_cols.push(new_col);
            }
        }
        out.push((name, re, kind));
    }
    Ok(out)
}

pub(crate) fn cross_join_plan(left: ExecPlan, right: ExecPlan, key: Ident) -> ExecPlan {
    let add_key = |input| ExecPlan::Derive {
        input: Box::new(input),
        items: vec![ExecDeriveItem::ColExpr {
            name: key.clone(),
            expr: Box::new(ExecRowExpr::Lit(Literal::int(0i64))),
            spec: ColSpec {
                name: key.clone(),
                ty: ScalarTy::Int,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
        }],
    };
    ExecPlan::Drop {
        input: Box::new(ExecPlan::Join {
            kind: JoinKind::InnerMany,
            left: Box::new(add_key(left)),
            right: Box::new(add_key(right)),
            on: JoinOn::SameKeys(vec![key.clone()]),
            suffixes: None,
        }),
        cols: vec![key],
    }
}

pub(crate) fn align_named_union(
    mut plan: ExecPlan,
    source: &TableTy,
    columns: &[ColSpec],
) -> ExecPlan {
    let items: Vec<_> = columns
        .iter()
        .filter_map(|col| {
            let ScalarTy::Option(inner) = &col.ty else {
                return None;
            };
            let (expr, tags) = match source.find_col(&col.name) {
                Some(existing) if existing.ty == col.ty => return None,
                Some(existing) => (
                    ExecRowExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::SomeVal(inner.to_ty())),
                        args: vec![ExecRowExpr::Col(col.name.clone())],
                    },
                    existing.tags.clone(),
                ),
                None => (
                    ExecRowExpr::Lit(Literal::NoneLit(inner.to_ty())),
                    TagSet::empty(),
                ),
            };
            Some(ExecDeriveItem::ColExpr {
                name: col.name.clone(),
                expr: Box::new(expr),
                spec: ColSpec {
                    name: col.name.clone(),
                    ty: col.ty.clone(),
                    tags,
                    bucketed: false,
                    agg_kind: AggKind::Raw,
                },
            })
        })
        .collect();
    if !items.is_empty() {
        plan = ExecPlan::Derive {
            input: Box::new(plan),
            items,
        };
    }
    ExecPlan::Select {
        input: Box::new(plan),
        cols: columns.iter().map(|column| column.name.clone()).collect(),
    }
}

pub(crate) fn full_join_plan(
    left: &str,
    right: &str,
    left_type: &TableTy,
    right_type: &TableTy,
    joined_cols: &[ColSpec],
    on: JoinOn,
    suffixes: Suffixes,
) -> (ExecPlan, Vec<ColSpec>) {
    let source = |name: &str| {
        Box::new(ExecPlan::SourceExpr(Box::new(ExecExpr::Var(
            name.to_owned(),
        ))))
    };
    let left_join = ExecPlan::Join {
        kind: JoinKind::LeftMany,
        left: source(left),
        right: source(right),
        on: on.clone(),
        suffixes,
    };
    let shared: &[Ident] = match &on {
        JoinOn::SameKeys(keys) => keys,
        JoinOn::Pairs(_) => &[],
    };
    let mut right_type = right_type.clone();
    let mut renames = Vec::new();
    for (original, joined) in right_type
        .cols
        .iter_mut()
        .filter(|col| !shared.contains(&col.name))
        .zip(joined_cols.iter().skip(left_type.cols.len()))
    {
        if original.name != joined.name {
            renames.push((original.name.clone(), joined.name.clone()));
            original.name.clone_from(&joined.name);
        }
    }
    let reversed = match on {
        JoinOn::SameKeys(keys) => JoinOn::SameKeys(keys),
        JoinOn::Pairs(keys) => JoinOn::Pairs(keys.into_iter().map(|(l, r)| (r, l)).collect()),
    };
    let mut only_right = ExecPlan::Join {
        kind: JoinKind::Anti,
        left: source(right),
        right: source(left),
        on: reversed,
        suffixes: None,
    };
    if !renames.is_empty() {
        only_right = ExecPlan::Rename {
            input: Box::new(only_right),
            pairs: renames,
        };
    }
    let cols: Vec<_> = joined_cols
        .iter()
        .cloned()
        .map(|mut col| {
            col.ty = crate::core::check::ensure_option_scalar(&col.ty);
            col.bucketed = false;
            col
        })
        .collect();
    let left_type = TableTy {
        cols: joined_cols.to_vec(),
        ..TableTy::default()
    };
    let left = align_named_union(left_join, &left_type, &cols);
    let right = align_named_union(only_right, &right_type, &cols);
    (
        ExecPlan::Union {
            left: Box::new(left),
            right: Box::new(right),
        },
        cols,
    )
}

fn lower_plan(
    ctx: &mut LowerCtx,
    env: &[(Ident, LTy)],
    jenv: &HashMap<Ident, JoinTargetInfo>,
    pc: &TagSet,
    in_spec: bool,
    plan: &ExecPlan,
    loop_target: Option<&LoopTarget>,
) -> Result<Plan, String> {
    enum SpinePlan<'a> {
        Unary(&'a ExecPlan),
        SummaryPost {
            items: &'a [ExecDeriveItem],
            drops: &'a [Ident],
        },
    }
    let mut spine: Vec<SpinePlan<'_>> = Vec::new();
    let mut cur = plan;
    loop {
        match cur {
            ExecPlan::Drop { input, cols } => {
                if let ExecPlan::Derive {
                    input: inner,
                    items,
                } = input.as_ref()
                    && has_summary_derive(items)
                {
                    spine.push(SpinePlan::SummaryPost { items, drops: cols });
                    cur = inner;
                    continue;
                }
                spine.push(SpinePlan::Unary(cur));
                cur = input;
            }
            ExecPlan::Select { input, .. }
            | ExecPlan::Rename { input, .. }
            | ExecPlan::Derive { input, .. }
            | ExecPlan::Filter { input, .. }
            | ExecPlan::Distinct { input, .. }
            | ExecPlan::DedupeBy { input, .. }
            | ExecPlan::Sort { input, .. }
            | ExecPlan::Limit { input, .. }
            | ExecPlan::GroupBy { input, .. } => {
                spine.push(SpinePlan::Unary(cur));
                cur = input;
            }
            _ => break,
        }
    }
    let mut acc = lower_plan_node(ctx, env, jenv, pc, in_spec, cur, loop_target)?;
    for step in spine.into_iter().rev() {
        let cur_cols = plan_cols_for_hoist(ctx, env, pc, in_spec, &acc);
        acc = match step {
            SpinePlan::SummaryPost { items, drops } => Plan::SummaryPost {
                input: Box::new(acc),
                derives: lower_summary_derives(ctx, env, &cur_cols, items)?,
                drops: drops.to_vec(),
            },
            SpinePlan::Unary(ExecPlan::Select { cols, .. }) => Plan::Select {
                input: Box::new(acc),
                cols: cols.clone(),
            },
            SpinePlan::Unary(ExecPlan::Drop { cols, .. }) => Plan::Drop {
                input: Box::new(acc),
                cols: cols.clone(),
            },
            SpinePlan::Unary(ExecPlan::Rename { pairs, .. }) => Plan::Rename {
                input: Box::new(acc),
                pairs: pairs
                    .iter()
                    .map(|(old_n, new_n)| (new_n.clone(), old_n.clone()))
                    .collect(),
            },
            SpinePlan::Unary(ExecPlan::Derive { items, .. }) => {
                if has_summary_derive(items) {
                    Plan::SummaryPost {
                        input: Box::new(acc),
                        derives: lower_summary_derives(ctx, env, &cur_cols, items)?,
                        drops: Vec::new(),
                    }
                } else {
                    Plan::Derive {
                        input: Box::new(acc),
                        items: lower_derive_items(ctx, env, &cur_cols, items)?,
                    }
                }
            }
            SpinePlan::Unary(ExecPlan::Filter { pred, .. }) => Plan::Filter {
                input: Box::new(acc),
                pred: lower_row_expr(ctx, env, &cur_cols, pred)?,
            },
            SpinePlan::Unary(ExecPlan::Distinct { cols, .. }) => Plan::Distinct {
                input: Box::new(acc),
                cols: cols.clone(),
            },
            SpinePlan::Unary(ExecPlan::DedupeBy {
                keys,
                order_by,
                keep,
                ..
            }) => Plan::DedupeBy {
                input: Box::new(acc),
                keys: keys.clone(),
                order_by: order_by.clone(),
                keep: *keep,
            },
            SpinePlan::Unary(ExecPlan::Sort { keys, .. }) => Plan::Sort {
                input: Box::new(acc),
                keys: keys.clone(),
            },
            SpinePlan::Unary(ExecPlan::Limit { n, .. }) => Plan::Limit {
                input: Box::new(acc),
                n: n.clone(),
            },
            SpinePlan::Unary(ExecPlan::GroupBy { keys, .. }) => Plan::GroupBy {
                input: Box::new(acc),
                keys: keys.clone(),
            },
            _ => unreachable!("unary plan spine only holds enumerated variants"),
        };
    }
    Ok(acc)
}

fn lower_derive_items(
    ctx: &LowerCtx,
    env: &[(Ident, LTy)],
    init_cols: &[ColSpec],
    items: &[ExecDeriveItem],
) -> Result<Vec<DeriveItem>, String> {
    let track_cols = has_hoisted_row_outer_vars(ctx);
    let mut step_cols = if track_cols {
        init_cols.to_vec()
    } else {
        Vec::new()
    };
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let lowered = match item {
            ExecDeriveItem::ColExpr { name, expr, .. }
            | ExecDeriveItem::SummaryCol { name, expr, .. } => DeriveItem::ColExpr {
                name: name.clone(),
                expr: Box::new(lower_row_expr(ctx, env, &step_cols, expr)?),
            },
            ExecDeriveItem::BucketCol {
                name,
                source,
                cuts,
                labels,
            } => DeriveItem::BucketCol {
                name: name.clone(),
                source: source.clone(),
                cuts: cuts.iter().map(lower_literal).collect(),
                labels: labels.clone(),
            },
            ExecDeriveItem::CoarsenCol {
                name,
                source,
                allow,
                other,
            } => DeriveItem::CoarsenCol {
                name: name.clone(),
                source: source.clone(),
                allow: allow.clone(),
                other: other.clone(),
            },
        };
        if track_cols
            && let Ok(next) = apply_derive_item(&ctx.prog_shell, env, &step_cols, &lowered)
        {
            step_cols = next;
        }
        out.push(lowered);
    }
    Ok(out)
}

/// Align group-key column order to match `GroupBy` key order before `Summarize`,
/// since Core `Summarize` emits group keys in input-schema column order.
fn ensure_group_keys_leading_order(
    prog: &Program,
    env: &[(Ident, LTy)],
    pc: &TagSet,
    in_spec: bool,
    mut cin: Plan,
) -> Plan {
    let sel_cols = {
        let Plan::GroupBy { input: gb_in, keys } = &cin else {
            return cin;
        };
        if keys.len() <= 1 {
            return cin;
        }
        let Ok(PlanTy::Table(in_tt)) = check_plan(prog, env, pc, in_spec, gb_in) else {
            return cin;
        };
        let cur_order: Vec<&str> = in_tt
            .cols
            .iter()
            .filter(|c| keys.contains(&c.name))
            .map(|c| c.name.as_str())
            .collect();
        if cur_order.len() == keys.len()
            && cur_order
                .iter()
                .zip(keys.iter())
                .all(|(cur, want)| *cur == want.as_str())
        {
            return cin;
        }
        let mut cols: Vec<Ident> = keys
            .iter()
            .filter(|k| in_tt.find_col(k).is_some())
            .cloned()
            .collect();
        for c in &in_tt.cols {
            if !cols.contains(&c.name) {
                cols.push(c.name.clone());
            }
        }
        cols
    };
    if let Plan::GroupBy { input: gb_in, .. } = &mut cin {
        let placeholder = Plan::SourceExpr(Box::new(Expr::Lit(Literal::Unit)));
        let inner = std::mem::replace(gb_in.as_mut(), placeholder);
        **gb_in = Plan::Select {
            input: Box::new(inner),
            cols: sel_cols,
        };
    }
    cin
}

fn lower_asof_join(
    ctx: &mut LowerCtx,
    env: &[(Ident, LTy)],
    pc: &TagSet,
    in_spec: bool,
    left: Plan,
    right: Plan,
    spec: &AsofJoin,
) -> Result<Plan, String> {
    let plan_type =
        |plan| check_plan(&ctx.prog_shell, env, pc, in_spec, plan).map_err(|e| e.to_string());
    let (PlanTy::Table(left_tt), PlanTy::Table(right_tt)) = (plan_type(&left)?, plan_type(&right)?)
    else {
        return Err("asof_join requires checked table inputs".into());
    };
    let left_time = left_tt
        .find_col(&spec.time)
        .ok_or("missing left asof_join time")?
        .ty
        .clone();
    let right_time = right_tt
        .find_col(&spec.time)
        .ok_or("missing right asof_join time")?
        .ty
        .clone();
    let default = match crate::core::check::base_of_scalar(&left_time) {
        ScalarTy::Int => Literal::int(0),
        ScalarTy::Date => Literal::date(0),
        ScalarTy::Timestamp => Literal::timestamp(0),
        _ => return Err("asof_join requires Int, Date, or Timestamp".into()),
    };
    let mut fresh_col = |kind| loop {
        let name = ctx.fresh(kind);
        if left_tt.find_col(&name).is_none() && right_tt.find_col(&name).is_none() {
            break name;
        }
    };
    let other_time = fresh_col("asof_time");
    let constant = fresh_col("asof_partition");
    let lty = PlanTy::Table(left_tt).to_lty(pc);
    let name = ctx.fresh("asof_left");
    let left_ref = || Plan::SourceExpr(Box::new(Expr::Var(name.clone())));
    let mut keys = spec.by.clone();
    keys.push(spec.time.clone());
    let lookup = Plan::Distinct {
        input: Box::new(Plan::Select {
            input: Box::new(left_ref()),
            cols: keys.clone(),
        }),
        cols: keys.clone(),
    };
    let right = Plan::Rename {
        input: Box::new(right),
        pairs: vec![(other_time.clone(), spec.time.clone())],
    };
    let (lookup, right, by) = if spec.by.is_empty() {
        let partition = |input| Plan::Derive {
            input: Box::new(input),
            items: vec![DeriveItem::ColExpr {
                name: constant.clone(),
                expr: Box::new(RowExpr::Lit(Literal::int(0))),
            }],
        };
        (partition(lookup), partition(right), vec![constant.clone()])
    } else {
        (lookup, right, spec.by.clone())
    };
    let candidates = Plan::Join {
        kind: JoinKind::InnerMany,
        left: Box::new(lookup),
        right: Box::new(right),
        on: JoinOn::SameKeys(by),
        suffixes: None,
    };
    let left_col = RowExpr::Col(spec.time.clone());
    let right_col = RowExpr::Col(other_time.clone());
    let time_value = |col: &RowExpr, ty: &ScalarTy| {
        if matches!(ty, ScalarTy::Option(_)) {
            RowExpr::Coalesce {
                opt_expr: Box::new(col.clone()),
                default_expr: Box::new(RowExpr::Lit(default.clone())),
            }
        } else {
            col.clone()
        }
    };
    let (op, order) = match spec.direction {
        AsofDirection::Backward => (PrimOp::Le, SortDir::Desc),
        AsofDirection::Forward => (PrimOp::Ge, SortDir::Asc),
    };
    let mut pred = RowExpr::Prim {
        op,
        args: vec![
            time_value(&right_col, &right_time),
            time_value(&left_col, &left_time),
        ],
    };
    for (col, ty) in [(left_col, &left_time), (right_col, &right_time)] {
        if matches!(ty, ScalarTy::Option(_)) {
            pred = RowExpr::IfE {
                cond: Box::new(RowExpr::Prim {
                    op: PrimOp::IsNone,
                    args: vec![col],
                }),
                then_br: Box::new(RowExpr::Lit(Literal::Bool(false))),
                else_br: Box::new(pred),
            };
        }
    }
    let mut drops = vec![other_time.clone()];
    if spec.by.is_empty() {
        drops.push(constant);
    }
    let best = Plan::Drop {
        input: Box::new(Plan::DedupeBy {
            input: Box::new(Plan::Filter {
                input: Box::new(candidates),
                pred,
            }),
            keys: keys.clone(),
            order_by: vec![(other_time, order)],
            keep: DedupeKeep::First,
        }),
        cols: drops,
    };
    let joined = Plan::Join {
        kind: JoinKind::LeftManyToOne,
        left: Box::new(left_ref()),
        right: Box::new(best),
        on: JoinOn::SameKeys(keys),
        suffixes: None,
    };
    Ok(Plan::SourceExpr(Box::new(Expr::LetE {
        name,
        lty,
        bound: Box::new(Expr::Rel(Box::new(left))),
        body: Box::new(Expr::Rel(Box::new(joined))),
    })))
}

fn lower_plan_node(
    ctx: &mut LowerCtx,
    env: &[(Ident, LTy)],
    jenv: &HashMap<Ident, JoinTargetInfo>,
    pc: &TagSet,
    in_spec: bool,
    plan: &ExecPlan,
    loop_target: Option<&LoopTarget>,
) -> Result<Plan, String> {
    match plan {
        ExecPlan::SourceExpr(e) => {
            let (ce, _) = lower_expr(ctx, env, jenv, pc, in_spec, e, loop_target)?;
            Ok(Plan::SourceExpr(Box::new(ce)))
        }
        ExecPlan::SourceDB {
            cap,
            table_name,
            schema,
        } => {
            let (ce, cap_lty) = lower_expr(ctx, env, jenv, pc, in_spec, cap, loop_target)?;
            let schema = lower_table_ty(schema);
            let scan = Plan::SourceDB {
                cap: Box::new(ce),
                table_name: table_name.clone(),
                schema: schema.clone(),
            };
            let key = match &cap_lty.ty {
                Ty::ReadDB(db) => ctx.db_primary_keys.get(&(db.clone(), table_name.clone())),
                _ => None,
            };
            let Some(key) = key
                .filter(|key| {
                    key.iter().all(|col| {
                        schema
                            .find_col(col)
                            .is_some_and(|col| is_equatable_ty(&col.ty.to_ty()))
                    })
                })
                .cloned()
            else {
                return Ok(scan);
            };
            let name = ctx.fresh("locked_table");
            let proof = ctx.fresh("locked_key");
            let tags = cap_lty.tags.union(pc);
            let schema = TableTy {
                row_tags: schema.row_tags.union(&tags),
                order_tags: schema.order_tags.union(&tags),
                ..schema
            };
            Ok(Plan::SourceExpr(Box::new(Expr::LetE {
                name: name.clone(),
                lty: LTy::new(Ty::Table(schema), pc.clone()),
                bound: Box::new(Expr::Rel(Box::new(scan))),
                body: Box::new(Expr::LetE {
                    name: proof,
                    lty: LTy::new(Ty::Unit, pc.clone()),
                    bound: Box::new(Expr::Prim {
                        op: PrimOp::PromiseUnique(key),
                        args: vec![Expr::Var(name.clone())],
                    }),
                    body: Box::new(Expr::Var(name)),
                }),
            })))
        }
        ExecPlan::Select { input, cols } => Ok(Plan::Select {
            input: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?),
            cols: cols.clone(),
        }),
        ExecPlan::Drop { input, cols } => {
            if let ExecPlan::Derive {
                input: inner,
                items,
            } = input.as_ref()
                && has_summary_derive(items)
            {
                let c_inner = lower_plan(ctx, env, jenv, pc, in_spec, inner, loop_target)?;
                let in_cols = plan_cols_for_hoist(ctx, env, pc, in_spec, &c_inner);
                return Ok(Plan::SummaryPost {
                    input: Box::new(c_inner),
                    derives: lower_summary_derives(ctx, env, &in_cols, items)?,
                    drops: cols.clone(),
                });
            }
            Ok(Plan::Drop {
                input: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?),
                cols: cols.clone(),
            })
        }
        ExecPlan::Rename { input, pairs } => Ok(Plan::Rename {
            input: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?),
            pairs: pairs
                .iter()
                .map(|(old_n, new_n)| (new_n.clone(), old_n.clone()))
                .collect(),
        }),
        ExecPlan::Derive { input, items } => {
            let c_input = lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?;
            let in_cols = plan_cols_for_hoist(ctx, env, pc, in_spec, &c_input);
            if has_summary_derive(items) {
                return Ok(Plan::SummaryPost {
                    input: Box::new(c_input),
                    derives: lower_summary_derives(ctx, env, &in_cols, items)?,
                    drops: Vec::new(),
                });
            }
            let citems = lower_derive_items(ctx, env, &in_cols, items)?;
            Ok(Plan::Derive {
                input: Box::new(c_input),
                items: citems,
            })
        }
        ExecPlan::Filter { input, pred } => {
            let c_input = lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?;
            let in_cols = plan_cols_for_hoist(ctx, env, pc, in_spec, &c_input);
            Ok(Plan::Filter {
                input: Box::new(c_input),
                pred: lower_row_expr(ctx, env, &in_cols, pred)?,
            })
        }
        ExecPlan::Distinct { input, cols } => Ok(Plan::Distinct {
            input: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?),
            cols: cols.clone(),
        }),
        ExecPlan::DedupeBy {
            input,
            keys,
            order_by,
            keep,
        } => Ok(Plan::DedupeBy {
            input: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?),
            keys: keys.clone(),
            order_by: order_by.clone(),
            keep: *keep,
        }),
        ExecPlan::Sort { input, keys } => Ok(Plan::Sort {
            input: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?),
            keys: keys.clone(),
        }),
        ExecPlan::Limit { input, n } => Ok(Plan::Limit {
            input: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?),
            n: n.clone(),
        }),
        ExecPlan::Join {
            kind,
            left,
            right,
            on,
            suffixes,
        } => Ok(Plan::Join {
            kind: *kind,
            left: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, left, loop_target)?),
            right: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, right, loop_target)?),
            on: on.clone(),
            suffixes: suffixes.clone(),
        }),
        ExecPlan::AsofJoin { left, right, spec } => {
            let left = lower_plan(ctx, env, jenv, pc, in_spec, left, loop_target)?;
            let right = lower_plan(ctx, env, jenv, pc, in_spec, right, loop_target)?;
            lower_asof_join(ctx, env, pc, in_spec, left, right, spec)
        }
        ExecPlan::Union { left, right } => Ok(Plan::Union {
            left: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, left, loop_target)?),
            right: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, right, loop_target)?),
        }),
        ExecPlan::GroupBy { input, keys } => Ok(Plan::GroupBy {
            input: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?),
            keys: keys.clone(),
        }),
        ExecPlan::Summarize {
            input,
            aggs,
            distinct_key,
        } => {
            let cin = lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?;
            let cin = ensure_group_keys_leading_order(&ctx.prog_view(), env, pc, in_spec, cin);
            let in_cols = plan_cols_for_hoist(ctx, env, pc, in_spec, &cin);
            let caggs = aggs
                .iter()
                .map(|a| {
                    let cop = match &a.op {
                        ExecAggOp::Core(c) => c.clone(),
                        ExecAggOp::CountIf => AggOp::CountIf,
                    };
                    let arg = a
                        .arg
                        .as_ref()
                        .map(|re| lower_row_expr(ctx, env, &in_cols, re))
                        .transpose()?;
                    Ok(AggItem {
                        name: a.name.clone(),
                        op: cop,
                        arg,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            Ok(Plan::Summarize {
                input: Box::new(cin),
                aggs: caggs,
                distinct_key: distinct_key.clone(),
            })
        }
        ExecPlan::SuppressSmallGroups {
            input,
            min_k,
            distinct_by,
            mode,
        } => Ok(Plan::SuppressSmallGroups {
            input: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?),
            min_k: min_k.clone(),
            distinct_by: distinct_by.clone(),
            mode: *mode,
        }),
        ExecPlan::Shuffle { input, seed } => {
            let (cseed, _) = lower_expr(ctx, env, jenv, pc, in_spec, seed, loop_target)?;
            Ok(Plan::Shuffle {
                input: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?),
                seed: Box::new(cseed),
            })
        }
        ExecPlan::SuppressSmallCells {
            input,
            by_cols,
            min_k,
            distinct_by,
        } => Ok(Plan::SuppressSmallCells {
            input: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?),
            by_cols: by_cols.clone(),
            min_k: min_k.clone(),
            distinct_by: distinct_by.clone(),
        }),
        ExecPlan::Window { input, items } => Ok(Plan::Window {
            input: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?),
            items: items.clone(),
        }),
        ExecPlan::FillGaps {
            input,
            col,
            step_micros,
            over,
            fill,
        } => {
            let lowered_input = lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?;
            let is_date = matches!(
                check_plan(&ctx.prog_shell, env, pc, in_spec, &lowered_input),
                Ok(PlanTy::Table(tt)) if tt.find_col(col).is_some_and(|c| c.ty == ScalarTy::Date)
            );
            let core_step = if is_date {
                step_micros
                    .div_euclid(&BigInt::from(crate::formats::time::MICROS_PER_DAY))
                    .unwrap_or_else(|| step_micros.clone())
            } else {
                step_micros.clone()
            };
            Ok(Plan::FillGaps {
                input: Box::new(lowered_input),
                col: col.clone(),
                step_micros: core_step,
                over: over.clone(),
                fill: fill
                    .iter()
                    .map(|(k, l)| (k.clone(), lower_literal(l)))
                    .collect(),
            })
        }
        ExecPlan::PivotWider {
            input,
            names_from,
            values_from,
            static_cols,
            fill,
        } => Ok(Plan::PivotWider {
            input: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?),
            names_from: names_from.clone(),
            values_from: values_from.clone(),
            static_cols: static_cols.clone(),
            fill: lower_literal(fill),
        }),
        ExecPlan::Unnest {
            input,
            col,
            separator,
        } => Ok(Plan::Unnest {
            input: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?),
            col: col.clone(),
            separator: separator.clone(),
        }),
        ExecPlan::PivotLonger {
            input,
            cols,
            names_to,
            values_to,
            value_ty,
            value_tags,
        } => Ok(Plan::PivotLonger {
            input: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?),
            cols: cols.clone(),
            names_to: names_to.clone(),
            values_to: values_to.clone(),
            value_ty: lower_scalar_ty(value_ty),
            value_tags: value_tags.clone(),
        }),
        ExecPlan::Crosstab {
            input,
            rows_col,
            cols_col,
            values_col,
            fill,
        } => Ok(Plan::Crosstab {
            input: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?),
            rows_col: rows_col.clone(),
            cols_col: cols_col.clone(),
            values_col: values_col.clone(),
            fill: lower_literal(fill),
        }),
        ExecPlan::Redact {
            input,
            col,
            replacement,
        } => Ok(Plan::Redact {
            input: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?),
            col: col.clone(),
            replacement: replacement.clone(),
        }),
        ExecPlan::Pseudonymize {
            input,
            col,
            secret,
            version,
            clears,
        } => {
            let (csec, _) = lower_expr(ctx, env, jenv, pc, in_spec, secret, loop_target)?;
            Ok(Plan::Pseudonymize {
                input: Box::new(lower_plan(ctx, env, jenv, pc, in_spec, input, loop_target)?),
                col: col.clone(),
                secret: Box::new(csec),
                version: version.clone(),
                clears: clears.clone(),
            })
        }
    }
}

fn unify_table_ty(a: &TableTy, b: &TableTy) -> Option<TableTy> {
    if a == b {
        return Some(a.clone());
    }
    if a.cols.len() != b.cols.len()
        || a.grouped_by != b.grouped_by
        || a.summarized != b.summarized
        || a.distinct_by != b.distinct_by
    {
        return None;
    }
    let mut cols = Vec::with_capacity(a.cols.len());
    for (ca, cb) in a.cols.iter().zip(&b.cols) {
        if ca.name != cb.name
            || ca.ty != cb.ty
            || ca.bucketed != cb.bucketed
            || ca.agg_kind != cb.agg_kind
        {
            return None;
        }
        cols.push(ColSpec {
            tags: ca.tags.union(&cb.tags),
            ..ca.clone()
        });
    }
    Some(TableTy {
        cols,
        row_tags: a.row_tags.union(&b.row_tags),
        order_tags: a.order_tags.union(&b.order_tags),
        grouped_by: a.grouped_by.clone(),
        summarized: a.summarized,
        distinct_by: a.distinct_by.clone(),
    })
}

fn unify_core_ty(a: &Ty, b: &Ty) -> Option<Ty> {
    if a == b {
        return Some(a.clone());
    }
    match (a, b) {
        (Ty::Option(sa), Ty::Option(sb)) => Some(Ty::Option(Box::new(unify_core_ty(sa, sb)?))),
        (
            Ty::Result {
                ok_ty: ao,
                err_ty: ae,
            },
            Ty::Result {
                ok_ty: bo,
                err_ty: be,
            },
        ) => Some(Ty::Result {
            ok_ty: Box::new(unify_core_ty(ao, bo)?),
            err_ty: Box::new(unify_core_ty(ae, be)?),
        }),
        (Ty::Tuple(sa), Ty::Tuple(sb)) if sa.len() == sb.len() => {
            let elems = sa
                .iter()
                .zip(sb)
                .map(|(x, y)| unify_core_lty(x, y))
                .collect::<Option<Vec<_>>>()?;
            Some(Ty::Tuple(elems))
        }
        (Ty::List(ea), Ty::List(eb)) => Some(Ty::List(Box::new(unify_core_lty(ea, eb)?))),
        (Ty::Map { key: ka, val: va }, Ty::Map { key: kb, val: vb }) => Some(Ty::Map {
            key: Box::new(unify_core_lty(ka, kb)?),
            val: Box::new(unify_core_lty(va, vb)?),
        }),
        (Ty::Table(ta), Ty::Table(tb)) => Some(Ty::Table(unify_table_ty(ta, tb)?)),
        (Ty::DynamicTable(ta), Ty::DynamicTable(tb)) => Some(Ty::DynamicTable(ta.union(tb))),
        (Ty::Chart(ta), Ty::Chart(tb)) => Some(Ty::Chart(ta.union(tb))),
        (Ty::Report(ta), Ty::Report(tb)) => Some(Ty::Report(ta.union(tb))),
        (Ty::Profile(ta), Ty::Profile(tb)) => Some(Ty::Profile(ta.union(tb))),
        _ => None,
    }
}

fn unify_core_lty(a: &LTy, b: &LTy) -> Option<LTy> {
    if a == b {
        return Some(a.clone());
    }
    Some(LTy::new(
        unify_core_ty(&a.ty, &b.ty)?,
        a.tags.union(&b.tags),
    ))
}

fn can_raw_table_coerce(src_tt: &TableTy, dst_tt: &TableTy) -> bool {
    !dst_tt.summarized
        && dst_tt.grouped_by.is_none()
        && dst_tt.distinct_by.is_none()
        && dst_tt
            .cols
            .iter()
            .all(|c| !c.bucketed && c.agg_kind == AggKind::Raw)
        && src_tt.row_tags.is_subset(&dst_tt.row_tags)
        && src_tt.order_tags.is_subset(&dst_tt.order_tags)
        && dst_tt.cols.iter().all(|dc| {
            src_tt.find_col(&dc.name).is_some_and(|sc| {
                crate::core::check::can_coerce_scalar_ty(&sc.ty, &dc.ty)
                    && sc.tags.is_subset(&dc.tags)
            })
        })
}

fn coerce_core_expr(prog: &Program, expr: Expr, actual: &LTy, expected: &LTy, pc: &TagSet) -> Expr {
    if lty_subtype(actual, expected) {
        return expr;
    }
    if !has_cap_or_fn_ty(&actual.ty)
        && valid_lty(prog, expected)
        && ty_tag_subtype(&actual.ty, &expected.ty)
    {
        let mut target = expected.clone();
        target.tags = target.tags.union(&actual.tags).union(pc);
        if target.tags.is_subset(&expected.tags) {
            return Expr::Prim {
                op: PrimOp::UpcastLTy(target),
                args: vec![expr],
            };
        }
    }
    if let (Ty::Table(src_tt), Ty::Table(dst_tt)) = (&actual.ty, &expected.ty)
        && valid_lty(prog, expected)
        && can_raw_table_coerce(src_tt, dst_tt)
        && actual.tags.union(pc).is_subset(&expected.tags)
    {
        let coerced = Expr::Prim {
            op: PrimOp::Ext(Box::new(ExtPrimOp::TableCoerce(dst_tt.clone()))),
            args: vec![expr],
        };
        let post_tags = actual.tags.union(pc);
        if post_tags == expected.tags {
            return coerced;
        }
        return Expr::Prim {
            op: PrimOp::UpcastLTy(expected.clone()),
            args: vec![coerced],
        };
    }
    expr
}

fn coerce_to_ty(
    prog: &Program,
    expr: Expr,
    actual: &LTy,
    target_ty: &Ty,
    pc: &TagSet,
) -> (Expr, LTy) {
    if &actual.ty == target_ty {
        return (expr, actual.clone());
    }
    let target = LTy::new(target_ty.clone(), actual.tags.union(pc));
    if !has_cap_or_fn_ty(&actual.ty)
        && valid_lty(prog, &target)
        && ty_tag_subtype(&actual.ty, &target.ty)
    {
        return (
            Expr::Prim {
                op: PrimOp::UpcastLTy(target.clone()),
                args: vec![expr],
            },
            target,
        );
    }
    if let (Ty::Table(src_tt), Ty::Table(dst_tt)) = (&actual.ty, target_ty)
        && valid_lty(prog, &target)
        && can_raw_table_coerce(src_tt, dst_tt)
    {
        return (
            Expr::Prim {
                op: PrimOp::Ext(Box::new(ExtPrimOp::TableCoerce(dst_tt.clone()))),
                args: vec![expr],
            },
            target,
        );
    }
    (expr, actual.clone())
}

fn dummy_expr_for_ty(prog: &Program, ty: &Ty, seen: &mut HashSet<Ident>) -> Option<Expr> {
    match ty {
        Ty::Unit => Some(Expr::Lit(Literal::Unit)),
        Ty::Bool => Some(Expr::Lit(Literal::Bool(false))),
        Ty::Int => Some(Expr::Lit(Literal::int(0i64))),
        Ty::Decimal => Some(Expr::Lit(Literal::decimal(0i128))),
        Ty::Float => Some(Expr::Lit(Literal::Float(Float64::ZERO))),
        Ty::Text => Some(Expr::Lit(Literal::Text(String::new()))),
        Ty::Bytes => Some(Expr::Lit(Literal::Bytes(Vec::new()))),
        Ty::Date => Some(Expr::Lit(Literal::date(0i64))),
        Ty::Timestamp => Some(Expr::Lit(Literal::timestamp(0i64))),
        Ty::Duration => Some(Expr::Lit(Literal::duration(0i64))),
        Ty::Option(inner) => Some(Expr::Lit(Literal::NoneLit(inner.as_ref().clone()))),
        Ty::List(elem) => Some(Expr::Prim {
            op: PrimOp::ListLit(elem.as_ref().clone()),
            args: Vec::new(),
        }),
        Ty::Map { key, val } => is_equatable_ty(&key.ty).then(|| Expr::Prim {
            op: PrimOp::MapLit {
                key_lty: key.as_ref().clone(),
                val_lty: val.as_ref().clone(),
            },
            args: Vec::new(),
        }),
        Ty::Tuple(elems) => {
            let exprs = elems
                .iter()
                .map(|e| dummy_expr_for_ty(prog, &e.ty, seen))
                .collect::<Option<Vec<_>>>()?;
            Some(Expr::Tuple(exprs))
        }
        Ty::Result { ok_ty, err_ty } => dummy_expr_for_ty(prog, ok_ty, seen)
            .map(|ok_ex| Expr::Prim {
                op: PrimOp::OkVal(err_ty.as_ref().clone()),
                args: vec![ok_ex],
            })
            .or_else(|| {
                dummy_expr_for_ty(prog, err_ty, seen).map(|err_ex| Expr::Prim {
                    op: PrimOp::ErrVal(ok_ty.as_ref().clone()),
                    args: vec![err_ex],
                })
            }),
        Ty::Table(tt) => {
            if !tt.summarized
                && tt.grouped_by.is_none()
                && tt.distinct_by.is_none()
                && tt
                    .cols
                    .iter()
                    .all(|c| !c.bucketed && c.agg_kind == AggKind::Raw)
            {
                Some(Expr::TableLit {
                    schema: tt.clone(),
                    rows: Vec::new(),
                })
            } else {
                None
            }
        }
        Ty::Data(name) if seen.insert(name.clone()) => {
            let decl = prog.find_data(name)?;
            let ctor = decl.ctors.first()?;
            let args = ctor
                .fields
                .iter()
                .map(|f| dummy_expr_for_ty(prog, &f.ty, seen))
                .collect::<Option<Vec<_>>>()?;
            seen.remove(name);
            Some(Expr::Ctor {
                type_name: name.clone(),
                ctor_name: ctor.name.clone(),
                args,
            })
        }
        _ => None,
    }
}

fn expr_ends_diverging(expr: &Expr) -> bool {
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            Expr::Fail(_) | Expr::Stop { .. } | Expr::Jump { .. } => {}
            Expr::LetE { body, .. } => stack.push(body),
            Expr::IfE {
                then_br, else_br, ..
            } => {
                stack.push(then_br);
                stack.push(else_br);
            }
            Expr::CaseE { arms, .. } if !arms.is_empty() => {
                for a in arms {
                    stack.push(&a.body);
                }
            }
            _ => return false,
        }
    }
    true
}

fn expr_ends_in_stop_or_fail(expr: &Expr) -> bool {
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            Expr::Fail(_) | Expr::Stop { .. } => {}
            Expr::LetE { body, .. } => stack.push(body),
            Expr::IfE {
                then_br, else_br, ..
            } => {
                stack.push(then_br);
                stack.push(else_br);
            }
            Expr::CaseE { arms, .. } if !arms.is_empty() => {
                for a in arms {
                    stack.push(&a.body);
                }
            }
            _ => return false,
        }
    }
    true
}

fn exec_ends_diverging(expr: &ExecExpr) -> bool {
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            ExecExpr::Fail(_) | ExecExpr::Stop { .. } | ExecExpr::Jump { .. } => {}
            ExecExpr::LetE { body, .. } => stack.push(body),
            ExecExpr::IfE {
                then_br, else_br, ..
            } => {
                stack.push(then_br);
                stack.push(else_br);
            }
            ExecExpr::CaseE { arms, .. } if !arms.is_empty() => {
                for a in arms {
                    stack.push(&a.body);
                }
            }
            _ => return false,
        }
    }
    true
}

fn exec_ends_in_jump(expr: &ExecExpr) -> bool {
    let mut stack = vec![expr];
    let mut saw_jump = false;
    while let Some(cur) = stack.pop() {
        match cur {
            ExecExpr::Jump { .. } => saw_jump = true,
            ExecExpr::Fail(_) | ExecExpr::Stop { .. } => {}
            ExecExpr::LetE { body, .. } => stack.push(body),
            ExecExpr::IfE {
                then_br, else_br, ..
            } => {
                stack.push(then_br);
                stack.push(else_br);
            }
            ExecExpr::CaseE { arms, .. } if !arms.is_empty() => {
                for a in arms {
                    stack.push(&a.body);
                }
            }
            _ => return false,
        }
    }
    saw_jump
}

fn rewrite_dead_stop_tail(
    prog: &Program,
    expr: Expr,
    target_lty: &LTy,
    pc: &TagSet,
) -> Option<Expr> {
    if target_lty.ty == Ty::Unit {
        return Some(expr);
    }
    let dummy = dummy_expr_for_ty(prog, &target_lty.ty, &mut HashSet::new())?;
    Some(Expr::LetE {
        name: "__dead_stop".to_string(),
        lty: LTy::new(Ty::Unit, pc.clone()),
        bound: Box::new(expr),
        body: Box::new(dummy),
    })
}

/// Replace all non-diverging tail leaves of a lowered loop body with `Jump(loop_lbl, next_args)`.
fn rewrite_loop_leaf(
    ctx: &mut LowerCtx,
    mut expr: Expr,
    loop_lbl: &str,
    idx_var: Option<&str>,
    state_vars: &[(Ident, LTy)],
) -> Expr {
    if let Expr::Tuple(elems) = &mut expr
        && elems.len() == state_vars.len()
    {
        let owned_elems = std::mem::take(elems);
        let mut next_args = Vec::with_capacity(usize::from(idx_var.is_some()) + owned_elems.len());
        if let Some(iv) = idx_var {
            next_args.push(Expr::Prim {
                op: PrimOp::AddInt,
                args: vec![Expr::Var(iv.to_string()), Expr::Lit(Literal::int(1i64))],
            });
        }
        next_args.extend(owned_elems);
        return Expr::Jump {
            label: loop_lbl.to_string(),
            args: next_args,
        };
    }
    if state_vars.is_empty() {
        let mut next_args = Vec::new();
        if let Some(iv) = idx_var {
            next_args.push(Expr::Prim {
                op: PrimOp::AddInt,
                args: vec![Expr::Var(iv.to_string()), Expr::Lit(Literal::int(1i64))],
            });
        }
        let seq = ctx.fresh("loop_seq");
        Expr::LetE {
            name: seq,
            lty: LTy::public(Ty::Unit),
            bound: Box::new(expr),
            body: Box::new(Expr::Jump {
                label: loop_lbl.to_string(),
                args: next_args,
            }),
        }
    } else {
        let tup_tmp = ctx.fresh("loop_tup");
        let tup_lty = LTy::public(Ty::Tuple(
            state_vars.iter().map(|(_, l)| l.clone()).collect(),
        ));
        let mut next_args = Vec::with_capacity(usize::from(idx_var.is_some()) + state_vars.len());
        if let Some(iv) = idx_var {
            next_args.push(Expr::Prim {
                op: PrimOp::AddInt,
                args: vec![Expr::Var(iv.to_string()), Expr::Lit(Literal::int(1i64))],
            });
        }
        for i in 0..state_vars.len() {
            next_args.push(Expr::Proj {
                tup: Box::new(Expr::Var(tup_tmp.clone())),
                idx: BigInt::from(i as u64),
            });
        }
        Expr::LetE {
            name: tup_tmp,
            lty: tup_lty,
            bound: Box::new(expr),
            body: Box::new(Expr::Jump {
                label: loop_lbl.to_string(),
                args: next_args,
            }),
        }
    }
}

fn rewrite_loop_body_tail(
    ctx: &mut LowerCtx,
    expr: Expr,
    loop_lbl: &str,
    idx_var: Option<&str>,
    state_vars: &[(Ident, LTy)],
) -> Expr {
    enum Work {
        Visit(Expr),
        BuildLet {
            name: Ident,
            lty: LTy,
            bound: Box<Expr>,
        },
        BuildIf {
            cond: Box<Expr>,
        },
        BuildCase {
            scrut: Box<Expr>,
            meta: Vec<(Ident, Vec<Ident>)>,
        },
        BuildJoin {
            label: Ident,
            params: Vec<(Ident, LTy)>,
            body: Box<Expr>,
        },
    }
    let mut work = vec![Work::Visit(expr)];
    let mut out: Vec<Expr> = Vec::new();
    while let Some(task) = work.pop() {
        match task {
            Work::Visit(mut cur) => {
                if matches!(cur, Expr::Jump { .. } | Expr::Stop { .. } | Expr::Fail(_)) {
                    out.push(cur);
                    continue;
                }
                if !matches!(
                    cur,
                    Expr::LetE { .. } | Expr::IfE { .. } | Expr::CaseE { .. } | Expr::Join { .. }
                ) {
                    out.push(rewrite_loop_leaf(ctx, cur, loop_lbl, idx_var, state_vars));
                    continue;
                }
                match &mut cur {
                    Expr::LetE {
                        name,
                        lty,
                        bound,
                        body,
                    } => {
                        let owned_name = std::mem::take(name);
                        let owned_lty = std::mem::replace(lty, LTy::public(Ty::Unit));
                        let owned_bound =
                            Box::new(std::mem::replace(bound.as_mut(), Expr::Lit(Literal::Unit)));
                        let owned_body = std::mem::replace(body.as_mut(), Expr::Lit(Literal::Unit));
                        work.push(Work::BuildLet {
                            name: owned_name,
                            lty: owned_lty,
                            bound: owned_bound,
                        });
                        work.push(Work::Visit(owned_body));
                    }
                    Expr::IfE {
                        cond,
                        then_br,
                        else_br,
                    } => {
                        let owned_cond =
                            Box::new(std::mem::replace(cond.as_mut(), Expr::Lit(Literal::Unit)));
                        let owned_then =
                            std::mem::replace(then_br.as_mut(), Expr::Lit(Literal::Unit));
                        let owned_else =
                            std::mem::replace(else_br.as_mut(), Expr::Lit(Literal::Unit));
                        work.push(Work::BuildIf { cond: owned_cond });
                        work.push(Work::Visit(owned_else));
                        work.push(Work::Visit(owned_then));
                    }
                    Expr::CaseE { scrut, arms } => {
                        let owned_scrut =
                            Box::new(std::mem::replace(scrut.as_mut(), Expr::Lit(Literal::Unit)));
                        let owned_arms = std::mem::take(arms);
                        let mut meta = Vec::with_capacity(owned_arms.len());
                        let mut bodies = Vec::with_capacity(owned_arms.len());
                        for a in owned_arms {
                            meta.push((a.ctor, a.binders));
                            bodies.push(a.body);
                        }
                        work.push(Work::BuildCase {
                            scrut: owned_scrut,
                            meta,
                        });
                        for b in bodies.into_iter().rev() {
                            work.push(Work::Visit(b));
                        }
                    }
                    Expr::Join {
                        label,
                        params,
                        rhs,
                        body,
                    } => {
                        let owned_label = std::mem::take(label);
                        let owned_params = std::mem::take(params);
                        let owned_rhs = std::mem::replace(rhs.as_mut(), Expr::Lit(Literal::Unit));
                        let owned_body =
                            Box::new(std::mem::replace(body.as_mut(), Expr::Lit(Literal::Unit)));
                        work.push(Work::BuildJoin {
                            label: owned_label,
                            params: owned_params,
                            body: owned_body,
                        });
                        work.push(Work::Visit(owned_rhs));
                    }
                    _ => unreachable!("leaf cases handled prior to match"),
                }
            }
            Work::BuildLet { name, lty, bound } => {
                let Some(body) = out.pop() else {
                    continue;
                };
                out.push(Expr::LetE {
                    name,
                    lty,
                    bound,
                    body: Box::new(body),
                });
            }
            Work::BuildIf { cond } => {
                let (Some(else_br), Some(then_br)) = (out.pop(), out.pop()) else {
                    continue;
                };
                out.push(Expr::IfE {
                    cond,
                    then_br: Box::new(then_br),
                    else_br: Box::new(else_br),
                });
            }
            Work::BuildCase { scrut, meta } => {
                let start = out.len().saturating_sub(meta.len());
                let bodies: Vec<Expr> = out.drain(start..).collect();
                let arms = meta
                    .into_iter()
                    .zip(bodies)
                    .map(|((ctor, binders), body)| CaseArm {
                        ctor,
                        binders,
                        body,
                    })
                    .collect();
                out.push(Expr::CaseE { scrut, arms });
            }
            Work::BuildJoin {
                label,
                params,
                body,
            } => {
                let Some(rhs) = out.pop() else {
                    continue;
                };
                out.push(Expr::Join {
                    label,
                    params,
                    rhs: Box::new(rhs),
                    body,
                });
            }
        }
    }
    out.pop().unwrap_or_else(|| Expr::Lit(Literal::Unit))
}

#[expect(
    clippy::too_many_arguments,
    reason = "lowers a check/promise form with explicit type, join, label, and loop context"
)]
fn lower_promise(
    ctx: &mut LowerCtx,
    env: &[(Ident, LTy)],
    jenv: &HashMap<Ident, JoinTargetInfo>,
    pc: &TagSet,
    in_spec: bool,
    ret_var: &str,
    promise: &ExecPromise,
    loop_target: Option<&LoopTarget>,
) -> Result<(Expr, LTy), String> {
    match promise {
        ExecPromise::UniqueCols(cols) => {
            let arg_lty = lookup_ty_env(env, ret_var)
                .map(|l| l.add_tags(pc))
                .ok_or_else(|| format!("unbound promise result variable `{ret_var}`"))?;
            Ok((
                Expr::Prim {
                    op: PrimOp::PromiseUnique(cols.clone()),
                    args: vec![Expr::Var(ret_var.to_string())],
                },
                LTy::new(Ty::Unit, arg_lty.tags.union(pc)),
            ))
        }
        ExecPromise::BoolExpr(bexpr) => {
            let (cex, clty) = lower_expr(ctx, env, jenv, pc, in_spec, bexpr, loop_target)?;
            Ok((
                Expr::Prim {
                    op: PrimOp::AssertCond("promise violated".to_string()),
                    args: vec![cex],
                },
                LTy::new(Ty::Unit, clty.tags.union(pc)),
            ))
        }
        ExecPromise::AllRows(pred) => {
            let ret_cols = match lookup_ty_env(env, ret_var) {
                Some(LTy {
                    ty: Ty::Table(tt), ..
                }) => tt.cols.clone(),
                _ => Vec::new(),
            };
            let cpred = lower_row_expr(ctx, env, &ret_cols, pred)?;
            let neg_pred = RowExpr::Prim {
                op: PrimOp::NotBool,
                args: vec![cpred],
            };
            let bad_plan = Plan::Filter {
                input: Box::new(Plan::SourceExpr(Box::new(Expr::Var(ret_var.to_string())))),
                pred: neg_pred,
            };
            let prog = ctx.prog_view();
            let p_ty = check_plan(&prog, env, pc, in_spec, &bad_plan)
                .map_err(|e| format!("promise all(...) lowering error: {e}"))?;
            let none_bad = Expr::Prim {
                op: PrimOp::Ext(Box::new(ExtPrimOp::TableEmpty)),
                args: vec![Expr::Rel(Box::new(bad_plan))],
            };
            let p_lty = p_ty.to_lty(pc);
            let out_tags = if let Ty::Table(tt) = &p_lty.ty {
                tt.row_tags.union(&p_lty.tags).union(pc)
            } else {
                p_lty.tags.union(pc)
            };
            Ok((
                Expr::Prim {
                    op: PrimOp::AssertCond("promise all(...) violated".to_string()),
                    args: vec![none_bad],
                },
                LTy::new(Ty::Unit, out_tags),
            ))
        }
    }
}

#[derive(Clone)]
struct CaseRow<'a> {
    pats: Vec<ExecPattern>,
    bindings: Vec<(Ident, LTy, Expr)>,
    body: &'a ExecExpr,
}

fn unwrap_literal_as_bool(pat: &ExecPattern) -> Option<Ident> {
    match pat {
        ExecPattern::Lit(Literal::Bool(true)) => Some("true".to_string()),
        ExecPattern::Lit(Literal::Bool(false)) => Some("false".to_string()),
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "Maranget pattern-matrix compilation threads environment, joins, labels, and loop targets"
)]
fn compile_case_matrix(
    ctx: &mut LowerCtx,
    env: &[(Ident, LTy)],
    jenv: &HashMap<Ident, JoinTargetInfo>,
    arm_pc: &TagSet,
    in_spec: bool,
    cols: &[(Ident, LTy)],
    rows: &[CaseRow<'_>],
    loop_target: Option<&LoopTarget>,
) -> Result<(Expr, LTy, bool), String> {
    if rows.is_empty() {
        return Ok((
            Expr::Stop {
                kind: crate::core::syntax::BugKind::UserStop,
                detail: None,
            },
            LTy::new(Ty::Unit, arm_pc.clone()),
            true,
        ));
    }
    if cols.is_empty() {
        let row0 = &rows[0];
        let mut cur_env = env.to_vec();
        let mut rebinds: Vec<(Ident, LTy, Expr)> = Vec::new();
        for (bname, blty, bexpr) in &row0.bindings {
            cur_env.push((bname.clone(), blty.clone()));
            rebinds.push((bname.clone(), blty.clone(), bexpr.clone()));
        }
        let (mut body_ex, mut body_lty) =
            lower_expr(ctx, &cur_env, jenv, arm_pc, in_spec, row0.body, loop_target)?;
        for (bname, blty, bexpr) in rebinds.into_iter().rev() {
            body_ex = Expr::LetE {
                name: bname,
                lty: blty,
                bound: Box::new(bexpr),
                body: Box::new(body_ex),
            };
        }
        body_lty.tags = body_lty.tags.union(arm_pc);
        let div = expr_ends_diverging(&body_ex);
        return Ok((body_ex, body_lty, div));
    }

    // Maranget column selection: if row 0 is completely irrefutable across all remaining columns,
    // bind its variables and lower immediately; otherwise swap the first refutable column of row 0
    // into position 0 so specialization never drops fallback rows in remaining columns.
    if rows[0]
        .pats
        .iter()
        .all(|p| matches!(p, ExecPattern::Wildcard | ExecPattern::Bind(_)))
    {
        let mut next_bindings = rows[0].bindings.clone();
        for (pat, (col_var, col_lty)) in rows[0].pats.iter().zip(cols.iter()) {
            if let ExecPattern::Bind(name) = pat {
                next_bindings.push((name.clone(), col_lty.clone(), Expr::Var(col_var.clone())));
            }
        }
        let completed_row = CaseRow {
            pats: Vec::new(),
            bindings: next_bindings,
            body: rows[0].body,
        };
        return compile_case_matrix(
            ctx,
            env,
            jenv,
            arm_pc,
            in_spec,
            &[],
            &[completed_row],
            loop_target,
        );
    }

    if let Some(col_idx) = rows[0]
        .pats
        .iter()
        .position(|p| !matches!(p, ExecPattern::Wildcard | ExecPattern::Bind(_)))
        && col_idx > 0
    {
        let mut swapped_cols = cols.to_vec();
        swapped_cols.swap(0, col_idx);
        let swapped_rows: Vec<CaseRow<'_>> = rows
            .iter()
            .map(|r| {
                let mut pats = r.pats.clone();
                pats.swap(0, col_idx);
                CaseRow {
                    pats,
                    bindings: r.bindings.clone(),
                    body: r.body,
                }
            })
            .collect();
        return compile_case_matrix(
            ctx,
            env,
            jenv,
            arm_pc,
            in_spec,
            &swapped_cols,
            &swapped_rows,
            loop_target,
        );
    }

    let (head_var, head_lty) = (&cols[0].0, &cols[0].1);
    let tail_cols = &cols[1..];

    // Tuple scrutinee destructuring: project each field cleanly.
    if let Ty::Tuple(elem_ltys) = &head_lty.ty {
        let n = elem_ltys.len();
        let mut proj_vars = Vec::with_capacity(n);
        let mut proj_cols = Vec::with_capacity(n + tail_cols.len());
        let mut cur_env = env.to_vec();
        for (idx, elty) in elem_ltys.iter().enumerate() {
            let pvar = ctx.fresh("pat_tup");
            let eff_elty = elty.add_tags(&head_lty.tags);
            proj_vars.push((pvar.clone(), eff_elty.clone(), idx));
            proj_cols.push((pvar.clone(), eff_elty.clone()));
            cur_env.push((pvar, eff_elty));
        }
        proj_cols.extend_from_slice(tail_cols);

        let expanded_rows: Vec<CaseRow<'_>> = rows
            .iter()
            .filter_map(|r| {
                let first_pat = r.pats.first()?;
                let rest = &r.pats[1..];
                match first_pat {
                    ExecPattern::Tuple(sub) if sub.len() == n => {
                        let mut pats = sub.clone();
                        pats.extend_from_slice(rest);
                        Some(CaseRow {
                            pats,
                            bindings: r.bindings.clone(),
                            body: r.body,
                        })
                    }
                    ExecPattern::Wildcard => {
                        let mut pats = vec![ExecPattern::Wildcard; n];
                        pats.extend_from_slice(rest);
                        Some(CaseRow {
                            pats,
                            bindings: r.bindings.clone(),
                            body: r.body,
                        })
                    }
                    ExecPattern::Bind(name) => {
                        let mut bindings = r.bindings.clone();
                        bindings.push((
                            name.clone(),
                            head_lty.clone(),
                            Expr::Var(head_var.clone()),
                        ));
                        let mut pats = vec![ExecPattern::Wildcard; n];
                        pats.extend_from_slice(rest);
                        Some(CaseRow {
                            pats,
                            bindings,
                            body: r.body,
                        })
                    }
                    _ => None,
                }
            })
            .collect();

        let (mut res_ex, res_lty, div) = compile_case_matrix(
            ctx,
            &cur_env,
            jenv,
            arm_pc,
            in_spec,
            &proj_cols,
            &expanded_rows,
            loop_target,
        )?;
        for (pvar, p_lty, idx) in proj_vars.into_iter().rev() {
            res_ex = Expr::LetE {
                name: pvar,
                lty: p_lty,
                bound: Box::new(Expr::Proj {
                    tup: Box::new(Expr::Var(head_var.clone())),
                    idx: BigInt::from(idx as u64),
                }),
                body: Box::new(res_ex),
            };
        }
        return Ok((res_ex, res_lty, div));
    }

    // List pattern matching ([p0, ..., pk-1] / [] vs wildcard/bind).
    if let Ty::List(el_lty) = &head_lty.ty
        && let Some(ExecPattern::List(pat_elems)) = rows[0].pats.first()
    {
        let target_len = pat_elems.len();
        let eq_cond = Expr::Prim {
            op: PrimOp::Eq,
            args: vec![
                Expr::Prim {
                    op: PrimOp::ListLen,
                    args: vec![Expr::Var(head_var.clone())],
                },
                Expr::Lit(Literal::int(target_len as i64)),
            ],
        };
        let eff_el = el_lty.add_tags(&head_lty.tags);
        let mut elem_vars = Vec::with_capacity(target_len);
        let mut then_cols = Vec::with_capacity(target_len + tail_cols.len());
        let mut then_env = env.to_vec();
        for idx in 0..target_len {
            let evar = ctx.fresh("pat_el");
            elem_vars.push((evar.clone(), eff_el.clone(), idx));
            then_cols.push((evar.clone(), eff_el.clone()));
            then_env.push((evar, eff_el.clone()));
        }
        then_cols.extend_from_slice(tail_cols);

        let mut then_rows = Vec::new();
        let mut else_rows = Vec::new();
        for r in rows {
            match r.pats.first() {
                Some(ExecPattern::List(sub)) if sub.len() == target_len => {
                    let mut pats = sub.clone();
                    pats.extend_from_slice(&r.pats[1..]);
                    then_rows.push(CaseRow {
                        pats,
                        bindings: r.bindings.clone(),
                        body: r.body,
                    });
                }
                Some(ExecPattern::List(_)) => {
                    else_rows.push(r.clone());
                }
                Some(ExecPattern::Wildcard) => {
                    let mut tpats = vec![ExecPattern::Wildcard; target_len];
                    tpats.extend_from_slice(&r.pats[1..]);
                    then_rows.push(CaseRow {
                        pats: tpats,
                        bindings: r.bindings.clone(),
                        body: r.body,
                    });
                    else_rows.push(r.clone());
                }
                Some(ExecPattern::Bind(name)) => {
                    let mut tbind = r.bindings.clone();
                    tbind.push((name.clone(), head_lty.clone(), Expr::Var(head_var.clone())));
                    let mut tpats = vec![ExecPattern::Wildcard; target_len];
                    tpats.extend_from_slice(&r.pats[1..]);
                    then_rows.push(CaseRow {
                        pats: tpats,
                        bindings: tbind,
                        body: r.body,
                    });
                    else_rows.push(r.clone());
                }
                _ => else_rows.push(r.clone()),
            }
        }
        let (mut then_ex, then_lty, then_div) = compile_case_matrix(
            ctx,
            &then_env,
            jenv,
            arm_pc,
            in_spec,
            &then_cols,
            &then_rows,
            loop_target,
        )?;
        for (evar, elty, idx) in elem_vars.into_iter().rev() {
            then_ex = Expr::LetE {
                name: evar,
                lty: elty,
                bound: Box::new(Expr::Prim {
                    op: PrimOp::ListNth,
                    args: vec![
                        Expr::Var(head_var.clone()),
                        Expr::Lit(Literal::int(idx as i64)),
                    ],
                }),
                body: Box::new(then_ex),
            };
        }
        let (else_ex, else_lty, else_div) = compile_case_matrix(
            ctx,
            env,
            jenv,
            arm_pc,
            in_spec,
            cols,
            &else_rows,
            loop_target,
        )?;
        return combine_if_arms(
            &ctx.prog_shell,
            arm_pc,
            eq_cond,
            then_ex,
            &then_lty,
            then_div,
            else_ex,
            &else_lty,
            else_div,
        );
    }

    // Literal / Atom discrimination chain (`1`, `"abc"`, `:atom`, etc.) on non-Bool scalars.
    if let Some(lit) = match rows[0].pats.first() {
        Some(ExecPattern::Lit(l)) if !matches!(head_lty.ty, Ty::Bool) => Some(lower_literal(l)),
        Some(ExecPattern::Atom(a)) => Some(Literal::Text(format!(":{a}"))),
        _ => None,
    } {
        let eq_cond = Expr::Prim {
            op: PrimOp::Eq,
            args: vec![Expr::Var(head_var.clone()), Expr::Lit(lit.clone())],
        };
        let mut then_rows = Vec::new();
        let mut else_rows = Vec::new();
        for r in rows {
            let matches_lit = match r.pats.first() {
                Some(ExecPattern::Lit(l)) => lower_literal(l) == lit,
                Some(ExecPattern::Atom(a)) => Literal::Text(format!(":{a}")) == lit,
                _ => false,
            };
            if matches_lit {
                then_rows.push(CaseRow {
                    pats: r.pats[1..].to_vec(),
                    bindings: r.bindings.clone(),
                    body: r.body,
                });
            } else if let Some(ExecPattern::Wildcard) = r.pats.first() {
                then_rows.push(CaseRow {
                    pats: r.pats[1..].to_vec(),
                    bindings: r.bindings.clone(),
                    body: r.body,
                });
                else_rows.push(r.clone());
            } else if let Some(ExecPattern::Bind(name)) = r.pats.first() {
                let mut tbind = r.bindings.clone();
                tbind.push((name.clone(), head_lty.clone(), Expr::Var(head_var.clone())));
                then_rows.push(CaseRow {
                    pats: r.pats[1..].to_vec(),
                    bindings: tbind,
                    body: r.body,
                });
                else_rows.push(r.clone());
            } else {
                else_rows.push(r.clone());
            }
        }
        let (then_ex, then_lty, then_div) = compile_case_matrix(
            ctx,
            env,
            jenv,
            arm_pc,
            in_spec,
            tail_cols,
            &then_rows,
            loop_target,
        )?;
        let (else_ex, else_lty, else_div) = compile_case_matrix(
            ctx,
            env,
            jenv,
            arm_pc,
            in_spec,
            cols,
            &else_rows,
            loop_target,
        )?;
        return combine_if_arms(
            &ctx.prog_shell,
            arm_pc,
            eq_cond,
            then_ex,
            &then_lty,
            then_div,
            else_ex,
            &else_lty,
            else_div,
        );
    }

    // Algebraic ADT / Bool / Option / Result exhaustive Core `CaseE` dispatch.
    let specs: Vec<(Ident, Vec<LTy>)> = match &head_lty.ty {
        Ty::Bool => vec![("true".to_string(), vec![]), ("false".to_string(), vec![])],
        Ty::Option(inner) => vec![
            ("None".to_string(), vec![]),
            (
                "Some".to_string(),
                vec![LTy::new(inner.as_ref().clone(), head_lty.tags.clone())],
            ),
        ],
        Ty::Result { ok_ty, err_ty } => vec![
            (
                "Ok".to_string(),
                vec![LTy::new(ok_ty.as_ref().clone(), head_lty.tags.clone())],
            ),
            (
                "Error".to_string(),
                vec![LTy::new(err_ty.as_ref().clone(), head_lty.tags.clone())],
            ),
        ],
        Ty::Data(dname) => {
            let decl = ctx
                .prog_shell
                .find_data(dname)
                .ok_or_else(|| format!("unknown data type `{dname}` in `case`"))?;
            decl.ctors
                .iter()
                .map(|c| {
                    (
                        c.name.clone(),
                        c.fields
                            .iter()
                            .map(|f| f.add_tags(&head_lty.tags))
                            .collect(),
                    )
                })
                .collect()
        }
        other => {
            return Err(format!("unsupported `case` scrutinee type `{other:?}`"));
        }
    };

    let mut compiled_arms: Vec<(Ident, Vec<Ident>, Expr, LTy, bool)> =
        Vec::with_capacity(specs.len());
    for (ctor_name, field_ltys) in specs {
        let mut binders = Vec::with_capacity(field_ltys.len());
        let mut arm_env = env.to_vec();
        let mut arm_cols = Vec::with_capacity(field_ltys.len() + tail_cols.len());
        for (i, flty) in field_ltys.iter().enumerate() {
            let bname = ctx.fresh(&format!("case_{ctor_name}_{i}"));
            binders.push(bname.clone());
            arm_cols.push((bname.clone(), flty.add_tags(arm_pc)));
            arm_env.push((bname, flty.add_tags(arm_pc)));
        }
        arm_cols.extend_from_slice(tail_cols);

        let mut ctor_rows = Vec::new();
        for r in rows {
            match r.pats.first() {
                Some(ExecPattern::Ctor { ctor, args }) if ctor == &ctor_name => {
                    let mut pats = args.clone();
                    while pats.len() < field_ltys.len() {
                        pats.push(ExecPattern::Wildcard);
                    }
                    pats.truncate(field_ltys.len());
                    pats.extend_from_slice(&r.pats[1..]);
                    ctor_rows.push(CaseRow {
                        pats,
                        bindings: r.bindings.clone(),
                        body: r.body,
                    });
                }
                Some(pat) if unwrap_literal_as_bool(pat).as_deref() == Some(ctor_name.as_str()) => {
                    ctor_rows.push(CaseRow {
                        pats: r.pats[1..].to_vec(),
                        bindings: r.bindings.clone(),
                        body: r.body,
                    });
                }
                Some(ExecPattern::Wildcard) => {
                    let mut pats = vec![ExecPattern::Wildcard; field_ltys.len()];
                    pats.extend_from_slice(&r.pats[1..]);
                    ctor_rows.push(CaseRow {
                        pats,
                        bindings: r.bindings.clone(),
                        body: r.body,
                    });
                }
                Some(ExecPattern::Bind(name)) => {
                    let mut bindings = r.bindings.clone();
                    bindings.push((name.clone(), head_lty.clone(), Expr::Var(head_var.clone())));
                    let mut pats = vec![ExecPattern::Wildcard; field_ltys.len()];
                    pats.extend_from_slice(&r.pats[1..]);
                    ctor_rows.push(CaseRow {
                        pats,
                        bindings,
                        body: r.body,
                    });
                }
                _ => {}
            }
        }

        let (arm_ex, arm_lty, arm_div) = compile_case_matrix(
            ctx,
            &arm_env,
            jenv,
            arm_pc,
            in_spec,
            &arm_cols,
            &ctor_rows,
            loop_target,
        )?;
        compiled_arms.push((ctor_name, binders, arm_ex, arm_lty, arm_div));
    }

    let prog = ctx.prog_view();
    let (unified_lty, any_non_div) = unify_branch_ltys(
        arm_pc,
        &compiled_arms
            .iter()
            .map(|(_, _, ex, lty, div)| (ex, lty.clone(), *div))
            .collect::<Vec<_>>(),
    )?;

    let arms = compiled_arms
        .into_iter()
        .map(|(ctor, binders, mut ex, mut lty, _div)| {
            if lty.ty != unified_lty.ty {
                if expr_ends_in_stop_or_fail(&ex) {
                    if let Some(wrapped) =
                        rewrite_dead_stop_tail(&prog, ex.clone(), &unified_lty, arm_pc)
                    {
                        ex = wrapped;
                        lty = unified_lty.clone();
                    }
                } else {
                    let (coerced, new_lty) = coerce_to_ty(&prog, ex, &lty, &unified_lty.ty, arm_pc);
                    ex = coerced;
                    lty = new_lty;
                }
            }
            let _ = lty;
            CaseArm {
                ctor,
                binders,
                body: ex,
            }
        })
        .collect();

    Ok((
        Expr::CaseE {
            scrut: Box::new(Expr::Var(head_var.clone())),
            arms,
        },
        unified_lty,
        !any_non_div,
    ))
}

fn unify_branch_ltys(pc: &TagSet, branches: &[(&Expr, LTy, bool)]) -> Result<(LTy, bool), String> {
    let mut non_stop_lty: Option<LTy> = None;
    let mut any_non_div = false;
    let mut union_tags = pc.clone();
    for (ex, lty, div) in branches {
        union_tags = union_tags.union(&lty.tags);
        if !div {
            any_non_div = true;
        }
        if !expr_ends_in_stop_or_fail(ex) {
            non_stop_lty = Some(match non_stop_lty {
                None => lty.clone(),
                Some(prev) => unify_core_lty(&prev, lty).unwrap_or(prev),
            });
        }
    }
    let mut out = non_stop_lty.unwrap_or_else(|| {
        branches
            .first()
            .map_or_else(|| LTy::public(Ty::Unit), |(_, l, _)| l.clone())
    });
    out.tags = union_tags;
    Ok((out, any_non_div))
}

#[expect(
    clippy::too_many_arguments,
    reason = "reconciles structural types and diverging Fail/Stop tails across two IfE branches"
)]
fn combine_if_arms(
    prog: &Program,
    br_pc: &TagSet,
    cond: Expr,
    mut then_ex: Expr,
    then_lty: &LTy,
    then_div: bool,
    mut else_ex: Expr,
    else_lty: &LTy,
    else_div: bool,
) -> Result<(Expr, LTy, bool), String> {
    let (unified_lty, any_non_div) = unify_branch_ltys(
        br_pc,
        &[
            (&then_ex, then_lty.clone(), then_div),
            (&else_ex, else_lty.clone(), else_div),
        ],
    )?;
    if then_lty.ty != unified_lty.ty {
        if expr_ends_in_stop_or_fail(&then_ex) {
            if let Some(wrapped) =
                rewrite_dead_stop_tail(prog, then_ex.clone(), &unified_lty, br_pc)
            {
                then_ex = wrapped;
            }
        } else {
            (then_ex, _) = coerce_to_ty(prog, then_ex, then_lty, &unified_lty.ty, br_pc);
        }
    }
    if else_lty.ty != unified_lty.ty {
        if expr_ends_in_stop_or_fail(&else_ex) {
            if let Some(wrapped) =
                rewrite_dead_stop_tail(prog, else_ex.clone(), &unified_lty, br_pc)
            {
                else_ex = wrapped;
            }
        } else {
            (else_ex, _) = coerce_to_ty(prog, else_ex, else_lty, &unified_lty.ty, br_pc);
        }
    }
    Ok((
        Expr::IfE {
            cond: Box::new(cond),
            then_br: Box::new(then_ex),
            else_br: Box::new(else_ex),
        },
        unified_lty,
        !any_non_div,
    ))
}

type InferStackItem<'a> = (Vec<(Ident, LTy)>, TagSet, &'a ExecExpr);

#[expect(
    clippy::too_many_arguments,
    reason = "iterative loop-jump type inference threads environment, joins, label pc, and jump accumulator"
)]
fn infer_quick_arg_ltys(
    ctx: &mut LowerCtx,
    env: &[(Ident, LTy)],
    jenv: &HashMap<Ident, JoinTargetInfo>,
    pc: &TagSet,
    in_spec: bool,
    expr: &ExecExpr,
    loop_target: Option<&LoopTarget>,
    jump_args_acc: &mut HashMap<Ident, (TagSet, Vec<LTy>)>,
) -> Result<(), String> {
    let mut stack: Vec<InferStackItem<'_>> = vec![(env.to_vec(), pc.clone(), expr)];
    while let Some((cur_env, cur_pc, cur)) = stack.pop() {
        match cur {
            ExecExpr::Jump { label, args } => {
                let target_lbl = match (label.as_str(), loop_target) {
                    ("__break", Some(lt)) => Some(lt.break_lbl.clone()),
                    ("__continue", Some(lt)) => Some(lt.continue_lbl.clone()),
                    _ => None,
                };
                if let Some(tlbl) = target_lbl {
                    let mut arg_ltys = Vec::with_capacity(args.len());
                    for a in args {
                        let (_, alty) = lower_expr(ctx, &cur_env, jenv, &cur_pc, in_spec, a, None)?;
                        arg_ltys.push(alty);
                    }
                    jump_args_acc
                        .entry(tlbl)
                        .and_modify(|(prev_pc, prev_args)| {
                            *prev_pc = prev_pc.union(&cur_pc);
                            for (pa, na) in prev_args.iter_mut().zip(&arg_ltys) {
                                *pa =
                                    unify_core_lty(pa, na).unwrap_or_else(|| pa.add_tags(&na.tags));
                            }
                        })
                        .or_insert_with(|| (cur_pc.clone(), arg_ltys));
                }
            }
            ExecExpr::LetE {
                name,
                lty,
                bound,
                body,
            } => {
                let (_, b_lty) =
                    lower_expr(ctx, &cur_env, jenv, &cur_pc, in_spec, bound, loop_target)?;
                let mut next_env = cur_env.clone();
                let decl = lower_lty(lty);
                next_env.push((
                    name.clone(),
                    LTy::new(decl.ty, decl.tags.union(&b_lty.tags).union(&cur_pc)),
                ));
                stack.push((next_env, cur_pc.clone(), body));
                stack.push((cur_env, cur_pc, bound));
            }
            ExecExpr::IfE {
                cond,
                then_br,
                else_br,
            } => {
                let (_, clty) =
                    lower_expr(ctx, &cur_env, jenv, &cur_pc, in_spec, cond, loop_target)?;
                let br_pc = cur_pc.union(&clty.tags);
                stack.push((cur_env.clone(), br_pc.clone(), else_br));
                stack.push((cur_env, br_pc, then_br));
            }
            ExecExpr::CaseE { scrut, arms } => {
                let (_, slty) =
                    lower_expr(ctx, &cur_env, jenv, &cur_pc, in_spec, scrut, loop_target)?;
                let arm_pc = cur_pc.union(&slty.tags);
                for a in arms {
                    let mut aenv = cur_env.clone();
                    collect_pattern_bindings(
                        &ctx.prog_shell,
                        &a.pattern,
                        &slty.add_tags(&arm_pc),
                        &mut aenv,
                    );
                    stack.push((aenv, arm_pc.clone(), &a.body));
                }
            }
            ExecExpr::Join {
                params, rhs, body, ..
            } => {
                stack.push((cur_env.clone(), cur_pc.clone(), body));
                let mut rhs_env = cur_env;
                for (n, l) in params {
                    rhs_env.push((n.clone(), lower_lty(l)));
                }
                stack.push((rhs_env, cur_pc, rhs));
            }
            ExecExpr::ForLoop { after, .. } | ExecExpr::WhileLoop { after, .. } => {
                // Inner loops handle their own __break/__continue; only inspect `after` for outer loop jumps!
                stack.push((cur_env, cur_pc, after));
            }
            _ => {}
        }
    }
    Ok(())
}

fn collect_pattern_bindings(
    prog: &Program,
    pat: &ExecPattern,
    scrut: &LTy,
    out_env: &mut Vec<(Ident, LTy)>,
) {
    match pat {
        ExecPattern::Wildcard | ExecPattern::Lit(_) | ExecPattern::Atom(_) => {}
        ExecPattern::Bind(name) => out_env.push((name.clone(), scrut.clone())),
        ExecPattern::Tuple(subs) => {
            if let Ty::Tuple(elems) = &scrut.ty {
                for (sub, el) in subs.iter().zip(elems) {
                    collect_pattern_bindings(prog, sub, &el.add_tags(&scrut.tags), out_env);
                }
            }
        }
        ExecPattern::List(subs) => {
            if let Ty::List(el) = &scrut.ty {
                for sub in subs {
                    collect_pattern_bindings(prog, sub, &el.add_tags(&scrut.tags), out_env);
                }
            }
        }
        ExecPattern::Ctor { ctor, args } => {
            let field_ltys: Vec<LTy> = match &scrut.ty {
                Ty::Option(inner) if ctor == "Some" => {
                    vec![LTy::new(inner.as_ref().clone(), scrut.tags.clone())]
                }
                Ty::Result { ok_ty, .. } if ctor == "Ok" => {
                    vec![LTy::new(ok_ty.as_ref().clone(), scrut.tags.clone())]
                }
                Ty::Result { err_ty, .. } if ctor == "Error" => {
                    vec![LTy::new(err_ty.as_ref().clone(), scrut.tags.clone())]
                }
                Ty::Data(dname) => prog
                    .find_data(dname)
                    .and_then(|d| d.ctors.iter().find(|c| c.name == *ctor))
                    .map(|c| c.fields.iter().map(|f| f.add_tags(&scrut.tags)).collect())
                    .unwrap_or_default(),
                _ => Vec::new(),
            };
            for (sub, fl) in args.iter().zip(&field_ltys) {
                collect_pattern_bindings(prog, sub, fl, out_env);
            }
        }
    }
}

fn resolve_expr_lty(ctx: &LowerCtx, declared: &LTy, name: Option<&str>, bound_lty: &LTy) -> LTy {
    let decl = lower_lty(declared);
    if let Some(vname) = name
        && contains_unresolved_list(&declared.ty)
        && let Some(refined) = ctx.resolved_var_ltys.get(vname)
    {
        return LTy::new(
            refined.ty.clone(),
            refined.tags.union(&decl.tags).union(&bound_lty.tags),
        );
    }
    if lty_subtype(bound_lty, &decl) {
        return decl;
    }
    if contains_unresolved_list(&declared.ty) && matches!(bound_lty.ty, Ty::List(_)) {
        return bound_lty.add_tags(&decl.tags);
    }
    unify_core_lty(&decl, bound_lty).unwrap_or_else(|| bound_lty.clone())
}

fn lower_expr(
    ctx: &mut LowerCtx,
    env: &[(Ident, LTy)],
    jenv: &HashMap<Ident, JoinTargetInfo>,
    pc: &TagSet,
    in_spec: bool,
    expr: &ExecExpr,
    loop_target: Option<&LoopTarget>,
) -> Result<(Expr, LTy), String> {
    lower_expr_inner(ctx, env, jenv, pc, in_spec, expr, loop_target)
}

#[expect(
    clippy::too_many_lines,
    reason = "total Core 1.0 expression lowering handles every surface AST form systematically"
)]
fn lower_expr_inner(
    ctx: &mut LowerCtx,
    env: &[(Ident, LTy)],
    jenv: &HashMap<Ident, JoinTargetInfo>,
    pc: &TagSet,
    in_spec: bool,
    expr: &ExecExpr,
    loop_target: Option<&LoopTarget>,
) -> Result<(Expr, LTy), String> {
    let prog = ctx.prog_view();
    match expr {
        ExecExpr::Lit(l) => {
            let cl = lower_literal(l);
            let lty = check_literal(&ctx.prog_shell, pc, &cl).map_err(|e| e.to_string())?;
            Ok((Expr::Lit(cl), lty))
        }
        ExecExpr::Var(v) => {
            let lty = lookup_ty_env(env, v)
                .ok_or_else(|| format!("unbound variable `{v}` during Core lowering"))?;
            Ok((Expr::Var(v.clone()), lty.add_tags(pc)))
        }
        ExecExpr::ConstRef(c) => {
            let cdecl = ctx
                .prog_shell
                .find_const(c)
                .ok_or_else(|| format!("unknown constant `{c}` during Core lowering"))?;
            Ok((Expr::ConstRef(c.clone()), cdecl.lty.add_tags(pc)))
        }
        ExecExpr::TableLit { schema, rows } => {
            let mut cs = lower_table_ty(schema);
            cs.row_tags = cs.row_tags.union(pc);
            cs.order_tags = cs.order_tags.union(pc);
            let crows = rows
                .iter()
                .map(|r| crate::core::syntax::RowLit {
                    cells: r.cells.iter().map(lower_literal).collect(),
                })
                .collect();
            Ok((
                Expr::TableLit {
                    schema: cs.clone(),
                    rows: crows,
                },
                LTy::new(Ty::Table(cs), pc.clone()),
            ))
        }
        ExecExpr::LetE {
            name: first_name,
            lty: first_lty,
            bound: first_bound,
            body: first_body,
        } => {
            let mut cur_env = env.to_vec();
            let mut spine: Vec<(Ident, LTy, Expr)> = Vec::new();
            let mut cur_let = (first_name, first_lty, first_bound, first_body);
            let (mut res_ex, res_lty) = loop {
                let (name, lty, bound, body) = cur_let;
                let (cbound, final_decl) = {
                    let env: &[(Ident, LTy)] = &cur_env;
                    // When `bound` is a `try`-desugared `CaseE` whose ok type cannot synthesize a dead
                    // dummy value (e.g., capabilities like `ReadDB` from `try files.open_sqlite(...)`),
                    // push `LetE(name, ..., arm.body, body)` into the single non-diverging arm so the
                    // diverging arm unifies against `body`'s return type instead of the capability type.
                    if let ExecExpr::CaseE { scrut, arms } = bound.as_ref()
                        && (dummy_expr_for_ty(&prog, &lower_ty(&lty.ty), &mut HashSet::new())
                            .is_none()
                            || arms.iter().any(|a| exec_ends_in_jump(&a.body)))
                        && arms
                            .iter()
                            .filter(|a| !exec_ends_diverging(&a.body))
                            .count()
                            == 1
                        && arms.iter().any(|a| exec_ends_diverging(&a.body))
                    {
                        let (cscrut, slty) =
                            lower_expr(ctx, env, jenv, pc, in_spec, scrut, loop_target)?;
                        let arm_pc = pc.union(&slty.tags);
                        let inlined_arms: Vec<ExecCaseArm> = arms
                            .iter()
                            .map(|a| {
                                if exec_ends_diverging(&a.body) {
                                    a.clone()
                                } else {
                                    ExecCaseArm {
                                        pattern: a.pattern.clone(),
                                        body: ExecExpr::LetE {
                                            name: name.clone(),
                                            lty: lty.clone(),
                                            bound: Box::new(a.body.clone()),
                                            body: body.clone(),
                                        },
                                    }
                                }
                            })
                            .collect();
                        let rows: Vec<CaseRow<'_>> = inlined_arms
                            .iter()
                            .map(|a| CaseRow {
                                pats: vec![a.pattern.clone()],
                                bindings: Vec::new(),
                                body: &a.body,
                            })
                            .collect();
                        let scrut_var = ctx.fresh("scrut");
                        let mut body_env = env.to_vec();
                        body_env.push((scrut_var.clone(), slty.clone()));
                        let (compiled, out_lty, _) = compile_case_matrix(
                            ctx,
                            &body_env,
                            jenv,
                            &arm_pc,
                            in_spec,
                            &[(scrut_var.clone(), slty.clone())],
                            &rows,
                            loop_target,
                        )?;
                        return Ok((
                            Expr::LetE {
                                name: scrut_var,
                                lty: slty,
                                bound: Box::new(cscrut),
                                body: Box::new(compiled),
                            },
                            out_lty,
                        ));
                    }
                    // Check whether `bound` ends in Stop/Fail on an unbalanced branch vs returning a value,
                    // and handle `[]` / `none` unresolved types cleanly.
                    let (mut cbound, blty) =
                        lower_expr(ctx, env, jenv, pc, in_spec, bound, loop_target)?;
                    let resolved_decl = resolve_expr_lty(ctx, lty, Some(name), &blty);
                    // If bound is an empty ListLit(Unit) and resolved_decl is List(T), upgrade the ListLit directly!
                    if let Expr::Prim {
                        op: PrimOp::ListLit(_),
                        args,
                    } = &mut cbound
                        && args.is_empty()
                        && let Ty::List(ref el) = resolved_decl.ty
                    {
                        cbound = Expr::Prim {
                            op: PrimOp::ListLit(el.as_ref().clone()),
                            args: Vec::new(),
                        };
                    } else if let Expr::Lit(Literal::NoneLit(_)) = &cbound
                        && let Ty::Option(ref inner) = resolved_decl.ty
                    {
                        cbound = Expr::Lit(Literal::NoneLit(inner.as_ref().clone()));
                    } else if let Expr::Prim {
                        op: PrimOp::MapLit { .. },
                        args,
                    } = &cbound
                        && args.is_empty()
                        && let Ty::Map { ref key, ref val } = resolved_decl.ty
                    {
                        cbound = Expr::Prim {
                            op: PrimOp::MapLit {
                                key_lty: key.as_ref().clone(),
                                val_lty: val.as_ref().clone(),
                            },
                            args: Vec::new(),
                        };
                    }
                    let cbound_lty = LTy::new(
                        if let Expr::Prim {
                            op: PrimOp::ListLit(el),
                            args,
                        } = &cbound
                            && args.is_empty()
                        {
                            Ty::List(Box::new(el.clone()))
                        } else if let Expr::Lit(Literal::NoneLit(inner)) = &cbound {
                            Ty::Option(Box::new(inner.clone()))
                        } else if let Expr::Prim {
                            op: PrimOp::MapLit { key_lty, val_lty },
                            args,
                        } = &cbound
                            && args.is_empty()
                        {
                            Ty::Map {
                                key: Box::new(key_lty.clone()),
                                val: Box::new(val_lty.clone()),
                            }
                        } else {
                            blty.ty.clone()
                        },
                        blty.tags.clone(),
                    );
                    let final_decl = if lty_subtype(&cbound_lty, &resolved_decl) {
                        resolved_decl
                    } else if !has_cap_or_fn_ty(&cbound_lty.ty)
                        && valid_lty(&prog, &resolved_decl)
                        && ty_tag_subtype(&cbound_lty.ty, &resolved_decl.ty)
                        && cbound_lty.tags.is_subset(&resolved_decl.tags)
                    {
                        cbound = Expr::Prim {
                            op: PrimOp::UpcastLTy(resolved_decl.clone()),
                            args: vec![cbound],
                        };
                        resolved_decl
                    } else {
                        // Keep exact inferred bound LTy if bound produced tighter/exact tags (e.g. from Core host ops).
                        unify_core_lty(&resolved_decl, &cbound_lty)
                            .unwrap_or_else(|| cbound_lty.clone())
                    };
                    (cbound, final_decl)
                };
                cur_env.push((name.clone(), final_decl.add_tags(pc)));
                spine.push((name.clone(), final_decl, cbound));
                if let ExecExpr::LetE {
                    name: next_name,
                    lty: next_lty,
                    bound: next_bound,
                    body: next_body,
                } = body.as_ref()
                {
                    cur_let = (next_name, next_lty, next_bound, next_body);
                } else {
                    break lower_expr(ctx, &cur_env, jenv, pc, in_spec, body, loop_target)?;
                }
            };
            for (name, final_decl, cbound) in spine.into_iter().rev() {
                res_ex = Expr::LetE {
                    name,
                    lty: final_decl,
                    bound: Box::new(cbound),
                    body: Box::new(res_ex),
                };
            }
            Ok((res_ex, res_lty))
        }
        ExecExpr::IfE {
            cond: first_cond,
            then_br: first_then,
            else_br: first_else,
        } => {
            struct IfArmFrame {
                ccond: Expr,
                clty: LTy,
                then_ex: Expr,
                then_lty: LTy,
                br_pc: TagSet,
            }
            let mut cur_pc = pc.clone();
            let mut arms: Vec<IfArmFrame> = Vec::new();
            let mut cur_cond = first_cond;
            let mut cur_then = first_then;
            let mut cur_else = first_else;
            let (mut else_ex, mut else_lty) = loop {
                let (ccond, clty) =
                    lower_expr(ctx, env, jenv, &cur_pc, in_spec, cur_cond, loop_target)?;
                let br_pc = cur_pc.union(&clty.tags);
                let (then_ex, then_lty) =
                    lower_expr(ctx, env, jenv, &br_pc, in_spec, cur_then, loop_target)?;
                arms.push(IfArmFrame {
                    ccond,
                    clty,
                    then_ex,
                    then_lty,
                    br_pc: br_pc.clone(),
                });
                cur_pc = br_pc;
                if let ExecExpr::IfE {
                    cond: next_cond,
                    then_br: next_then,
                    else_br: next_else,
                } = cur_else.as_ref()
                {
                    cur_cond = next_cond;
                    cur_then = next_then;
                    cur_else = next_else;
                } else {
                    break lower_expr(ctx, env, jenv, &cur_pc, in_spec, cur_else, loop_target)?;
                }
            };
            let mut else_div = expr_ends_diverging(&else_ex);
            for frame in arms.into_iter().rev() {
                let then_div = expr_ends_diverging(&frame.then_ex);
                if matches!(frame.ccond, Expr::Lit(_) | Expr::Var(_)) {
                    let (ex, out_lty, div) = combine_if_arms(
                        &ctx.prog_shell,
                        &frame.br_pc,
                        frame.ccond,
                        frame.then_ex,
                        &frame.then_lty,
                        then_div,
                        else_ex,
                        &else_lty,
                        else_div,
                    )?;
                    else_ex = ex;
                    else_lty = out_lty;
                    else_div = div;
                } else {
                    let cond_var = ctx.fresh("if_cond");
                    let (if_ex, out_lty, div) = combine_if_arms(
                        &ctx.prog_shell,
                        &frame.br_pc,
                        Expr::Var(cond_var.clone()),
                        frame.then_ex,
                        &frame.then_lty,
                        then_div,
                        else_ex,
                        &else_lty,
                        else_div,
                    )?;
                    else_ex = Expr::LetE {
                        name: cond_var,
                        lty: frame.clty,
                        bound: Box::new(frame.ccond),
                        body: Box::new(if_ex),
                    };
                    else_lty = out_lty;
                    else_div = div;
                }
            }
            Ok((else_ex, else_lty))
        }
        ExecExpr::CaseE { scrut, arms } => {
            let (cscrut, slty) = lower_expr(ctx, env, jenv, pc, in_spec, scrut, loop_target)?;
            let arm_pc = pc.union(&slty.tags);
            let rows: Vec<CaseRow<'_>> = arms
                .iter()
                .map(|a| CaseRow {
                    pats: vec![a.pattern.clone()],
                    bindings: Vec::new(),
                    body: &a.body,
                })
                .collect();
            let scrut_var = ctx.fresh("scrut");
            let mut body_env = env.to_vec();
            body_env.push((scrut_var.clone(), slty.clone()));
            let (compiled, out_lty, _) = compile_case_matrix(
                ctx,
                &body_env,
                jenv,
                &arm_pc,
                in_spec,
                &[(scrut_var.clone(), slty.clone())],
                &rows,
                loop_target,
            )?;
            Ok((
                Expr::LetE {
                    name: scrut_var,
                    lty: slty,
                    bound: Box::new(cscrut),
                    body: Box::new(compiled),
                },
                out_lty,
            ))
        }
        ExecExpr::Lam {
            params,
            pc: fn_pc,
            ret,
            body,
        } => {
            let cparams: Vec<(Ident, LTy)> = params
                .iter()
                .map(|(n, l)| (n.clone(), lower_lty(l)))
                .collect();
            let mut cret = lower_lty(ret);
            cret.tags = cret.tags.union(fn_pc);
            let body_env = extend_ty_env(env, &cparams);
            let (mut cbody, body_lty) =
                lower_expr(ctx, &body_env, &HashMap::new(), fn_pc, in_spec, body, None)?;
            cbody = coerce_core_expr(&prog, cbody, &body_lty, &cret, fn_pc);
            if !lty_subtype(&body_lty, &cret) && cret.ty == body_lty.ty {
                cret = body_lty;
            }
            let ty = Ty::Fn {
                params: cparams.iter().map(|(_, l)| l.clone()).collect(),
                pc: fn_pc.clone(),
                ret: Box::new(cret.clone()),
            };
            Ok((
                Expr::Lam {
                    params: cparams,
                    pc: fn_pc.clone(),
                    ret: cret,
                    body: Arc::new(cbody),
                },
                LTy::new(ty, pc.clone()),
            ))
        }
        ExecExpr::App { fn_expr, args } => {
            let (cfn, fn_lty) = lower_expr(ctx, env, jenv, pc, in_spec, fn_expr, loop_target)?;
            let mut cargs = Vec::with_capacity(args.len());
            let mut altys = Vec::with_capacity(args.len());
            for a in args {
                let (ca, al) = lower_expr(ctx, env, jenv, pc, in_spec, a, loop_target)?;
                cargs.push(ca);
                altys.push(al);
            }
            if let Ty::Fn { params, ret, .. } = &fn_lty.ty {
                let aligned_args = cargs
                    .into_iter()
                    .zip(altys.iter())
                    .zip(params.iter())
                    .map(|((ca, al), pl)| coerce_core_expr(&prog, ca, al, pl, pc))
                    .collect();
                let call_pc = pc.union(&fn_lty.tags);
                Ok((
                    Expr::App {
                        fn_expr: Box::new(cfn),
                        args: aligned_args,
                    },
                    ret.add_tags(&call_pc),
                ))
            } else {
                Err("App target is not a function".to_string())
            }
        }
        ExecExpr::Call { fn_name, args } => {
            let mut frames: Vec<(&Ident, &[ExecExpr])> = Vec::new();
            let mut cur_fn = fn_name;
            let mut cur_args: &[ExecExpr] = args;
            let (mut acc_ex, mut acc_lty) = loop {
                if let Some((first, tail)) = cur_args.split_first()
                    && matches!(first, ExecExpr::Call { .. })
                {
                    frames.push((cur_fn, tail));
                    let ExecExpr::Call {
                        fn_name: next_fn,
                        args: next_args,
                    } = first
                    else {
                        unreachable!();
                    };
                    cur_fn = next_fn;
                    cur_args = next_args;
                } else {
                    let mut cargs = Vec::with_capacity(cur_args.len());
                    let mut altys = Vec::with_capacity(cur_args.len());
                    for a in cur_args {
                        let (ca, al) = lower_expr(ctx, env, jenv, pc, in_spec, a, loop_target)?;
                        cargs.push(ca);
                        altys.push(al);
                    }
                    let Some((params, _fn_pc, ret_lty, _)) = ctx.fun_sigs.get(cur_fn).cloned()
                    else {
                        return Err(format!("unknown function `{cur_fn}` in Call"));
                    };
                    let aligned_args = cargs
                        .into_iter()
                        .zip(altys.iter())
                        .zip(params.iter())
                        .map(|((ca, al), (_, pl))| {
                            coerce_core_expr(&ctx.prog_shell, ca, al, pl, pc)
                        })
                        .collect();
                    break (
                        Expr::Call {
                            fn_name: cur_fn.clone(),
                            args: aligned_args,
                        },
                        ret_lty.add_tags(pc),
                    );
                }
            };
            for (f_name, tail_args) in frames.into_iter().rev() {
                let mut cargs = Vec::with_capacity(1 + tail_args.len());
                let mut altys = Vec::with_capacity(1 + tail_args.len());
                cargs.push(acc_ex);
                altys.push(acc_lty);
                for a in tail_args {
                    let (ca, al) = lower_expr(ctx, env, jenv, pc, in_spec, a, loop_target)?;
                    cargs.push(ca);
                    altys.push(al);
                }
                let Some((params, _fn_pc, ret_lty, _)) = ctx.fun_sigs.get(f_name).cloned() else {
                    return Err(format!("unknown function `{f_name}` in Call"));
                };
                let aligned_args = cargs
                    .into_iter()
                    .zip(altys.iter())
                    .zip(params.iter())
                    .map(|((ca, al), (_, pl))| coerce_core_expr(&ctx.prog_shell, ca, al, pl, pc))
                    .collect();
                acc_ex = Expr::Call {
                    fn_name: f_name.clone(),
                    args: aligned_args,
                };
                acc_lty = ret_lty.add_tags(pc);
            }
            Ok((acc_ex, acc_lty))
        }
        ExecExpr::Join {
            label,
            params,
            rhs,
            body,
        } => {
            // Compute tight join_pc and parameter tags from `body` (+ any self jumps in `rhs`).
            let init_params: Vec<(Ident, LTy)> = params
                .iter()
                .map(|(n, l)| (n.clone(), lower_lty(l)))
                .collect();
            let prelim_sig = JoinTargetInfo {
                params: init_params.clone(),
                ret_lty: None,
            };
            let mut jenv_with = jenv.clone();
            jenv_with.insert(label.clone(), prelim_sig);
            let rhs_env_init = extend_ty_env(env, &init_params);

            // Lower body once cleanly under preliminary jenv so we can measure real `infer_jump_pc`
            // on Core AST + aligned Jump arguments!
            let (mut cbody, mut body_lty) =
                lower_expr(ctx, env, &jenv_with, pc, in_spec, body, loop_target)?;
            if label.starts_with("__spec_ret_")
                && body_lty.ty != Ty::Unit
                && !expr_ends_in_stop_or_fail(&cbody)
            {
                let disc = ctx.fresh("spec_body_discard");
                cbody = Expr::LetE {
                    name: disc,
                    lty: body_lty.clone(),
                    bound: Box::new(cbody),
                    body: Box::new(Expr::Lit(Literal::Unit)),
                };
                body_lty = LTy::new(Ty::Unit, body_lty.tags.union(pc));
            }
            let mut join_pc = pc.union(&infer_jump_pc(&ctx.prog_shell, label, env, pc, &cbody));
            let (crhs, _r_tmp) = lower_expr(
                ctx,
                &rhs_env_init,
                &jenv_with,
                &join_pc,
                in_spec,
                rhs,
                loop_target,
            )?;
            join_pc = join_pc.union(&infer_jump_pc(
                &ctx.prog_shell,
                label,
                &rhs_env_init,
                &join_pc,
                &crhs,
            ));

            let final_params: Vec<(Ident, LTy)> = init_params
                .into_iter()
                .map(|(n, mut l)| {
                    if let Some(ref_lty) = ctx.resolved_var_ltys.get(&n)
                        && contains_unresolved_list(&l.ty)
                    {
                        l.ty = ref_lty.ty.clone();
                    }
                    l.tags = l.tags.union(&join_pc);
                    (n, l)
                })
                .collect();

            let rhs_env = extend_ty_env(env, &final_params);
            jenv_with.insert(
                label.clone(),
                JoinTargetInfo {
                    params: final_params.clone(),
                    ret_lty: Some(body_lty.add_tags(&join_pc)),
                },
            );
            let (crhs_pass1, rhs_lty) = lower_expr(
                ctx,
                &rhs_env,
                &jenv_with,
                &join_pc,
                in_spec,
                rhs,
                loop_target,
            )?;
            let ret_lty = if expr_ends_diverging(&cbody) {
                rhs_lty.add_tags(&join_pc)
            } else if expr_ends_diverging(&crhs_pass1) {
                body_lty.add_tags(&join_pc)
            } else {
                unify_core_lty(&rhs_lty, &body_lty)
                    .unwrap_or_else(|| rhs_lty.clone())
                    .add_tags(&join_pc)
            };

            jenv_with.insert(
                label.clone(),
                JoinTargetInfo {
                    params: final_params.clone(),
                    ret_lty: Some(ret_lty.clone()),
                },
            );
            // Re-lower body & rhs with finalized `ret_lty` & `final_params` so `Jump` args align!
            let (mut cbody2, mut b2_lty) =
                lower_expr(ctx, env, &jenv_with, pc, in_spec, body, loop_target)?;
            let (mut crhs2, mut r2_lty) = lower_expr(
                ctx,
                &rhs_env,
                &jenv_with,
                &join_pc,
                in_spec,
                rhs,
                loop_target,
            )?;
            if label.starts_with("__spec_ret_")
                && b2_lty.ty != Ty::Unit
                && !expr_ends_in_stop_or_fail(&cbody2)
            {
                let disc = ctx.fresh("spec_body_discard");
                cbody2 = Expr::LetE {
                    name: disc,
                    lty: b2_lty.clone(),
                    bound: Box::new(cbody2),
                    body: Box::new(Expr::Lit(Literal::Unit)),
                };
                b2_lty = LTy::new(Ty::Unit, b2_lty.tags.union(pc));
            }
            let target_ret =
                if expr_ends_in_stop_or_fail(&cbody2) && !expr_ends_in_stop_or_fail(&crhs2) {
                    let tgt = r2_lty.add_tags(&join_pc);
                    if let Some(wrapped) =
                        rewrite_dead_stop_tail(&ctx.prog_shell, cbody2.clone(), &tgt, pc)
                    {
                        cbody2 = wrapped;
                        b2_lty = tgt.clone();
                    }
                    tgt
                } else if expr_ends_in_stop_or_fail(&crhs2) && !expr_ends_in_stop_or_fail(&cbody2) {
                    let tgt = b2_lty.add_tags(&join_pc);
                    if let Some(wrapped) =
                        rewrite_dead_stop_tail(&ctx.prog_shell, crhs2.clone(), &tgt, &join_pc)
                    {
                        crhs2 = wrapped;
                        r2_lty = tgt.clone();
                    }
                    tgt
                } else {
                    unify_core_lty(&r2_lty, &b2_lty)
                        .unwrap_or_else(|| ret_lty.clone())
                        .add_tags(&join_pc)
                };
            if !lty_subtype(&b2_lty, &target_ret) {
                cbody2 = coerce_core_expr(&ctx.prog_shell, cbody2, &b2_lty, &target_ret, pc);
            }
            if !lty_subtype(&r2_lty, &target_ret) {
                crhs2 = coerce_core_expr(&ctx.prog_shell, crhs2, &r2_lty, &target_ret, &join_pc);
            }
            Ok((
                Expr::Join {
                    label: label.clone(),
                    params: final_params,
                    rhs: Box::new(crhs2),
                    body: Box::new(cbody2),
                },
                target_ret,
            ))
        }
        ExecExpr::Jump { label, args } => {
            let target_lbl = match (label.as_str(), loop_target) {
                ("__break", Some(lt)) => lt.break_lbl.clone(),
                ("__continue", Some(lt)) => lt.continue_lbl.clone(),
                _ => label.clone(),
            };
            let is_for_continue =
                label == "__continue" && loop_target.and_then(|lt| lt.idx_var.as_ref()).is_some();

            let mut cargs = Vec::with_capacity(usize::from(is_for_continue) + args.len());
            let mut altys = Vec::with_capacity(usize::from(is_for_continue) + args.len());
            if label == "__continue"
                && let Some(lt) = loop_target
                && let Some(iv) = &lt.idx_var
            {
                let iv_lty = lookup_ty_env(env, iv)
                    .map(|l| l.add_tags(pc))
                    .unwrap_or_else(|| LTy::new(Ty::Int, pc.clone()));
                cargs.push(Expr::Prim {
                    op: PrimOp::AddInt,
                    args: vec![Expr::Var(iv.clone()), Expr::Lit(Literal::int(1i64))],
                });
                altys.push(iv_lty);
            }
            for a in args {
                let (ca, al) = lower_expr(ctx, env, jenv, pc, in_spec, a, loop_target)?;
                cargs.push(ca);
                altys.push(al);
            }

            let out_lty = if let Some(sig) = jenv.get(&target_lbl) {
                if sig.params.len() == cargs.len() {
                    cargs = cargs
                        .into_iter()
                        .zip(altys.iter())
                        .zip(sig.params.iter())
                        .map(|((ca, al), (_, pl))| coerce_core_expr(&prog, ca, al, pl, pc))
                        .collect();
                }
                sig.ret_lty
                    .clone()
                    .unwrap_or_else(|| LTy::new(Ty::Unit, pc.clone()))
            } else {
                LTy::new(Ty::Unit, pc.clone())
            };
            Ok((
                Expr::Jump {
                    label: target_lbl,
                    args: cargs,
                },
                out_lty,
            ))
        }
        ExecExpr::ForLoop {
            item_var,
            iter_expr,
            state_vars,
            body,
            after,
        } => lower_for_loop(
            ctx,
            env,
            jenv,
            pc,
            in_spec,
            item_var,
            iter_expr,
            state_vars,
            body,
            after,
            loop_target,
        ),
        ExecExpr::WhileLoop {
            cond,
            state_vars,
            body,
            after,
        } => lower_while_loop(
            ctx,
            env,
            jenv,
            pc,
            in_spec,
            cond,
            state_vars,
            body,
            after,
            loop_target,
        ),
        ExecExpr::Tuple(elems) => {
            let mut cexs = Vec::with_capacity(elems.len());
            let mut eltys = Vec::with_capacity(elems.len());
            for e in elems {
                let (ce, el) = lower_expr(ctx, env, jenv, pc, in_spec, e, loop_target)?;
                cexs.push(ce);
                eltys.push(el);
            }
            Ok((Expr::Tuple(cexs), LTy::new(Ty::Tuple(eltys), pc.clone())))
        }
        ExecExpr::Proj { tup, idx } => {
            let (ctup, tlty) = lower_expr(ctx, env, jenv, pc, in_spec, tup, loop_target)?;
            let Ty::Tuple(ref elems) = tlty.ty else {
                return Err("projection requires Tuple".to_string());
            };
            let idx_usize = idx
                .to_usize()
                .ok_or("tuple projection index negative/overflow")?;
            let elty = elems
                .get(idx_usize)
                .ok_or("tuple projection index out of bounds")?;
            Ok((
                Expr::Proj {
                    tup: Box::new(ctup),
                    idx: idx.clone(),
                },
                elty.add_tags(&tlty.tags.union(pc)),
            ))
        }
        ExecExpr::Ctor {
            type_name,
            ctor_name,
            args,
        } => {
            let mut cargs = Vec::with_capacity(args.len());
            let mut altys = Vec::with_capacity(args.len());
            for a in args {
                let (ca, al) = lower_expr(ctx, env, jenv, pc, in_spec, a, loop_target)?;
                cargs.push(ca);
                altys.push(al);
            }
            let cdecl = prog
                .find_data(type_name)
                .and_then(|d| d.ctors.iter().find(|c| c.name == *ctor_name))
                .ok_or_else(|| format!("unknown constructor `{type_name}.{ctor_name}`"))?;
            if altys.len() != cdecl.fields.len() {
                return Err(format!("constructor `{ctor_name}` arity mismatch"));
            }
            let mut extra = pc.clone();
            let mut aligned = Vec::with_capacity(cargs.len());
            for ((ca, al), f) in cargs.into_iter().zip(altys).zip(&cdecl.fields) {
                let excess = al.tags.diff(&f.tags);
                extra = extra.union(&excess);
                let target = LTy::new(f.ty.clone(), f.tags.union(&al.tags).union(pc));
                aligned.push(coerce_core_expr(&prog, ca, &al, &target, pc));
            }
            Ok((
                Expr::Ctor {
                    type_name: type_name.clone(),
                    ctor_name: ctor_name.clone(),
                    args: aligned,
                },
                LTy::new(Ty::Data(type_name.clone()), extra),
            ))
        }
        ExecExpr::Prim { op, args } => {
            // `Stats.corr` wraps Core `Option(Float)` in `CaseE` returning `Float` (CANONICAL_NAN on None).
            if let ExecPrimOp::Core(PrimOp::StatsCorr { col_x, col_y }) = op {
                let mut cargs = Vec::with_capacity(args.len());
                let mut altys = Vec::with_capacity(args.len());
                for a in args {
                    let (ca, al) = lower_expr(ctx, env, jenv, pc, in_spec, a, loop_target)?;
                    cargs.push(ca);
                    altys.push(al);
                }
                let cop = PrimOp::StatsCorr {
                    col_x: col_x.clone(),
                    col_y: col_y.clone(),
                };
                let opt_lty = check_prim_op(&prog, pc, &cop, &altys).map_err(|e| e.to_string())?;
                let v = ctx.fresh("corr_val");
                let core_call = Expr::Prim {
                    op: cop,
                    args: cargs,
                };
                let expr = Expr::CaseE {
                    scrut: Box::new(core_call),
                    arms: vec![
                        CaseArm {
                            ctor: "Some".to_string(),
                            binders: vec![v.clone()],
                            body: Expr::Var(v),
                        },
                        CaseArm {
                            ctor: "None".to_string(),
                            binders: Vec::new(),
                            body: Expr::Lit(Literal::Float(Float64::CANONICAL_NAN)),
                        },
                    ],
                };
                return Ok((expr, LTy::new(Ty::Float, opt_lty.tags)));
            }
            fn apply_prim(
                prog: &Program,
                pc: &TagSet,
                in_spec: bool,
                op: &ExecPrimOp,
                mut cargs: Vec<Expr>,
                mut altys: Vec<LTy>,
            ) -> Result<(Expr, LTy), String> {
                match lower_prim_op(op) {
                    LoweredPrim::Identity => {
                        if cargs.len() != 1 || altys.len() != 1 {
                            return Err("surface type coercion requires one argument".to_string());
                        }
                        Ok((cargs.remove(0), altys.remove(0)))
                    }
                    LoweredPrim::Prim(mut cop) => {
                        // Rewrite `Option(T) == none` / `!= none` to `CaseE` inspecting constructor tag only,
                        // without dragging inner payload sensitivity into comparison outcome tags.
                        if matches!(cop, PrimOp::Eq | PrimOp::Ne) && cargs.len() == 2 {
                            let is_none_lit =
                                |e: &Expr| matches!(e, Expr::Lit(Literal::NoneLit(_)));
                            let pair = match (is_none_lit(&cargs[0]), is_none_lit(&cargs[1])) {
                                (false, true) | (true, true) => Some((0usize, 1usize)),
                                (true, false) => Some((1usize, 0usize)),
                                (false, false) => None,
                            };
                            if let Some((opt_idx, none_idx)) = pair
                                && matches!(
                                    &altys[opt_idx].ty,
                                    Ty::Option(inner) if !matches!(inner.as_ref(), Ty::Unit)
                                )
                            {
                                let is_eq = matches!(cop, PrimOp::Eq);
                                let opt_tags = altys[opt_idx].tags.clone();
                                let none_tags = altys[none_idx].tags.clone();
                                let opt_expr = std::mem::replace(
                                    &mut cargs[opt_idx],
                                    Expr::Lit(Literal::Unit),
                                );
                                let case_expr = Expr::CaseE {
                                    scrut: Box::new(opt_expr),
                                    arms: vec![
                                        CaseArm {
                                            ctor: "None".to_string(),
                                            binders: Vec::new(),
                                            body: Expr::Lit(Literal::Bool(is_eq)),
                                        },
                                        CaseArm {
                                            ctor: "Some".to_string(),
                                            binders: vec!["__opt_unused".to_string()],
                                            body: Expr::Lit(Literal::Bool(!is_eq)),
                                        },
                                    ],
                                };
                                let raw_lty = LTy::new(Ty::Bool, pc.union(&opt_tags));
                                let want_lty =
                                    LTy::new(Ty::Bool, pc.union(&opt_tags).union(&none_tags));
                                let coerced =
                                    coerce_core_expr(prog, case_expr, &raw_lty, &want_lty, pc);
                                return Ok((coerced, want_lty));
                            }
                        }

                        // Mask tagged columns and excess order tags before `TableProfile` / `TableProfileEx`
                        // so column summaries remain redactable `[REDACTED:...]` without tainting outer `Profile`.
                        let is_profile = matches!(cop, PrimOp::TableProfile)
                            || matches!(
                                &cop,
                                PrimOp::Ext(ext)
                                    if matches!(ext.as_ref(), ExtPrimOp::TableProfileEx { .. })
                            );
                        if is_profile
                            && cargs.len() == 1
                            && let Ty::Table(ref tt) = altys[0].ty
                        {
                            let t_tags = altys[0].tags.clone();
                            let base_row_tags = tt.row_tags.union(&t_tags).union(pc);
                            let masked_items: Vec<DeriveItem> = tt
                                .cols
                                .iter()
                                .filter(|c| !prog.col_full_tags(c).is_empty())
                                .map(|c| {
                                    let red_str = format!(
                                        "[REDACTED:{}]",
                                        prog.col_full_tags(c).elems().join(",")
                                    );
                                    DeriveItem::ColExpr {
                                        name: c.name.clone(),
                                        expr: Box::new(RowExpr::Lit(Literal::Text(red_str))),
                                    }
                                })
                                .collect();
                            let needs_order_clear = !tt.order_tags.is_subset(&base_row_tags);
                            if !masked_items.is_empty() || needs_order_clear {
                                let tbl_expr = cargs.remove(0);
                                let mut plan = Plan::SourceExpr(Box::new(tbl_expr));
                                if tt.summarized
                                    || tt.grouped_by.is_some()
                                    || tt.distinct_by.is_some()
                                    || tt.cols.iter().any(|c| c.agg_kind != AggKind::Raw)
                                {
                                    plan = Plan::Select {
                                        input: Box::new(plan),
                                        cols: tt.cols.iter().map(|c| c.name.clone()).collect(),
                                    };
                                }
                                if !masked_items.is_empty() {
                                    plan = Plan::Derive {
                                        input: Box::new(plan),
                                        items: masked_items,
                                    };
                                }
                                if needs_order_clear {
                                    plan = Plan::Shuffle {
                                        input: Box::new(plan),
                                        seed: Box::new(Expr::Lit(Literal::Int(BigInt::from(0u64)))),
                                    };
                                }
                                let masked_cols: Vec<ColSpec> = tt
                                    .cols
                                    .iter()
                                    .map(|c| {
                                        if !prog.col_full_tags(c).is_empty() {
                                            ColSpec {
                                                name: c.name.clone(),
                                                ty: ScalarTy::Text,
                                                tags: TagSet::empty(),
                                                bucketed: false,
                                                agg_kind: AggKind::Raw,
                                            }
                                        } else {
                                            ColSpec {
                                                agg_kind: AggKind::Raw,
                                                ..c.clone()
                                            }
                                        }
                                    })
                                    .collect();
                                let masked_tt = TableTy {
                                    cols: masked_cols,
                                    row_tags: base_row_tags,
                                    order_tags: if needs_order_clear {
                                        pc.clone()
                                    } else {
                                        tt.order_tags.union(&t_tags).union(pc)
                                    },
                                    grouped_by: None,
                                    summarized: false,
                                    distinct_by: None,
                                };
                                cargs.push(Expr::Rel(Box::new(plan)));
                                altys[0] = PlanTy::Table(masked_tt).to_lty(pc);
                            }
                            if let PrimOp::Ext(ref mut ext_box) = cop
                                && let ExtPrimOp::TableProfileEx { col_tags, .. } = ext_box.as_mut()
                            {
                                col_tags.clear();
                            }
                        }

                        // Align ListLit / ListAppend / MapLit element tags cleanly when needed.
                        if let PrimOp::ListLit(ref mut el_lty) = cop {
                            for al in &altys {
                                if let Some(u) = unify_core_lty(el_lty, al) {
                                    *el_lty = u;
                                }
                            }
                            cargs = cargs
                                .into_iter()
                                .zip(altys.iter())
                                .map(|(ca, al)| coerce_core_expr(prog, ca, al, el_lty, pc))
                                .collect();
                            altys = vec![el_lty.clone(); cargs.len()];
                        } else if matches!(cop, PrimOp::ListAppend) && cargs.len() == 2 {
                            if let Ty::List(ref el_lty) = altys[0].ty {
                                let item_ca =
                                    coerce_core_expr(prog, cargs.remove(1), &altys[1], el_lty, pc);
                                cargs.push(item_ca);
                                if !lty_subtype(&altys[1], el_lty) {
                                    altys[1] = el_lty.as_ref().clone();
                                }
                            }
                        } else if let PrimOp::MapLit {
                            ref mut key_lty,
                            ref mut val_lty,
                        } = cop
                        {
                            for (idx, al) in altys.iter().enumerate() {
                                if idx % 2 == 0 {
                                    if let Some(u) = unify_core_lty(key_lty, al) {
                                        *key_lty = u;
                                    }
                                } else if let Some(u) = unify_core_lty(val_lty, al) {
                                    *val_lty = u;
                                }
                            }
                            let mut new_args = Vec::with_capacity(cargs.len());
                            let mut new_ltys = Vec::with_capacity(altys.len());
                            for (idx, (ca, al)) in cargs.into_iter().zip(altys).enumerate() {
                                let target = if idx % 2 == 0 {
                                    key_lty.clone()
                                } else {
                                    val_lty.clone()
                                };
                                let aligned = coerce_core_expr(prog, ca, &al, &target, pc);
                                new_ltys.push(if lty_subtype(&al, &target) {
                                    al
                                } else {
                                    target
                                });
                                new_args.push(aligned);
                            }
                            cargs = new_args;
                            altys = new_ltys;
                        } else if let PrimOp::TableConcat(ref mut tt) = cop
                            && altys.len() == 1
                            && let Ty::List(ref el_lty) = altys[0].ty
                            && let Ty::Table(ref elem_tt) = el_lty.ty
                        {
                            *tt = elem_tt.clone();
                        }
                        let out_lty =
                            check_prim_op(prog, pc, &cop, &altys).map_err(|e| e.to_string())?;
                        Ok((
                            Expr::Prim {
                                op: cop,
                                args: cargs,
                            },
                            out_lty,
                        ))
                    }
                    LoweredPrim::Host(hop) => {
                        let out_lty = check_host_op(prog, pc, in_spec, &hop, &altys)
                            .or_else(|_| {
                                infer_host_op_lty_for_lowering(prog, pc, in_spec, &hop, &altys)
                            })
                            .map_err(|e| e.to_string())?;
                        Ok((
                            Expr::Host {
                                op: hop,
                                args: cargs,
                            },
                            out_lty,
                        ))
                    }
                }
            }
            let mut spine: Vec<(&ExecPrimOp, &[ExecExpr])> = Vec::new();
            let mut cur_op = op;
            let mut cur_args: &[ExecExpr] = args;
            let (mut acc_ex, mut acc_lty) = loop {
                if let Some((first, tail)) = cur_args.split_first()
                    && let ExecExpr::Prim {
                        op: next_op,
                        args: next_args,
                    } = first
                    && !matches!(next_op, ExecPrimOp::Core(PrimOp::StatsCorr { .. }))
                {
                    spine.push((cur_op, tail));
                    cur_op = next_op;
                    cur_args = next_args;
                } else {
                    let mut cargs = Vec::with_capacity(cur_args.len());
                    let mut altys = Vec::with_capacity(cur_args.len());
                    for a in cur_args {
                        let (ca, al) = lower_expr(ctx, env, jenv, pc, in_spec, a, loop_target)?;
                        cargs.push(ca);
                        altys.push(al);
                    }
                    break apply_prim(&ctx.prog_shell, pc, in_spec, cur_op, cargs, altys)?;
                }
            };
            for (frame_op, tail_args) in spine.into_iter().rev() {
                let mut cargs = Vec::with_capacity(1 + tail_args.len());
                let mut altys = Vec::with_capacity(1 + tail_args.len());
                cargs.push(acc_ex);
                altys.push(acc_lty);
                for a in tail_args {
                    let (ca, al) = lower_expr(ctx, env, jenv, pc, in_spec, a, loop_target)?;
                    cargs.push(ca);
                    altys.push(al);
                }
                (acc_ex, acc_lty) =
                    apply_prim(&ctx.prog_shell, pc, in_spec, frame_op, cargs, altys)?;
            }
            Ok((acc_ex, acc_lty))
        }
        ExecExpr::Rel(plan) => {
            let mut refs = Vec::new();
            collect_plan_outer_vars(plan, &mut refs);
            let prev_models = ctx.hoisted_row_models.clone();
            let prev_stats = ctx.hoisted_row_stat_tests.clone();
            let mut rel_env = env.to_vec();
            let mut bindings: Vec<(Ident, LTy, Expr)> = Vec::new();
            for name in refs {
                let Some(v_lty) = lookup_ty_env(env, &name).cloned() else {
                    continue;
                };
                let field_lty = LTy::new(Ty::Float, v_lty.tags.union(pc));
                match v_lty.ty {
                    Ty::LinearModel if !ctx.hoisted_row_models.contains_key(&name) => {
                        let slope_v = ctx.fresh("lm_slope");
                        let intercept_v = ctx.fresh("lm_intercept");
                        let r2_v = ctx.fresh("lm_r2");
                        for (idx, fname, bname) in [
                            (0u64, "slope", slope_v.clone()),
                            (1u64, "intercept", intercept_v.clone()),
                            (2u64, "r_squared", r2_v.clone()),
                        ] {
                            let op = PrimOp::Ext(Box::new(ExtPrimOp::RecordField {
                                type_name: "LinearModel".to_string(),
                                field_name: fname.to_string(),
                                field_idx: BigInt::from(idx),
                            }));
                            let bound = Expr::Prim {
                                op,
                                args: vec![Expr::Var(name.clone())],
                            };
                            rel_env.push((bname.clone(), field_lty.clone()));
                            bindings.push((bname, field_lty.clone(), bound));
                        }
                        ctx.hoisted_row_models
                            .insert(name, (slope_v, intercept_v, r2_v));
                    }
                    Ty::StatTest if !ctx.hoisted_row_stat_tests.contains_key(&name) => {
                        let stat_v = ctx.fresh("st_stat");
                        let pval_v = ctx.fresh("st_pval");
                        for (idx, fname, bname) in [
                            (0u64, "stat", stat_v.clone()),
                            (1u64, "p_value", pval_v.clone()),
                        ] {
                            let op = PrimOp::Ext(Box::new(ExtPrimOp::RecordField {
                                type_name: "StatTest".to_string(),
                                field_name: fname.to_string(),
                                field_idx: BigInt::from(idx),
                            }));
                            let bound = Expr::Prim {
                                op,
                                args: vec![Expr::Var(name.clone())],
                            };
                            rel_env.push((bname.clone(), field_lty.clone()));
                            bindings.push((bname, field_lty.clone(), bound));
                        }
                        ctx.hoisted_row_stat_tests.insert(name, (stat_v, pval_v));
                    }
                    _ => {}
                }
            }
            let res = (|| -> Result<(Expr, LTy), String> {
                let cplan = lower_plan(ctx, &rel_env, jenv, pc, in_spec, plan, loop_target)?;
                let p_ty =
                    check_plan(&prog, &rel_env, pc, in_spec, &cplan).map_err(|e| e.to_string())?;
                let mut out_ex = Expr::Rel(Box::new(cplan));
                for (bname, blty, bound) in bindings.into_iter().rev() {
                    out_ex = Expr::LetE {
                        name: bname,
                        lty: blty,
                        bound: Box::new(bound),
                        body: Box::new(out_ex),
                    };
                }
                Ok((out_ex, p_ty.to_lty(pc)))
            })();
            ctx.hoisted_row_models = prev_models;
            ctx.hoisted_row_stat_tests = prev_stats;
            res
        }
        ExecExpr::Host { op, args } => {
            let mut cargs = Vec::with_capacity(args.len());
            let mut altys = Vec::with_capacity(args.len());
            for (idx, a) in args.iter().enumerate() {
                if matches!(
                    op,
                    ExecHostOp::WritePrivate {
                        inner: HostOp::WriteXlsx
                    }
                ) && idx == 2
                    && let ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::MapLit { .. }),
                        args: kv_args,
                    } = a
                {
                    let mut texs = Vec::with_capacity(kv_args.len());
                    let mut tltys = Vec::with_capacity(kv_args.len());
                    for kve in kv_args {
                        let (ca, al) = lower_expr(ctx, env, jenv, pc, in_spec, kve, loop_target)?;
                        texs.push(ca);
                        tltys.push(al);
                    }
                    cargs.push(Expr::Tuple(texs));
                    altys.push(LTy::new(Ty::Tuple(tltys), pc.clone()));
                } else {
                    let (ca, al) = lower_expr(ctx, env, jenv, pc, in_spec, a, loop_target)?;
                    if matches!(
                        op,
                        ExecHostOp::WritePrivate {
                            inner: HostOp::WriteXlsx
                        }
                    ) && idx == 2
                        && matches!(al.ty, Ty::Map { .. })
                    {
                        cargs.push(Expr::Tuple(vec![ca]));
                        altys.push(LTy::new(Ty::Tuple(vec![al]), pc.clone()));
                    } else {
                        cargs.push(ca);
                        altys.push(al);
                    }
                }
            }
            if matches!(
                op,
                ExecHostOp::HttpsPostJson
                    | ExecHostOp::HttpsPutJson
                    | ExecHostOp::LocalHttpPostJson
                    | ExecHostOp::LocalHttpPutJson
                    | ExecHostOp::LocalSocketPostJson
                    | ExecHostOp::LocalSocketPutJson
            ) && cargs.len() == 4
                && !matches!(altys[2].ty, Ty::Text)
            {
                let encode_op = PrimOp::Ext(Box::new(ExtPrimOp::JsonEncode(None)));
                let encoded_lty =
                    check_prim_op(&prog, pc, &encode_op, std::slice::from_ref(&altys[2]))
                        .map_err(|e| e.to_string())?;
                let body_arg = std::mem::replace(&mut cargs[2], Expr::Lit(Literal::Unit));
                cargs[2] = Expr::Prim {
                    op: encode_op,
                    args: vec![body_arg],
                };
                altys[2] = encoded_lty;
            }
            let chop = lower_host_op(op, cargs.len());
            let out_lty = check_host_op(&prog, pc, in_spec, &chop, &altys)
                .or_else(|_| infer_host_op_lty_for_lowering(&prog, pc, in_spec, &chop, &altys))
                .map_err(|e| e.to_string())?;
            Ok((
                Expr::Host {
                    op: chop,
                    args: cargs,
                },
                out_lty,
            ))
        }
        ExecExpr::Assert { cond, message, .. } => {
            let (ccond, clty) = lower_expr(ctx, env, jenv, pc, in_spec, cond, loop_target)?;
            Ok((
                Expr::Prim {
                    op: PrimOp::AssertCond(message.clone()),
                    args: vec![ccond],
                },
                LTy::new(Ty::Unit, clty.tags.union(pc)),
            ))
        }
        ExecExpr::CheckPromise { ret_var, promise } => {
            lower_promise(ctx, env, jenv, pc, in_spec, ret_var, promise, loop_target)
        }
        ExecExpr::Stop { kind, detail, .. } => {
            let cdetail = detail
                .as_ref()
                .map(|d| {
                    lower_expr(ctx, env, jenv, pc, in_spec, d, loop_target)
                        .map(|(e, _)| Box::new(e))
                })
                .transpose()?;
            Ok((
                Expr::Stop {
                    kind: *kind,
                    detail: cdetail,
                },
                LTy::new(Ty::Unit, pc.clone()),
            ))
        }
        ExecExpr::Fail(e) => {
            let (ce, clty) = lower_expr(ctx, env, jenv, pc, in_spec, e, loop_target)?;
            // `Fail` requires message tags bounded by `pc`. If ValToText on a non-public error payload
            // carried extra tags, ensure message is sanitized under `pc`.
            let full_tags = prog.lty_full_tags(&clty);
            let final_msg = if full_tags.is_subset(pc) && clty.ty == Ty::Text {
                ce
            } else {
                Expr::LetE {
                    name: "__redacted_err".to_string(),
                    lty: clty,
                    bound: Box::new(ce),
                    body: Box::new(Expr::Lit(Literal::Text("<redacted>".to_string()))),
                }
            };
            if in_spec {
                Ok((
                    Expr::Fail(Box::new(final_msg)),
                    LTy::new(Ty::Unit, pc.clone()),
                ))
            } else {
                Ok((
                    Expr::Stop {
                        kind: crate::core::syntax::BugKind::UserStop,
                        detail: Some(Box::new(final_msg)),
                    },
                    LTy::new(Ty::Unit, pc.clone()),
                ))
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "loop lowering maintains state variables, exit continuation, and fixpoint join_pc"
)]
fn lower_for_loop(
    ctx: &mut LowerCtx,
    env: &[(Ident, LTy)],
    jenv: &HashMap<Ident, JoinTargetInfo>,
    pc: &TagSet,
    in_spec: bool,
    item_var: &str,
    iter_expr: &ExecExpr,
    state_vars: &[(Ident, LTy)],
    body: &ExecExpr,
    after: &ExecExpr,
    outer_loop_target: Option<&LoopTarget>,
) -> Result<(Expr, LTy), String> {
    let prog = ctx.prog_view();
    let iter_var = ctx.fresh("for_iter");
    let len_var = ctx.fresh("for_len");
    let idx_var = ctx.fresh("for_idx");
    let exit_lbl = ctx.fresh("for_exit");
    let loop_lbl = ctx.fresh("for_loop");

    let (citer, iter_lty) = lower_expr(ctx, env, jenv, pc, in_spec, iter_expr, outer_loop_target)?;
    let Ty::List(ref elem_lty_box) = iter_lty.ty else {
        return Err("`for` loop iterator must have List type".to_string());
    };
    let iter_list_lty = LTy::new(iter_lty.ty.clone(), iter_lty.tags.union(pc));
    let len_lty = LTy::new(Ty::Int, iter_list_lty.tags.clone());
    let elem_lty = elem_lty_box.as_ref().clone();

    let lowered_states: Vec<(Ident, LTy)> = state_vars
        .iter()
        .map(|(n, l)| {
            let mut ll = lower_lty(l);
            if let Some(env_l) = lookup_ty_env(env, n) {
                ll = unify_core_lty(&ll, env_l).unwrap_or_else(|| env_l.clone());
            }
            (n.clone(), ll)
        })
        .collect();

    let loop_target = LoopTarget {
        break_lbl: exit_lbl.clone(),
        continue_lbl: loop_lbl.clone(),
        idx_var: Some(idx_var.clone()),
    };

    let mut base_pc = pc.union(&iter_list_lty.tags);
    let mut state_map: Vec<(Ident, LTy)> = lowered_states.clone();
    // 3 iterations converge jump_pc and mutable state tags cleanly across nested if/continue/break.
    for _ in 0..3 {
        let loop_env = extend_ty_env(
            env,
            &[
                (iter_var.clone(), iter_list_lty.clone()),
                (len_var.clone(), len_lty.clone()),
            ],
        );
        let idx_lty = LTy::new(Ty::Int, base_pc.clone());
        let step_params: Vec<(Ident, LTy)> = std::iter::once((idx_var.clone(), idx_lty.clone()))
            .chain(
                state_map
                    .iter()
                    .map(|(n, l)| (n.clone(), l.add_tags(&base_pc))),
            )
            .collect();
        let body_env_with_params = extend_ty_env(&loop_env, &step_params);
        let mut item_env = body_env_with_params.clone();
        item_env.push((
            item_var.to_string(),
            elem_lty.add_tags(&base_pc).add_tags(&iter_list_lty.tags),
        ));
        let mut jacc = HashMap::new();
        let mut prelim_jenv = jenv.clone();
        prelim_jenv.insert(
            exit_lbl.clone(),
            JoinTargetInfo {
                params: step_params[1..].to_vec(),
                ret_lty: None,
            },
        );
        prelim_jenv.insert(
            loop_lbl.clone(),
            JoinTargetInfo {
                params: step_params.clone(),
                ret_lty: None,
            },
        );
        infer_quick_arg_ltys(
            ctx,
            &item_env,
            &prelim_jenv,
            &base_pc,
            in_spec,
            body,
            Some(&loop_target),
            &mut jacc,
        )?;
        let mut changed = false;
        for (jp, jargs) in jacc.values() {
            let next_pc = base_pc.union(jp);
            if next_pc != base_pc {
                base_pc = next_pc;
                changed = true;
            }
            let offset = usize::from(jargs.len() == state_map.len() + 1);
            for (slot, arg_l) in state_map.iter_mut().zip(jargs.iter().skip(offset)) {
                let merged =
                    unify_core_lty(&slot.1, arg_l).unwrap_or_else(|| slot.1.add_tags(&arg_l.tags));
                if merged != slot.1 {
                    slot.1 = merged;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    let final_exit_params: Vec<(Ident, LTy)> = state_map
        .iter()
        .map(|(n, l)| (n.clone(), l.add_tags(&base_pc)))
        .collect();
    let idx_lty = LTy::new(Ty::Int, base_pc.clone());
    let final_loop_params: Vec<(Ident, LTy)> = std::iter::once((idx_var.clone(), idx_lty.clone()))
        .chain(final_exit_params.iter().cloned())
        .collect();

    let outer_plus = extend_ty_env(
        env,
        &[
            (iter_var.clone(), iter_list_lty.clone()),
            (len_var.clone(), len_lty.clone()),
        ],
    );
    let after_env = extend_ty_env(&outer_plus, &final_exit_params);
    let (cafter, after_lty) = lower_expr(
        ctx,
        &after_env,
        jenv,
        &base_pc,
        in_spec,
        after,
        outer_loop_target,
    )?;
    let ret_lty = after_lty.add_tags(&base_pc);

    let mut inner_jenv = jenv.clone();
    inner_jenv.insert(
        exit_lbl.clone(),
        JoinTargetInfo {
            params: final_exit_params.clone(),
            ret_lty: Some(ret_lty.clone()),
        },
    );
    inner_jenv.insert(
        loop_lbl.clone(),
        JoinTargetInfo {
            params: final_loop_params.clone(),
            ret_lty: Some(ret_lty.clone()),
        },
    );

    let loop_rhs_env = extend_ty_env(&outer_plus, &final_loop_params);
    let item_bound_lty = elem_lty.add_tags(&iter_list_lty.tags).add_tags(&base_pc);
    let mut item_env = loop_rhs_env.clone();
    item_env.push((item_var.to_string(), item_bound_lty.clone()));

    let (raw_body, _) = lower_expr(
        ctx,
        &item_env,
        &inner_jenv,
        &base_pc,
        in_spec,
        body,
        Some(&loop_target),
    )?;
    let tail_rewritten_body =
        rewrite_loop_body_tail(ctx, raw_body, &loop_lbl, Some(&idx_var), &final_exit_params);

    let then_br = Expr::LetE {
        name: item_var.to_string(),
        lty: item_bound_lty,
        bound: Box::new(Expr::Prim {
            op: PrimOp::ListNth,
            args: vec![Expr::Var(iter_var.clone()), Expr::Var(idx_var.clone())],
        }),
        body: Box::new(tail_rewritten_body),
    };
    let else_args: Vec<Expr> = final_exit_params
        .iter()
        .map(|(n, _)| Expr::Var(n.clone()))
        .collect();
    let else_br = Expr::Jump {
        label: exit_lbl.clone(),
        args: else_args,
    };
    let cond_lt = Expr::Prim {
        op: PrimOp::Lt,
        args: vec![Expr::Var(idx_var.clone()), Expr::Var(len_var.clone())],
    };

    let init_loop_args: Vec<Expr> = std::iter::once(Expr::Lit(Literal::int(0i64)))
        .chain(final_exit_params.iter().map(|(n, expected_l)| {
            let cur_l = lookup_ty_env(&outer_plus, n)
                .map(|l| l.add_tags(pc))
                .unwrap_or_else(|| expected_l.clone());
            coerce_core_expr(&prog, Expr::Var(n.clone()), &cur_l, expected_l, pc)
        }))
        .collect();

    let loop_join = Expr::Join {
        label: loop_lbl.clone(),
        params: final_loop_params,
        rhs: Box::new(Expr::IfE {
            cond: Box::new(cond_lt),
            then_br: Box::new(then_br),
            else_br: Box::new(else_br),
        }),
        body: Box::new(Expr::Jump {
            label: loop_lbl,
            args: init_loop_args,
        }),
    };
    let exit_join = Expr::Join {
        label: exit_lbl,
        params: final_exit_params,
        rhs: Box::new(cafter),
        body: Box::new(loop_join),
    };
    let with_len = Expr::LetE {
        name: len_var,
        lty: len_lty,
        bound: Box::new(Expr::Prim {
            op: PrimOp::ListLen,
            args: vec![Expr::Var(iter_var.clone())],
        }),
        body: Box::new(exit_join),
    };
    let with_iter = Expr::LetE {
        name: iter_var,
        lty: iter_list_lty,
        bound: Box::new(citer),
        body: Box::new(with_len),
    };
    Ok((with_iter, ret_lty))
}

#[expect(
    clippy::too_many_arguments,
    reason = "while lowering preserves state variables, exit continuation, and fixpoint join_pc"
)]
fn lower_while_loop(
    ctx: &mut LowerCtx,
    env: &[(Ident, LTy)],
    jenv: &HashMap<Ident, JoinTargetInfo>,
    pc: &TagSet,
    in_spec: bool,
    cond: &ExecExpr,
    state_vars: &[(Ident, LTy)],
    body: &ExecExpr,
    after: &ExecExpr,
    outer_loop_target: Option<&LoopTarget>,
) -> Result<(Expr, LTy), String> {
    let prog = ctx.prog_view();
    let exit_lbl = ctx.fresh("while_exit");
    let loop_lbl = ctx.fresh("while_loop");

    let mut state_map: Vec<(Ident, LTy)> = state_vars
        .iter()
        .map(|(n, l)| {
            let mut ll = lower_lty(l);
            if let Some(env_l) = lookup_ty_env(env, n) {
                ll = unify_core_lty(&ll, env_l).unwrap_or_else(|| env_l.clone());
            }
            (n.clone(), ll)
        })
        .collect();

    let loop_target = LoopTarget {
        break_lbl: exit_lbl.clone(),
        continue_lbl: loop_lbl.clone(),
        idx_var: None,
    };

    let mut base_pc = pc.clone();
    for _ in 0..3 {
        let step_params: Vec<(Ident, LTy)> = state_map
            .iter()
            .map(|(n, l)| (n.clone(), l.add_tags(&base_pc)))
            .collect();
        let rhs_env = extend_ty_env(env, &step_params);
        let (_, cond_lty) = lower_expr(ctx, &rhs_env, jenv, &base_pc, in_spec, cond, None)?;
        let iter_pc = base_pc.union(&cond_lty.tags);
        let mut prelim_jenv = jenv.clone();
        prelim_jenv.insert(
            exit_lbl.clone(),
            JoinTargetInfo {
                params: step_params.clone(),
                ret_lty: None,
            },
        );
        prelim_jenv.insert(
            loop_lbl.clone(),
            JoinTargetInfo {
                params: step_params,
                ret_lty: None,
            },
        );
        let mut jacc = HashMap::new();
        infer_quick_arg_ltys(
            ctx,
            &rhs_env,
            &prelim_jenv,
            &iter_pc,
            in_spec,
            body,
            Some(&loop_target),
            &mut jacc,
        )?;
        let mut changed = false;
        if iter_pc != base_pc {
            base_pc = iter_pc;
            changed = true;
        }
        for (jp, jargs) in jacc.values() {
            let next_pc = base_pc.union(jp);
            if next_pc != base_pc {
                base_pc = next_pc;
                changed = true;
            }
            for (slot, arg_l) in state_map.iter_mut().zip(jargs.iter()) {
                let merged =
                    unify_core_lty(&slot.1, arg_l).unwrap_or_else(|| slot.1.add_tags(&arg_l.tags));
                if merged != slot.1 {
                    slot.1 = merged;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    let final_params: Vec<(Ident, LTy)> = state_map
        .iter()
        .map(|(n, l)| (n.clone(), l.add_tags(&base_pc)))
        .collect();
    let after_env = extend_ty_env(env, &final_params);
    let (cafter, after_lty) = lower_expr(
        ctx,
        &after_env,
        jenv,
        &base_pc,
        in_spec,
        after,
        outer_loop_target,
    )?;
    let ret_lty = after_lty.add_tags(&base_pc);

    let mut inner_jenv = jenv.clone();
    inner_jenv.insert(
        exit_lbl.clone(),
        JoinTargetInfo {
            params: final_params.clone(),
            ret_lty: Some(ret_lty.clone()),
        },
    );
    inner_jenv.insert(
        loop_lbl.clone(),
        JoinTargetInfo {
            params: final_params.clone(),
            ret_lty: Some(ret_lty.clone()),
        },
    );

    let rhs_env = extend_ty_env(env, &final_params);
    let (ccond, cond_lty) = lower_expr(ctx, &rhs_env, &inner_jenv, &base_pc, in_spec, cond, None)?;
    let iter_pc = base_pc.union(&cond_lty.tags);
    let (raw_body, _) = lower_expr(
        ctx,
        &rhs_env,
        &inner_jenv,
        &iter_pc,
        in_spec,
        body,
        Some(&loop_target),
    )?;
    let tail_rewritten_body = rewrite_loop_body_tail(ctx, raw_body, &loop_lbl, None, &final_params);

    let else_br = Expr::Jump {
        label: exit_lbl.clone(),
        args: final_params
            .iter()
            .map(|(n, _)| Expr::Var(n.clone()))
            .collect(),
    };
    let init_loop_args: Vec<Expr> = final_params
        .iter()
        .map(|(n, expected_l)| {
            let cur_l = lookup_ty_env(env, n)
                .map(|l| l.add_tags(pc))
                .unwrap_or_else(|| expected_l.clone());
            coerce_core_expr(&prog, Expr::Var(n.clone()), &cur_l, expected_l, pc)
        })
        .collect();

    let loop_rhs = if matches!(ccond, Expr::Lit(_) | Expr::Var(_)) {
        Expr::IfE {
            cond: Box::new(ccond),
            then_br: Box::new(tail_rewritten_body),
            else_br: Box::new(else_br),
        }
    } else {
        let cond_var = ctx.fresh("while_cond");
        Expr::LetE {
            name: cond_var.clone(),
            lty: cond_lty,
            bound: Box::new(ccond),
            body: Box::new(Expr::IfE {
                cond: Box::new(Expr::Var(cond_var)),
                then_br: Box::new(tail_rewritten_body),
                else_br: Box::new(else_br),
            }),
        }
    };
    let loop_join = Expr::Join {
        label: loop_lbl.clone(),
        params: final_params.clone(),
        rhs: Box::new(loop_rhs),
        body: Box::new(Expr::Jump {
            label: loop_lbl,
            args: init_loop_args,
        }),
    };
    let exit_join = Expr::Join {
        label: exit_lbl,
        params: final_params,
        rhs: Box::new(cafter),
        body: Box::new(loop_join),
    };
    Ok((exit_join, ret_lty))
}

fn lower_fun_kind(kind: crate::core::syntax::FunKind) -> FunKind {
    kind
}

pub(crate) fn exec_program_to_core(exec: &ExecProgram) -> Result<Program, String> {
    with_large_stack(|| exec_program_to_core_inner(exec))
}

fn exec_program_to_core_inner(exec: &ExecProgram) -> Result<Program, String> {
    let mut tags = exec.tags.clone();
    if let Some(p) = &exec.policy {
        let mut push_custom = |ts: &TagSet| {
            for t in ts.elems() {
                if !BUILT_IN_TAGS.contains(&t.as_str()) {
                    tags.push(t.clone());
                }
            }
        };
        push_custom(&p.allow_console);
        for (_, ts) in &p.allow_export {
            push_custom(ts);
        }
        for (_, ts) in &p.allow_https {
            push_custom(ts);
        }
        for (_, ts) in &p.allow_local_http {
            push_custom(ts);
        }
        for (_, ts) in p.allow_s3_list.iter().chain(&p.allow_s3_read) {
            push_custom(ts);
        }
        for (_, ts) in &p.allow_local_socket {
            push_custom(ts);
        }
        for rule in &p.allow_write {
            push_custom(&rule.tags);
        }
    }
    tags.retain(|t| !BUILT_IN_TAGS.contains(&t.as_str()));
    tags.sort();
    tags.dedup();

    let datas: Vec<DataDecl> = exec
        .datas
        .iter()
        .map(|d| DataDecl {
            name: d.name.clone(),
            ctors: d
                .ctors
                .iter()
                .map(|c| crate::core::syntax::CtorDecl {
                    name: c.name.clone(),
                    fields: c.fields.iter().map(lower_lty).collect(),
                })
                .collect(),
        })
        .collect();

    let schemas = exec
        .schemas
        .iter()
        .map(|s| crate::core::syntax::SchemaDecl {
            name: s.decl.name.clone(),
            schema: lower_table_ty(&s.decl.schema),
            keys: s.decl.keys.clone(),
        })
        .collect();

    let consts: Vec<ConstDecl> = exec
        .consts
        .iter()
        .map(|c| ConstDecl {
            name: c.name.clone(),
            lty: lower_lty(&c.lty),
            value: lower_literal(&c.value),
        })
        .collect();

    let prog_shell = Program {
        version: CoreVersion::V1_0,
        tags,
        policy: exec.policy.clone(),
        datas,
        schemas,
        consts,
        funs: Vec::new(),
        entry: exec.entry.clone(),
        metadata: exec.metadata.clone(),
    };

    let mut ctx = LowerCtx::new(prog_shell, exec.db_primary_keys.clone());
    for f in &exec.funs {
        let params: Vec<(Ident, LTy)> = f
            .params
            .iter()
            .map(|(n, l)| (n.clone(), lower_lty(l)))
            .collect();
        let ret = lower_lty(&f.ret);
        ctx.fun_sigs.insert(
            f.name.clone(),
            (params, f.pc.clone(), ret, f.kind.is_spec()),
        );
    }

    let mut funs = Vec::with_capacity(exec.funs.len());
    for f in &exec.funs {
        ctx.resolved_var_ltys.clear();
        collect_refined_var_ltys(
            &f.body,
            (!f.kind.is_spec()).then_some(&f.ret.ty),
            &ctx.fun_sigs,
            &mut ctx.resolved_var_ltys,
        );
        let params: Vec<(Ident, LTy)> = f
            .params
            .iter()
            .map(|(n, l)| (n.clone(), lower_lty(l)))
            .collect();
        let mut ret = lower_lty(&f.ret);
        let body_env: Vec<(Ident, LTy)> = params.iter().rev().cloned().collect();
        let (mut cbody, body_lty) = lower_expr(
            &mut ctx,
            &body_env,
            &HashMap::new(),
            &f.pc,
            f.kind.is_spec(),
            &f.body,
            None,
        )?;
        if f.kind.is_spec() {
            if body_lty.ty != Ty::Unit {
                cbody = Expr::LetE {
                    name: "__spec_discard".to_string(),
                    lty: body_lty.clone(),
                    bound: Box::new(cbody),
                    body: Box::new(Expr::Lit(Literal::Unit)),
                };
            }
            ret = LTy::new(Ty::Unit, body_lty.tags.union(&f.pc));
        } else if exec.entry.as_deref() == Some(f.name.as_str())
            && ret.ty == Ty::Unit
            && (body_lty.ty != Ty::Unit || !body_lty.tags.is_subset(&ret.tags))
        {
            cbody = Expr::LetE {
                name: "__entry_discard".to_string(),
                lty: body_lty,
                bound: Box::new(cbody),
                body: Box::new(Expr::Lit(Literal::Unit)),
            };
        } else if expr_ends_in_stop_or_fail(&cbody) {
            if let Some(wrapped) =
                rewrite_dead_stop_tail(&ctx.prog_shell, cbody.clone(), &ret, &f.pc)
            {
                cbody = wrapped;
            }
        } else if !lty_subtype(&body_lty, &ret) {
            cbody = coerce_core_expr(&ctx.prog_shell, cbody, &body_lty, &ret, &f.pc);
        }
        let fun_decl = FunDecl {
            name: f.name.clone(),
            kind: lower_fun_kind(f.kind),
            is_pure: f.is_pure,
            params,
            pc: f.pc.clone(),
            ret: ret.clone(),
            body: cbody,
        };
        if let Some(sig) = ctx.fun_sigs.get_mut(&f.name) {
            sig.2 = ret;
        }
        ctx.prog_shell.funs.push(fun_decl.clone());
        funs.push(fun_decl);
    }

    Ok(Program {
        version: CoreVersion::V1_0,
        tags: ctx.prog_shell.tags,
        policy: ctx.prog_shell.policy,
        datas: ctx.prog_shell.datas,
        schemas: ctx.prog_shell.schemas,
        consts: ctx.prog_shell.consts,
        funs,
        entry: ctx.prog_shell.entry,
        metadata: ctx.prog_shell.metadata,
    })
}
