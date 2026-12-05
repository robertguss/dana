//! Structural `Table(...)` type inference, boundary schema & constraint validation,
//! flow-sensitive sensitivity tag tracking, capability/policy verification, and
//! elaborated IR construction.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::base::suggest::nearest;
use crate::base::{DiagCode, Diagnostic, FileId, SourceMap, Span};
use crate::check::resolve::{ModuleOrigin, ResolvedProgram, check_tag_declared};
use crate::core::bigint::BigInt;
use crate::core::check::{
    check_ext_prim_op_map_list, ensure_option_scalar, numeric_core_of_scalar,
    quarantine_bad_row_table_ty,
};
use crate::core::syntax::*;
use crate::db::schema_lock::{LockedCol, SchemaLockFile};
use crate::formats::time::{
    MICROS_PER_DAY, MICROS_PER_HOUR, MICROS_PER_MINUTE, MICROS_PER_SECOND, parse_decimal_bigint,
    parse_iso_date, parse_iso_timestamp,
};
use crate::plan::pushdown::{exec_pipeline_child, exec_pipeline_nodes};
use crate::runtime::ir::*;
use crate::syntax::ast::{self, BinOp, CallArg, Expr, ExprKind, Stmt, StmtKind, TopItem, UnaryOp};

/// Checked and elaborated Dana program ready for final Core IR lowering & sanity verification.
#[derive(Clone, Debug)]
pub struct CheckedProgram {
    pub root_name: String,
    pub exec: ExecProgram,
    /// Metadata source spans for functions, schemas, and tests.
    pub spans: Vec<(Ident, String, Span)>,
    /// Non-fatal compiler warnings (e.g. unused CSV/JSONL/XLSX quarantine tables).
    pub warnings: Vec<Diagnostic>,
}

/// Check an already-resolved multi-module program.
///
/// # Errors
/// Returns one or more privacy-safe [`Diagnostic`]s on type, schema, privacy, policy, or
/// capability violations.
pub fn check_resolved(
    resolved: &ResolvedProgram,
    sm: &SourceMap,
) -> Result<CheckedProgram, Vec<Diagnostic>> {
    check_resolved_with_lock(resolved, sm, None)
}

/// Check an already-resolved multi-module program, optionally verifying all `ReadDB` and
/// `WriteTable` references offline against a [`SchemaLockFile`].
///
/// # Errors
/// Returns one or more privacy-safe [`Diagnostic`]s on type, schema, privacy, policy, or
/// capability violations.
pub fn check_resolved_with_lock(
    resolved: &ResolvedProgram,
    sm: &SourceMap,
    schema_lock: Option<&SchemaLockFile>,
) -> Result<CheckedProgram, Vec<Diagnostic>> {
    let mut checker = Checker::new(resolved, sm, schema_lock);
    checker.check_all()?;
    ensure_surface_grain(checker.finish(), sm)
}

fn ensure_surface_grain(
    checked: CheckedProgram,
    sm: &SourceMap,
) -> Result<CheckedProgram, Vec<Diagnostic>> {
    if let Ok(program) = checked.exec.try_to_core_program()
        && let Err(error) =
            crate::core::with_large_stack(|| crate::core::grain::check_program_grain(&program))
        && let Some(diagnostic) = grain_diagnostic(&error, &checked.spans, Some(sm))
    {
        return Err(vec![diagnostic]);
    }
    Ok(checked)
}

fn aggregate_span(
    sm: &SourceMap,
    function: Span,
    op: &AggOp,
    target: Option<&str>,
) -> Option<Span> {
    let op = match op {
        AggOp::Sum => "sum",
        AggOp::Mean => "mean",
        AggOp::Stddev => "stddev",
        AggOp::Variance => "variance",
        _ => return None,
    };
    let source = &sm.file(function.file)?.source;
    let fragment = source.get(function.start as usize..function.end as usize)?;
    let tokens = crate::syntax::lexer::lex(function.file, fragment)
        .ok()?
        .tokens;
    let spelling = |index: usize| {
        let token = tokens.get(index)?;
        fragment.get(token.span.start as usize..token.span.end as usize)
    };
    let candidates: Vec<_> = tokens
        .iter()
        .enumerate()
        .filter(|(i, _)| spelling(*i) == Some(op) && spelling(i + 1) == Some("("))
        .collect();
    let (_, token) = candidates
        .iter()
        .copied()
        .find(|(i, _)| {
            target.is_some_and(|name| {
                i.checked_sub(2).and_then(spelling) == Some(name) && spelling(i - 1) == Some(":")
                    || spelling(i + 2) == Some(".") && spelling(i + 3) == Some(name)
            })
        })
        .or_else(|| candidates.first().copied())?;
    Some(Span::new(
        function.file,
        function.start + token.span.start,
        function.start + token.span.end,
    ))
}

pub(crate) fn grain_diagnostic(
    error: &crate::core::check::CheckError,
    spans: &[(Ident, String, Span)],
    sm: Option<&SourceMap>,
) -> Option<Diagnostic> {
    use crate::core::check::CheckErrorKind;
    let hint = match error.kind {
        CheckErrorKind::GrainFanout => {
            "pre-aggregate before joining, use `count_distinct`, or deduplicate back to the origin key with `dedupe_by`"
        }
        CheckErrorKind::GrainMean => {
            "compute `sum(.numerator) / sum(.denominator)` or aggregate raw rows"
        }
        CheckErrorKind::Flow | CheckErrorKind::Untrusted | CheckErrorKind::Other => return None,
    };
    let mut diagnostic = Diagnostic::error(DiagCode::GrainError, &error.message).with_hint(hint);
    if let Some((_, _, span)) = spans
        .iter()
        .find(|(id, _, _)| Some(id) == error.function.as_ref())
    {
        let primary = sm.and_then(|sm| {
            let (op, target) = error.grain_site.as_ref()?;
            aggregate_span(sm, *span, op, target.as_deref())
        });
        diagnostic = diagnostic.with_span(primary.unwrap_or(*span));
    }
    Some(diagnostic)
}

/// Editor-only semantic facts. Ordinary checks do not collect these snapshots.
#[derive(Debug)]
pub(crate) struct ToolingObservations {
    file: FileId,
    collect_plans: bool,
    pub stages: HashMap<Span, ToolingStage>,
    pub plans: Vec<ToolingPlan>,
    pub suppression_fixes: HashMap<Span, u64>,
}

impl ToolingObservations {
    pub(crate) fn new(file: FileId, collect_plans: bool) -> Self {
        Self {
            file,
            collect_plans,
            stages: HashMap::new(),
            plans: Vec::new(),
            suppression_fixes: HashMap::new(),
        }
    }
}

#[derive(Debug)]
pub(crate) struct ToolingStage {
    pub verb: String,
    pub input: TableTy,
    pub input_tags: TagSet,
    pub output_tags: Option<TagSet>,
}

#[derive(Debug)]
pub(crate) struct ToolingPlan {
    pub plan: ExecPlan,
    pub scope: HashMap<Ident, LTy>,
    /// Source stage for each plan node in preorder, visiting the primary input first.
    pub stages: Vec<Option<Span>>,
    anchor: usize,
    pub extent: Span,
}

pub(crate) fn check_resolved_for_tooling(
    resolved: &ResolvedProgram,
    sm: &SourceMap,
    schema_lock: Option<&SchemaLockFile>,
    observations: &mut ToolingObservations,
) -> Result<CheckedProgram, Vec<Diagnostic>> {
    let mut checker = Checker::new(resolved, sm, schema_lock);
    checker.tooling = Some(observations);
    checker.check_all()?;
    ensure_surface_grain(checker.finish(), sm)
}

/// The root of a lowered plan is moved when it becomes a new stage's input, but the box
/// it owns on its primary input remains in place. Use that box's address as an identity
/// while combining plans from the same source expression, never as a pointer.
fn pipeline_anchor(plan: &ExecPlan) -> usize {
    match plan {
        ExecPlan::SourceExpr(expr) | ExecPlan::SourceDB { cap: expr, .. } => {
            std::ptr::from_ref(expr.as_ref()).addr()
        }
        _ => exec_pipeline_child(plan).map_or(0, |child| std::ptr::from_ref(child).addr()),
    }
}

/// Track lowering that emits multiple nodes for one surface stage, e.g. named projections.
/// A filter commuting through an immediate GroupBy transfers that stage to the new root.
fn append_tooling_stage(
    spine: &mut Vec<Option<Span>>,
    prev: Option<(usize, bool)>,
    output: &ExecPlan,
    stage: Span,
) -> bool {
    let mut added = 0;
    let mut current = output;
    loop {
        if let Some((anchor, was_group_by)) = prev
            && pipeline_anchor(current) == anchor
        {
            if was_group_by
                && matches!(output, ExecPlan::GroupBy { .. })
                && matches!(current, ExecPlan::Filter { .. })
                && added == 1
            {
                let group_stage = spine.pop().flatten();
                spine.extend([Some(stage), group_stage]);
            } else {
                spine.extend(std::iter::repeat_n(Some(stage), added));
            }
            return added != 0;
        }
        let Some(child) = exec_pipeline_child(current) else {
            if prev.is_none() {
                spine.extend(std::iter::repeat_n(Some(stage), added));
                return added != 0;
            }
            return false;
        };
        added += 1;
        current = child;
    }
}

/// Convenience helper: resolve and check a single in-memory parsed module.
///
/// # Errors
/// Returns diagnostics on resolution, type, privacy, or policy errors.
pub fn check_module(
    file_id: crate::base::FileId,
    module: ast::Module,
    policy: Option<Policy>,
    sm: &SourceMap,
) -> Result<CheckedProgram, Vec<Diagnostic>> {
    check_module_with_lock(file_id, module, policy, sm, None)
}

/// Convenience helper: resolve and check a single in-memory parsed module with an optional
/// offline [`SchemaLockFile`].
///
/// # Errors
/// Returns diagnostics on resolution, type, schema-lock drift, privacy, or policy errors.
pub fn check_module_with_lock(
    file_id: crate::base::FileId,
    module: ast::Module,
    policy: Option<Policy>,
    sm: &SourceMap,
    schema_lock: Option<&SchemaLockFile>,
) -> Result<CheckedProgram, Vec<Diagnostic>> {
    let resolved = crate::check::resolve::resolve_module(file_id, module, policy)?;
    check_resolved_with_lock(&resolved, sm, schema_lock)
}

#[derive(Clone, Debug)]
struct FnSig<'a> {
    name: Ident,
    params: Vec<(Ident, LTy)>,
    ret: Option<LTy>,
    is_pure: bool,
    module_idx: usize,
    ast_decl: &'a ast::FnDecl,
    row_params: Vec<Option<Ident>>,
    row_ret: Option<Ident>,
}

#[derive(Clone, Debug)]
struct VarBinding {
    lty: LTy,
    mutable: bool,
}

#[derive(Clone, Copy, Debug)]
enum LocalScopeKind {
    Normal,
    Spec,
}

#[derive(Clone, Debug, Default)]
struct FlowState {
    /// Union of sensitivity tags of all values returned via `return`, `or_return`, or `try`
    /// (including `pc` / guard sensitivity tags at each early-return site).
    ret_tags: TagSet,
    /// PC sensitivity raised by early returns (`return`, `or_return`, `try`) so statements
    /// after an enclosing `if`/`case`/loop inherit the guard/branch condition taint.
    ret_exit_pc: TagSet,
    /// PC sensitivity raised by `break` statements inside the innermost active loop.
    break_pc: TagSet,
    /// PC sensitivity raised by `continue` statements inside the innermost active loop.
    continue_pc: TagSet,
}

impl FlowState {
    fn merge_from(&mut self, other: &Self) {
        self.ret_tags = self.ret_tags.union(&other.ret_tags);
        self.ret_exit_pc = self.ret_exit_pc.union(&other.ret_exit_pc);
        self.break_pc = self.break_pc.union(&other.break_pc);
        self.continue_pc = self.continue_pc.union(&other.continue_pc);
    }
}

const MAX_LOOP_FIXPOINT_ITERS: usize = 64;

/// Internal sentinel type names for built-in record-like values represented via `Ty::Data(...)`.
const TY_UPSERT_STATS: &str = "__UpsertStats";
const TY_JSON_RESPONSE: &str = "__JsonResponse";
const TY_IN_MEMORY_FILES: &str = "__InMemoryFiles";
const TAG_FAKE_NET_DEFAULT: &str = "__fake_net_default";
const TY_TABLE_ROW_PREFIX: &str = "__TableRow$";
const TY_UNRESOLVED_LIST_ELEM: &str = "__UnresolvedElem";

#[must_use]
pub(crate) fn enum_ctor_layout_key(enum_name: &str, ctor_name: &str) -> String {
    format!("{enum_name}.{ctor_name}")
}

const TABLE_VERBS: &[&str] = &[
    "where",
    "select",
    "drop",
    "rename",
    "derive",
    "sort_by",
    "sort_desc",
    "distinct",
    "dedupe_by",
    "limit",
    "group_by",
    "summarize",
    "suppress_small_groups",
    "shuffle",
    "suppress_small_cells",
    "format_csv",
    "window",
    "fill_gaps",
    "pivot_wider",
    "unnest_split",
    "unnest_json_array",
    "pivot_longer",
    "crosstab",
    "union",
    "union_by_name",
    "cross_join",
    "redact",
    "pseudonymize",
    "join_one",
    "join_many_to_one",
    "asof_join",
    "join_many",
    "left_join_one",
    "left_join_many_to_one",
    "left_join_many",
    "full_join",
    "semi_join",
    "anti_join",
];

struct Checker<'a> {
    resolved: &'a ResolvedProgram,
    sm: &'a SourceMap,
    schema_lock: Option<&'a SchemaLockFile>,
    tooling: Option<&'a mut ToolingObservations>,
    diags: Vec<Diagnostic>,
    committed_diags: Vec<Diagnostic>,
    schemas: HashMap<Ident, CompiledSchema>,
    schema_order: Vec<Ident>,
    structs: HashMap<Ident, StructLayout>,
    enums: HashMap<Ident, DataDecl>,
    ctor_to_enum: HashMap<Ident, (Ident, usize)>,
    consts: HashMap<Ident, ConstDecl>,
    const_order: Vec<Ident>,
    fn_sigs: HashMap<Ident, FnSig<'a>>,
    fn_order: Vec<Ident>,
    row_instances: HashMap<(Ident, Vec<LTy>), Ident>,
    active_row_templates: HashSet<Ident>,
    checked_funs: HashMap<Ident, ExecFun>,
    in_progress_fns: HashSet<Ident>,
    table_row_schemas: HashMap<Ident, TableTy>,
    type_owners: HashMap<Ident, usize>,
    temp_counter: usize,
    spans: Vec<(Ident, String, Span)>,
    flow_stack: Vec<FlowState>,
    loop_state_stack: Vec<Vec<Ident>>,
    current_fn_declared_ret: Option<LTy>,
    current_mod_idx: usize,
    warnings: Vec<Diagnostic>,
}

impl<'a> Checker<'a> {
    fn new(
        resolved: &'a ResolvedProgram,
        sm: &'a SourceMap,
        schema_lock: Option<&'a SchemaLockFile>,
    ) -> Self {
        let mut structs = HashMap::new();
        structs.insert(
            TY_UPSERT_STATS.to_string(),
            StructLayout {
                name: TY_UPSERT_STATS.to_string(),
                field_names: vec![
                    "inserted".to_string(),
                    "updated".to_string(),
                    "unchanged".to_string(),
                ],
                field_ltys: vec![
                    LTy::public(Ty::Int),
                    LTy::public(Ty::Int),
                    LTy::public(Ty::Int),
                ],
            },
        );
        Self {
            resolved,
            sm,
            schema_lock,
            tooling: None,
            diags: Vec::new(),
            committed_diags: Vec::new(),
            schemas: HashMap::new(),
            schema_order: Vec::new(),
            structs,
            enums: HashMap::new(),
            ctor_to_enum: HashMap::new(),
            consts: HashMap::new(),
            const_order: Vec::new(),
            fn_sigs: HashMap::new(),
            fn_order: Vec::new(),
            row_instances: HashMap::new(),
            active_row_templates: HashSet::new(),
            checked_funs: HashMap::new(),
            in_progress_fns: HashSet::new(),
            table_row_schemas: HashMap::new(),
            type_owners: HashMap::new(),
            temp_counter: 0,
            spans: Vec::new(),
            flow_stack: Vec::new(),
            loop_state_stack: Vec::new(),
            current_fn_declared_ret: None,
            current_mod_idx: 0,
            warnings: Vec::new(),
        }
    }

    fn lowered_symbol_name(&self, mod_idx: usize, name: &str) -> Ident {
        if mod_idx == 0 {
            name.to_string()
        } else {
            format!(
                "{}__{name}",
                self.resolved.modules[mod_idx].full_name.replace('.', "__")
            )
        }
    }

    fn module_idx_for_use(&self, usage: &ast::UseDecl) -> Option<usize> {
        self.resolved
            .module_index
            .get(&crate::check::resolve::join_module_path(&usage.path))
            .copied()
    }

    fn scoped_namespace(&self, name: &str) -> Option<String> {
        let current = &self.resolved.modules[self.current_mod_idx];
        if current.full_name == name && !crate::check::resolve::STDLIB_MODULES.contains(&name) {
            return Some(name.to_owned());
        }
        current.module.header.uses.iter().find_map(|usage| {
            let full = crate::check::resolve::join_module_path(&usage.path);
            let matches = if let Some(alias) = &usage.alias {
                alias.name == name
            } else {
                full == name || usage.path.last().is_some_and(|last| last.name == name)
            };
            matches.then_some(full)
        })
    }

    fn namespace_function(&self, module: usize, name: &str) -> Option<FnSig<'a>> {
        let resolved = &self.resolved.modules[module];
        if module != self.current_mod_idx
            && !crate::check::resolve::is_value_exposed(resolved, name)
        {
            return None;
        }
        self.fn_sigs
            .get(&self.lowered_symbol_name(module, name))
            .filter(|sig| sig.module_idx == module)
            .cloned()
    }

    fn type_key(&self, module: usize, name: &str) -> Ident {
        if module == 0 {
            name.to_owned()
        } else {
            format!("{}${name}", self.resolved.modules[module].full_name)
        }
    }

    fn resolve_scoped_fn_name(&self, name: &str) -> Option<Ident> {
        let local = self.lowered_symbol_name(self.current_mod_idx, name);
        if self.fn_sigs.contains_key(&local) {
            return Some(local);
        }
        for u in &self.resolved.modules[self.current_mod_idx]
            .module
            .header
            .uses
        {
            if u.alias.is_some() {
                continue;
            }
            let Some(target_idx) = self.module_idx_for_use(u) else {
                continue;
            };
            if let Some(items) = &u.items
                && !items.iter().any(|i| i.name == name)
            {
                continue;
            }
            let target = &self.resolved.modules[target_idx];
            if !crate::check::resolve::is_value_exposed(target, name) {
                continue;
            }
            let key = self.lowered_symbol_name(target_idx, name);
            if self.fn_sigs.contains_key(&key) {
                return Some(key);
            }
        }
        None
    }

    fn resolve_scoped_const_name(&self, name: &str) -> Option<Ident> {
        let local = self.lowered_symbol_name(self.current_mod_idx, name);
        if self.consts.contains_key(&local) {
            return Some(local);
        }
        for u in &self.resolved.modules[self.current_mod_idx]
            .module
            .header
            .uses
        {
            if u.alias.is_some() {
                continue;
            }
            let Some(target_idx) = self.module_idx_for_use(u) else {
                continue;
            };
            if let Some(items) = &u.items
                && !items.iter().any(|i| i.name == name)
            {
                continue;
            }
            let target = &self.resolved.modules[target_idx];
            if !crate::check::resolve::is_value_exposed(target, name) {
                continue;
            }
            let key = self.lowered_symbol_name(target_idx, name);
            if self.consts.contains_key(&key) {
                return Some(key);
            }
        }
        None
    }

    fn scoped_type(&self, name: &str) -> Option<Ident> {
        if let Some((namespace, member)) = name.rsplit_once('.') {
            let namespace = self.scoped_namespace(namespace)?;
            let module = *self.resolved.module_index.get(&namespace)?;
            let key = self.type_key(module, member);
            return (self.type_owners.contains_key(&key)
                && (module == self.current_mod_idx
                    || crate::check::resolve::is_type_exposed(
                        &self.resolved.modules[module],
                        member,
                    )))
            .then_some(key);
        }
        let local = self.type_key(self.current_mod_idx, name);
        if self.type_owners.contains_key(&local) {
            return Some(local);
        }
        self.resolved.modules[self.current_mod_idx]
            .module
            .header
            .uses
            .iter()
            .find_map(|usage| {
                if usage.alias.is_some()
                    || usage
                        .items
                        .as_ref()
                        .is_some_and(|items| !items.iter().any(|item| item.name == name))
                {
                    return None;
                }
                let module = self.module_idx_for_use(usage)?;
                let key = self.type_key(module, name);
                (self.type_owners.contains_key(&key)
                    && crate::check::resolve::is_type_exposed(&self.resolved.modules[module], name))
                .then_some(key)
            })
    }

    fn visible_schema(&mut self, name: &str, span: Span) -> Option<CompiledSchema> {
        let schema = self
            .scoped_type(name)
            .and_then(|key| self.schemas.get(&key))
            .cloned();
        if schema.is_none() {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::SchemaError,
                    format!("unknown or private schema `{name}`"),
                )
                .with_span(span),
            );
        }
        schema
    }

    fn scoped_enum_ctor(&self, name: &str) -> Option<(Ident, usize)> {
        let local = self.type_key(self.current_mod_idx, name);
        if let Some(ctor) = self.ctor_to_enum.get(&local) {
            return Some(ctor.clone());
        }
        self.resolved.modules[self.current_mod_idx]
            .module
            .header
            .uses
            .iter()
            .find_map(|usage| {
                if usage.alias.is_some() {
                    return None;
                }
                let module = self.module_idx_for_use(usage)?;
                let (enum_name, idx) = self.ctor_to_enum.get(&self.type_key(module, name))?;
                let short = enum_name
                    .rsplit_once('$')
                    .map_or(enum_name.as_str(), |(_, short)| short);
                (usage.items.as_ref().is_none_or(|items| {
                    items
                        .iter()
                        .any(|item| item.name == short || item.name == name)
                }) && crate::check::resolve::is_type_ctors_exposed(
                    &self.resolved.modules[module],
                    short,
                ))
                .then(|| (enum_name.clone(), *idx))
            })
    }

    fn enum_fields_visible(&self, key: &str, ctor: &str) -> bool {
        let Some(&owner) = self.type_owners.get(key) else {
            return false;
        };
        if owner == self.current_mod_idx {
            return true;
        }
        let name = key.rsplit_once('$').map_or(key, |(_, name)| name);
        self.resolved.modules[self.current_mod_idx]
            .module
            .header
            .uses
            .iter()
            .any(|usage| {
                self.module_idx_for_use(usage) == Some(owner)
                    && usage.items.as_ref().is_none_or(|items| {
                        items
                            .iter()
                            .any(|item| item.name == name || item.name == ctor)
                    })
                    && crate::check::resolve::is_type_ctors_exposed(
                        &self.resolved.modules[owner],
                        name,
                    )
            })
    }

    fn validate_use_items(&mut self) {
        for rm in &self.resolved.modules {
            let mut namespaces = HashMap::new();
            for u in &rm.module.header.uses {
                if let Some(name) = u.alias.as_ref().or_else(|| u.path.last()) {
                    let full = crate::check::resolve::join_module_path(&u.path);
                    if let Some(previous) = namespaces.insert(&name.name, full.clone())
                        && previous != full
                    {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::ResolveError,
                                format!(
                                    "module namespace `{}` is already bound to `{previous}`",
                                    name.name
                                ),
                            )
                            .with_span(name.span),
                        );
                    }
                }
                let Some(items) = &u.items else {
                    continue;
                };
                let Some(target_idx) = self.module_idx_for_use(u) else {
                    continue;
                };
                let target = &self.resolved.modules[target_idx];
                for item in items {
                    let name = &item.name;
                    let is_value = target.module.items.iter().any(|top| match top {
                        TopItem::Fn(f) => f.name.name == *name,
                        TopItem::Const(c) => c.name.name == *name,
                        _ => false,
                    });
                    let is_type = target.module.items.iter().any(|top| match top {
                        TopItem::Schema(sc) => sc.name.name == *name,
                        TopItem::Struct(st) => st.name.name == *name,
                        TopItem::Enum(en) => en.name.name == *name,
                        _ => false,
                    });
                    let exposed = (is_value
                        && crate::check::resolve::is_value_exposed(target, name))
                        || (is_type && crate::check::resolve::is_type_exposed(target, name));
                    if !exposed {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::ResolveError,
                                format!(
                                    "`use {}` item `{name}` does not exist or is not exposed by module `{}`",
                                    crate::check::resolve::join_module_path(&u.path),
                                    target.full_name
                                ),
                            )
                            .with_span(item.span),
                        );
                    }
                }
            }
        }
    }

    fn record_flow_ret(&mut self, val_tags: &TagSet, ret_pc: &TagSet) {
        if let Some(f) = self.flow_stack.last_mut() {
            f.ret_tags = f.ret_tags.union(val_tags).union(ret_pc);
            f.ret_exit_pc = f.ret_exit_pc.union(ret_pc);
        }
    }

    fn record_flow_break(&mut self, jmp_pc: &TagSet) {
        if let Some(f) = self.flow_stack.last_mut() {
            f.break_pc = f.break_pc.union(jmp_pc);
        }
    }

    fn record_flow_continue(&mut self, jmp_pc: &TagSet) {
        if let Some(f) = self.flow_stack.last_mut() {
            f.continue_pc = f.continue_pc.union(jmp_pc);
        }
    }

    fn fresh(&mut self, prefix: &str) -> String {
        self.temp_counter += 1;
        format!("__{prefix}_{}", self.temp_counter)
    }

    fn check_all(&mut self) -> Result<(), Vec<Diagnostic>> {
        for (module, resolved) in self.resolved.modules.iter().enumerate() {
            for item in &resolved.module.items {
                let name = match item {
                    TopItem::Enum(e) => &e.name.name,
                    TopItem::Schema(s) => &s.name.name,
                    TopItem::Struct(s) => &s.name.name,
                    _ => continue,
                };
                self.type_owners.insert(self.type_key(module, name), module);
            }
        }
        for (mod_idx, rm) in self.resolved.modules.iter().enumerate() {
            self.current_mod_idx = mod_idx;
            for item in &rm.module.items {
                if let TopItem::Enum(e) = item {
                    self.register_enum(e);
                }
            }
        }
        for (mod_idx, rm) in self.resolved.modules.iter().enumerate() {
            self.current_mod_idx = mod_idx;
            for item in &rm.module.items {
                if let TopItem::Schema(s) = item {
                    self.register_schema_header(s);
                }
            }
        }
        for (mod_idx, rm) in self.resolved.modules.iter().enumerate() {
            self.current_mod_idx = mod_idx;
            for item in &rm.module.items {
                if let TopItem::Struct(s) = item {
                    self.register_struct(s);
                }
            }
        }
        // Compile schema `where` constraints now that all schemas/types are known.
        for (mod_idx, rm) in self.resolved.modules.iter().enumerate() {
            self.current_mod_idx = mod_idx;
            for item in &rm.module.items {
                if let TopItem::Schema(s) = item {
                    self.compile_schema_constraints(s);
                    self.validate_schema_keys_and_relations(s);
                }
            }
        }
        // 2. Register constants.
        for (mod_idx, rm) in self.resolved.modules.iter().enumerate() {
            self.current_mod_idx = mod_idx;
            for item in &rm.module.items {
                if let TopItem::Const(c) = item {
                    self.register_const(mod_idx, c);
                }
            }
        }
        // 3. Register function signatures (checking parameter policy ceilings).
        for (mod_idx, rm) in self.resolved.modules.iter().enumerate() {
            self.current_mod_idx = mod_idx;
            for item in &rm.module.items {
                if let TopItem::Fn(f) = item {
                    self.register_fn_sig(mod_idx, rm.origin, f);
                }
            }
        }
        self.current_mod_idx = 0;
        self.validate_use_items();
        if !self.diags.is_empty() {
            return Err(std::mem::take(&mut self.diags));
        }

        // 4. Type-check & elaborate all functions (inferring omitted return types on demand).
        let fn_names = self.fn_order.clone();
        for fname in fn_names {
            self.ensure_fn_checked(&fname);
        }

        // 5. Type-check & elaborate top-level `test` blocks from the root module.
        let mut test_idx = 0usize;
        for item in &self.resolved.root().module.items {
            if let TopItem::Test(t) = item {
                test_idx += 1;
                let t_name = format!("__test_{test_idx}_{}", sanitize_ident(&t.name));
                self.spans.push((t_name.clone(), t.name.clone(), t.span));
                self.check_test_decl(&t_name, t);
            }
        }

        self.committed_diags.extend(std::mem::take(&mut self.diags));
        if !self.committed_diags.is_empty() {
            return Err(std::mem::take(&mut self.committed_diags));
        }
        Ok(())
    }

    fn finish(mut self) -> CheckedProgram {
        let mut struct_layouts = self.display_layouts();
        let mut datas: Vec<DataDecl> = std::mem::take(&mut self.enums).into_values().collect();
        for (name, layout) in &self.structs {
            if !name.starts_with("__") || name == TY_UPSERT_STATS {
                datas.push(DataDecl {
                    name: name.clone(),
                    ctors: vec![CtorDecl {
                        name: name.clone(),
                        fields: layout.field_ltys.clone(),
                    }],
                });
            }
        }
        datas.push(DataDecl {
            name: TY_JSON_RESPONSE.to_string(),
            ctors: vec![CtorDecl {
                name: TY_JSON_RESPONSE.to_string(),
                fields: vec![LTy::public(Ty::Text)],
            }],
        });
        for (row_name, tt) in &self.table_row_schemas {
            datas.push(DataDecl {
                name: row_name.clone(),
                ctors: vec![CtorDecl {
                    name: "__TableRow".to_string(),
                    fields: tt
                        .cols
                        .iter()
                        .map(|c| LTy::new(c.ty.to_ty(), c.tags.clone()))
                        .collect(),
                }],
            });
        }
        datas.sort_by(|a, b| a.name.cmp(&b.name));

        let schemas: Vec<CompiledSchema> = self
            .schema_order
            .iter()
            .filter_map(|n| self.schemas.get(n).cloned())
            .collect();
        let consts: Vec<ConstDecl> = self
            .const_order
            .iter()
            .filter_map(|n| self.consts.get(n).cloned())
            .collect();

        let mut funs = Vec::with_capacity(self.checked_funs.len());
        for name in &self.fn_order {
            if let Some(f) = self.checked_funs.remove(name) {
                funs.push(f);
            }
        }
        // Append spec functions (`examples`, `test`) in deterministic order.
        let mut extra_funs: Vec<ExecFun> = std::mem::take(&mut self.checked_funs)
            .into_values()
            .collect();
        extra_funs.sort_by(|a, b| a.name.cmp(&b.name));
        funs.extend(extra_funs);

        let mut tags: Vec<String> = self.resolved.declared_tags.iter().cloned().collect();
        tags.sort();

        let entry = if funs.iter().any(|f| f.name == "main") {
            Some("main".to_string())
        } else {
            None
        };

        let mut metadata = CompilerMetadata::default();
        for (node_id, orig_name, sp) in &self.spans {
            metadata.entries.push(MetaEntry {
                node_id: node_id.clone(),
                orig_name: Some(orig_name.clone()),
                span: Some(self.sm.to_core_span(*sp)),
            });
        }

        let metrics = funs
            .iter()
            .filter_map(|fun| {
                let sig = self.fn_sigs.get(&fun.name)?.clone();
                let decl = sig.ast_decl;
                if !decl.is_metric {
                    return None;
                }
                self.current_mod_idx = sig.module_idx;
                let param_schemas = decl
                    .params
                    .iter()
                    .map(|param| self.param_schema(&param.ty).map(|schema| schema.decl.name))
                    .collect();
                let module = &self.resolved.modules[sig.module_idx];
                let line = self.sm.line_col(decl.span.file, decl.span.start).line;
                let mut doc: Vec<_> = module
                    .module
                    .comments
                    .iter()
                    .rev()
                    .filter(|comment| comment.span.end <= decl.span.start)
                    .zip((1..line).rev())
                    .take_while(|(comment, line)| {
                        comment.is_doc && !comment.is_inline && comment.line == *line
                    })
                    .map(|(comment, _)| comment.text.trim_start_matches('#').trim())
                    .collect();
                doc.reverse();
                let canonical = crate::syntax::fmt::format_metric(decl);
                Some(CompiledMetric {
                    name: decl.name.name.clone(),
                    function: fun.name.clone(),
                    module: module.full_name.clone(),
                    doc: doc.join("\n"),
                    params: fun.params.clone(),
                    param_schemas,
                    return_ty: fun.ret.clone(),
                    metric_sha256: crate::check::vendor::sha256_hex(canonical.as_bytes()),
                })
            })
            .collect();

        struct_layouts.extend(self.structs);

        CheckedProgram {
            root_name: self.resolved.root_name.clone(),
            exec: ExecProgram {
                version: CoreVersion::V1_0,
                tags,
                policy: self.resolved.policy.clone(),
                datas,
                struct_layouts,
                schemas,
                db_primary_keys: self
                    .schema_lock
                    .into_iter()
                    .flat_map(|lock| &lock.dbs)
                    .flat_map(|db| {
                        db.tables.iter().filter_map(|table| {
                            let key = table.primary_key()?;
                            Some(((db.name.clone(), table.name.clone()), key))
                        })
                    })
                    .collect(),
                consts,
                funs,
                metrics,
                entry,
                metadata,
            },
            spans: self.spans,
            warnings: self.warnings,
        }
    }

    // -----------------------------------------------------------------------
    // Tag & Policy Validation
    // -----------------------------------------------------------------------

    fn resolve_tags(&mut self, tags: &[ast::SpannedName]) -> TagSet {
        let mut out = Vec::with_capacity(tags.len());
        for t in tags {
            if let Some(d) = check_tag_declared(self.resolved, &t.name, t.span) {
                self.diags.push(d);
            } else {
                out.push(t.name.clone());
            }
        }
        TagSet::of_list(out)
    }

    fn check_capability_policy(&mut self, ty: &Ty, span: Span) {
        if let Err(err) =
            crate::core::check::check_cap_against_policy(self.resolved.policy.as_ref(), ty)
        {
            self.diags.push(
                Diagnostic::error(DiagCode::PrivacyError, err.message)
                    .with_primary(span, "capability exceeds `dana.policy` ceiling"),
            );
        }
    }

    // -----------------------------------------------------------------------
    // Type Expression Resolution
    // -----------------------------------------------------------------------

    fn resolve_type(&mut self, te: &ast::TypeExpr) -> Ty {
        let base = match &te.kind {
            ast::TypeKind::Tuple(elems) => {
                let ltys = elems
                    .iter()
                    .map(|e| LTy::public(self.resolve_type(e)))
                    .collect();
                Ty::Tuple(ltys)
            }
            ast::TypeKind::Named { name, args } => self.resolve_named_type(name, args, te.span),
            ast::TypeKind::Function { params, ret } => {
                let mut types = Vec::with_capacity(params.len());
                let mut pc = None;
                for arg in params {
                    match arg {
                        ast::TypeArg::Type(ty) => types.push(LTy::public(self.resolve_type(ty))),
                        ast::TypeArg::NamedType { ty, tags, .. } => {
                            types.push(self.resolve_lty(ty, tags));
                        }
                        ast::TypeArg::NamedTags { name, tags, .. }
                            if name.name == "pc" && pc.is_none() =>
                        {
                            pc = Some(self.resolve_tags(tags));
                        }
                        _ => self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`Fn` expects parameter types and an optional `pc: [tags]`",
                            )
                            .with_span(te.span),
                        ),
                    }
                }
                let pc = pc.unwrap_or_default();
                Ty::Fn {
                    params: types,
                    ret: Box::new(LTy::new(self.resolve_type(ret), pc.clone())),
                    pc,
                }
            }
        };
        if te.optional {
            Ty::Option(Box::new(base))
        } else {
            base
        }
    }

    fn resolve_lty(&mut self, ty: &ast::TypeExpr, tags: &[ast::SpannedName]) -> LTy {
        let tags = self.resolve_tags(tags);
        let ty = distribute_tags_into_container_ty(&self.resolve_type(ty), &tags);
        LTy::new(ty, tags)
    }

    fn resolve_named_type(
        &mut self,
        name: &ast::SpannedName,
        args: &[ast::TypeArg],
        span: Span,
    ) -> Ty {
        match name.name.as_str() {
            "Unit" => Ty::Unit,
            "Bool" => Ty::Bool,
            "Int" => Ty::Int,
            "Decimal" => Ty::Decimal,
            "Float" => Ty::Float,
            "Text" => Ty::Text,
            "Bytes" => Ty::Bytes,
            "Date" => Ty::Date,
            "Timestamp" => Ty::Timestamp,
            "Duration" => Ty::Duration,
            "LinearModel" => Ty::LinearModel,
            "StatTest" => Ty::StatTest,
            "Args" => Ty::Args,
            "Clock" => Ty::Clock,
            "ReadFiles" => Ty::ReadFiles,
            "Option" => {
                if let [ast::TypeArg::Type(inner)] = args {
                    Ty::Option(Box::new(self.resolve_type(inner)))
                } else {
                    self.diags.push(
                        Diagnostic::error(DiagCode::TypeError, "`Option` expects 1 type argument")
                            .with_span(span),
                    );
                    Ty::Unit
                }
            }
            "Result" => {
                if let [ast::TypeArg::Type(ok), ast::TypeArg::Type(err)] = args {
                    Ty::Result {
                        ok_ty: Box::new(self.resolve_type(ok)),
                        err_ty: Box::new(self.resolve_type(err)),
                    }
                } else {
                    self.diags.push(
                        Diagnostic::error(DiagCode::TypeError, "`Result` expects 2 type arguments")
                            .with_span(span),
                    );
                    Ty::Unit
                }
            }
            "List" => {
                if let [ast::TypeArg::Type(elem)] = args {
                    Ty::List(Box::new(LTy::public(self.resolve_type(elem))))
                } else {
                    self.diags.push(
                        Diagnostic::error(DiagCode::TypeError, "`List` expects 1 type argument")
                            .with_span(span),
                    );
                    Ty::Unit
                }
            }
            "Map" => {
                if let [ast::TypeArg::Type(k), ast::TypeArg::Type(v)] = args {
                    Ty::Map {
                        key: Box::new(LTy::public(self.resolve_type(k))),
                        val: Box::new(LTy::public(self.resolve_type(v))),
                    }
                } else {
                    self.diags.push(
                        Diagnostic::error(DiagCode::TypeError, "`Map` expects 2 type arguments")
                            .with_span(span),
                    );
                    Ty::Unit
                }
            }
            "Table" => self.resolve_table_type(args, span),
            "BadRow" => {
                if let [
                    ast::TypeArg::Type(ast::TypeExpr {
                        kind: ast::TypeKind::Named { name: sname, .. },
                        optional: false,
                        ..
                    }),
                ] = args
                    && let Some(cs) = self.visible_schema(&sname.name, sname.span)
                {
                    Ty::Table(quarantine_bad_row_table_ty(&cs.decl.schema))
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::SchemaError,
                            "`BadRow(Schema)` requires a declared schema name",
                        )
                        .with_span(span),
                    );
                    Ty::Unit
                }
            }
            "DynamicTable" => {
                Ty::DynamicTable(self.extract_container_allows_arg(args, "DynamicTable", span))
            }
            "Chart" => Ty::Chart(self.extract_container_allows_arg(args, "Chart", span)),
            "Report" => Ty::Report(self.extract_container_allows_arg(args, "Report", span)),
            "Profile" => Ty::Profile(self.extract_container_allows_arg(args, "Profile", span)),
            "Console" => {
                let allows = self.extract_allows_arg(args, span);
                self.reject_untrusted_input(&allows, "Console grants", span);
                Ty::Console(allows)
            }
            "WriteFiles" => {
                let root = match args.first() {
                    Some(ast::TypeArg::Text { value, .. }) => value.clone(),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::CapabilityError,
                                "`WriteFiles` requires a directory prefix string literal",
                            )
                            .with_span(span),
                        );
                        String::new()
                    }
                };
                let allows = self.extract_allows_arg(&args[1.min(args.len())..], span);
                Ty::WriteFiles { root, allows }
            }
            "ReadDB" => {
                let db = self.extract_cap_ident_arg(args.first(), "ReadDB", span);
                Ty::ReadDB(db)
            }
            "RawReadDB" => {
                let db = self.extract_cap_ident_arg(args.first(), "RawReadDB", span);
                let allows = self.extract_allows_arg(&args[1.min(args.len())..], span);
                if let Some(locked_db) = self.schema_lock.and_then(|l| l.find_db(&db)) {
                    let db_tags = TagSet::union_list(
                        locked_db
                            .tables
                            .iter()
                            .flat_map(|t| t.cols.iter().map(|c| &c.tags)),
                    );
                    if !db_tags.is_subset(&allows) {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::PrivacyError,
                                format!(
                                    "`RawReadDB({db})` accesses `schema.lock` database `{db}` with sensitivity tags; declare `RawReadDB({db}, allows: [{}])`",
                                    db_tags.elems().join(", ")
                                ),
                            )
                            .with_span(span),
                        );
                    }
                }
                Ty::RawReadDB(db)
            }
            "WriteTable" => {
                let db = self.extract_cap_ident_arg(args.first(), "WriteTable", span);
                let table_name = match args.get(1) {
                    Some(ast::TypeArg::Text { value, .. }) => value.clone(),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::CapabilityError,
                                "`WriteTable` requires `(DbName, \"table_name\", ...)`",
                            )
                            .with_span(span),
                        );
                        String::new()
                    }
                };
                let allows = self.extract_allows_arg(&args[2.min(args.len())..], span);
                let mut resolved_table = table_name;
                let mut dest_cols = Vec::new();
                if let Some(locked_db) = self.schema_lock.and_then(|l| l.find_db(&db)) {
                    match locked_db.resolve_table(&resolved_table) {
                        Ok(tbl) => {
                            resolved_table = tbl.name.clone();
                            dest_cols = tbl.cols.iter().map(LockedCol::to_col_spec).collect();
                        }
                        Err(err) => {
                            self.diags.push(
                                Diagnostic::error(DiagCode::SchemaError, err.to_string())
                                    .with_span(span),
                            );
                        }
                    }
                }
                Ty::WriteTable {
                    db,
                    table_name: resolved_table,
                    dest_cols,
                    dest_row_tags: TagSet::empty(),
                    allows,
                }
            }
            "HttpsAllow" => {
                let host = match args.first() {
                    Some(ast::TypeArg::Text { value, .. }) => value.clone(),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::CapabilityError,
                                "`HttpsAllow` requires a hostname string literal",
                            )
                            .with_span(span),
                        );
                        String::new()
                    }
                };
                let allows = self.extract_allows_arg(&args[1.min(args.len())..], span);
                Ty::HttpsAllow { host, allows }
            }
            "LocalHttpAllow" => {
                let target = match args.first() {
                    Some(ast::TypeArg::Text {
                        value, span: tspan, ..
                    }) => match crate::net::parse_loopback_authority(value) {
                        Ok(parsed) => LocalHttpTarget::Pinned(parsed.canonical_authority()),
                        Err(err) => {
                            self.diags.push(
                                Diagnostic::error(DiagCode::CapabilityError, err.message)
                                    .with_span(*tspan),
                            );
                            LocalHttpTarget::Pinned(String::new())
                        }
                    },
                    Some(ast::TypeArg::Type(ast::TypeExpr {
                        kind: ast::TypeKind::Named { name, args: targs },
                        optional: false,
                        ..
                    })) if targs.is_empty() => LocalHttpTarget::Named(name.name.clone()),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::CapabilityError,
                                "`LocalHttpAllow` requires a loopback `\"host:port\"` literal or bound service name (e.g. `LocalHttpAllow(\"127.0.0.1:8091\")` or `LocalHttpAllow(MoShop)`)",
                            )
                            .with_span(span),
                        );
                        LocalHttpTarget::Pinned(String::new())
                    }
                };
                let allows = self.extract_allows_arg(&args[1.min(args.len())..], span);
                Ty::LocalHttpAllow { target, allows }
            }
            "S3Allow" => {
                let literal = match args.first() {
                    Some(ast::TypeArg::Text { value, .. }) => Some(value.as_str()),
                    _ => None,
                };
                let target = self.s3_target(literal, span);
                let allows = self.extract_allows_arg(&args[1.min(args.len())..], span);
                Ty::S3Allow { target, allows }
            }
            "LocalSocketAllow" => {
                let target = match args.first() {
                    Some(ast::TypeArg::Text {
                        value, span: tspan, ..
                    }) => match crate::net::validate_local_socket_path(value) {
                        Ok(valid) => LocalSocketTarget::Pinned(valid),
                        Err(err) => {
                            self.diags.push(
                                Diagnostic::error(DiagCode::CapabilityError, err.message)
                                    .with_span(*tspan),
                            );
                            LocalSocketTarget::Pinned(String::new())
                        }
                    },
                    Some(ast::TypeArg::Type(ast::TypeExpr {
                        kind: ast::TypeKind::Named { name, args: targs },
                        optional: false,
                        ..
                    })) if targs.is_empty() => LocalSocketTarget::Named(name.name.clone()),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::CapabilityError,
                                "`LocalSocketAllow` requires a Unix socket path literal or bound service name (e.g. `LocalSocketAllow(\"/run/mo.sock\")` or `LocalSocketAllow(MoAdmin)`)",
                            )
                            .with_span(span),
                        );
                        LocalSocketTarget::Pinned(String::new())
                    }
                };
                let allows = self.extract_allows_arg(&args[1.min(args.len())..], span);
                Ty::LocalSocketAllow { target, allows }
            }
            "Secret" => {
                let sname = match args.first() {
                    Some(ast::TypeArg::Text { value, .. }) => value.clone(),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::CapabilityError,
                                "`Secret` requires a secret name string literal",
                            )
                            .with_span(span),
                        );
                        String::new()
                    }
                };
                Ty::Secret(sname)
            }
            "Declassify" => {
                let allows = self.extract_allows_arg(args, span);
                self.reject_untrusted_input(&allows, "Declassify grants", span);
                Ty::Declassify(allows)
            }
            other => self.scoped_type(other).map_or_else(
                || {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::ResolveError,
                            format!("unknown or private type `{other}`"),
                        )
                        .with_span(span),
                    );
                    Ty::Unit
                },
                Ty::Data,
            ),
        }
    }

    fn resolve_table_type(&mut self, args: &[ast::TypeArg], span: Span) -> Ty {
        // Case 1: `Table(SchemaName)` or `Table(BadRow(SchemaName))`
        if let [ast::TypeArg::Type(inner)] = args
            && !inner.optional
            && let ast::TypeKind::Named { name, args: iargs } = &inner.kind
        {
            if name.name == "BadRow" {
                return self.resolve_named_type(name, iargs, inner.span);
            }
            return self.visible_schema(&name.name, name.span).map_or_else(
                || Ty::Table(TableTy::default()),
                |schema| Ty::Table(schema.decl.schema),
            );
        }

        // Case 2: Structural `Table(col: Ty [tags], ...)`
        let mut cols = Vec::with_capacity(args.len());
        let mut seen = HashSet::new();
        for arg in args {
            match arg {
                ast::TypeArg::NamedType {
                    name,
                    ty,
                    tags,
                    span: aspan,
                } => {
                    if !seen.insert(name.name.clone()) {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::SchemaError,
                                format!(
                                    "duplicate column `{}` in structural `Table(...)`",
                                    name.name
                                ),
                            )
                            .with_span(name.span),
                        );
                    }
                    let resolved_ty = self.resolve_type(ty);
                    let Some(scalar_ty) = resolved_ty.to_scalar_ty() else {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!("column `{}` must have a scalar type", name.name),
                            )
                            .with_span(*aspan),
                        );
                        continue;
                    };
                    let col_tags = self.resolve_tags(tags);
                    cols.push(ColSpec {
                        name: name.name.clone(),
                        ty: scalar_ty,
                        tags: col_tags,
                        bucketed: false,
                        agg_kind: AggKind::Raw,
                    });
                }
                ast::TypeArg::RowRest { span: rspan, .. } => {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "a row tail must follow the required columns of a function parameter or return type",
                        )
                        .with_span(*rspan),
                    );
                }
                _ => {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "structural `Table(...)` requires `column: Type` entries or a single Schema name",
                        )
                        .with_span(span),
                    );
                }
            }
        }
        Ty::Table(TableTy {
            cols,
            row_tags: TagSet::empty(),
            order_tags: TagSet::empty(),
            grouped_by: None,
            summarized: false,
            distinct_by: None,
        })
    }

    fn s3_target(&mut self, literal: Option<&str>, span: Span) -> String {
        match literal {
            Some(target) if crate::net::s3::Scope::parse(target).is_ok() => target.to_owned(),
            _ => {
                self.diags.push(Diagnostic::error(DiagCode::CapabilityError,
                    "S3Allow requires a literal DNS bucket and clean slash-terminated prefix (bucket/prefix/)")
                    .with_span(span));
                String::new()
            }
        }
    }

    fn extract_allows_arg(&mut self, args: &[ast::TypeArg], span: Span) -> TagSet {
        for arg in args {
            match arg {
                ast::TypeArg::NamedTags { name, tags, .. } if name.name == "allows" => {
                    return self.resolve_tags(tags);
                }
                _ => {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::CapabilityError,
                            "expected `allows: [tag1, ...]` capability argument",
                        )
                        .with_span(span),
                    );
                }
            }
        }
        TagSet::empty()
    }

    fn extract_container_allows_arg(
        &mut self,
        args: &[ast::TypeArg],
        ty_name: &str,
        span: Span,
    ) -> TagSet {
        let mut allows = TagSet::empty();
        for arg in args {
            match arg {
                ast::TypeArg::NamedTags { name, tags, .. }
                    if name.name == "allows" || name.name == "allow" =>
                {
                    allows = allows.union(&self.resolve_tags(tags));
                }
                _ => {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!(
                                "`{ty_name}` only accepts optional `allows: [tag1, ...]` argument"
                            ),
                        )
                        .with_span(span),
                    );
                }
            }
        }
        allows
    }

    fn extract_cap_ident_arg(
        &mut self,
        arg: Option<&ast::TypeArg>,
        cap_name: &str,
        span: Span,
    ) -> Ident {
        match arg {
            Some(ast::TypeArg::Type(ast::TypeExpr {
                kind: ast::TypeKind::Named { name, args },
                optional: false,
                ..
            })) if args.is_empty() => name.name.clone(),
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::CapabilityError,
                        format!("`{cap_name}` requires a capitalized database name"),
                    )
                    .with_span(span),
                );
                String::new()
            }
        }
    }

    fn extract_fake_allows_list(&mut self, args: &[CallArg]) -> TagSet {
        let mut allows = TagSet::empty();
        if let Some(Expr {
            kind: ExprKind::List(items),
            ..
        }) = named_expr_arg(args, "allows")
        {
            let mut tags = Vec::new();
            for item in items {
                if let ExprKind::Ident(t) = &item.kind {
                    tags.push(t.clone());
                }
            }
            allows = TagSet::of_list(tags);
        }
        allows
    }

    fn format_assert_message(&self, prefix: &str, span: Span) -> String {
        let lc = self.sm.line_col(span.file, span.start);
        let snippet = self
            .sm
            .file(span.file)
            .and_then(|sf| sf.source.get(span.start as usize..span.end as usize))
            .map(|raw| {
                let collapsed: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
                if collapsed.chars().count() > 96 {
                    let mut trunc: String = collapsed.chars().take(93).collect();
                    trunc.push_str("...");
                    trunc
                } else {
                    collapsed
                }
            })
            .unwrap_or_default();
        if lc.line == 0 {
            prefix.to_string()
        } else if snippet.is_empty() {
            format!("{prefix} at line {}", lc.line)
        } else {
            format!("{prefix} at line {}: {snippet}", lc.line)
        }
    }

    fn extract_fake_net_args(
        &mut self,
        args: &[CallArg],
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, TagSet) {
        let resp_expr = named_expr_arg(args, "responses").or_else(|| match args.get(1) {
            Some(CallArg::Positional(e)) => Some(e),
            _ => None,
        });
        let resp_ex = if let Some(re) = resp_expr {
            let (ex, _) = self.check_expr(re, env, None, pc, scope, ret_ctx);
            ex
        } else {
            ExecExpr::Lit(Literal::Unit)
        };
        let allows = if named_expr_arg(args, "allows").is_some() {
            self.extract_fake_allows_list(args)
        } else {
            TagSet::singleton(TAG_FAKE_NET_DEFAULT.to_string())
        };
        (resp_ex, allows)
    }

    fn collect_json_encodable_tags(
        &mut self,
        lty: &LTy,
        span: Span,
        context: &str,
        depth: usize,
    ) -> Result<(TagSet, Option<Vec<Ident>>), ()> {
        const MAX_JSON_TYPE_DEPTH: usize = 64;
        if depth > MAX_JSON_TYPE_DEPTH {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!(
                        "{context} exceeded maximum JSON type nesting depth ({MAX_JSON_TYPE_DEPTH})"
                    ),
                )
                .with_span(span),
            );
            return Err(());
        }
        let own = lty.effective_tags();
        match &lty.ty {
            Ty::Unit
            | Ty::Bool
            | Ty::Int
            | Ty::Decimal
            | Ty::Float
            | Ty::Text
            | Ty::Bytes
            | Ty::Date
            | Ty::Timestamp
            | Ty::Duration => Ok((own, None)),
            Ty::Option(inner) => {
                let sub = LTy::new(inner.as_ref().clone(), lty.tags.clone());
                let (sub_tags, _) =
                    self.collect_json_encodable_tags(&sub, span, context, depth + 1)?;
                Ok((own.union(&sub_tags), None))
            }
            Ty::List(elem) => {
                let (sub_tags, _) =
                    self.collect_json_encodable_tags(elem, span, context, depth + 1)?;
                Ok((own.union(&sub_tags), None))
            }
            Ty::Map { key, val } => {
                if key.ty != Ty::Text {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!(
                                "{context} requires `Map(Text, ...)` keys, found `{:?}`",
                                key.ty
                            ),
                        )
                        .with_span(span),
                    );
                    return Err(());
                }
                let (val_tags, _) =
                    self.collect_json_encodable_tags(val, span, context, depth + 1)?;
                Ok((own.union(&key.effective_tags()).union(&val_tags), None))
            }
            Ty::Table(tt) => {
                let mut combined = own.union(&tt.row_tags).union(&tt.order_tags);
                for c in &tt.cols {
                    combined = combined.union(&c.tags);
                }
                Ok((combined, None))
            }
            Ty::Data(name) if name == TY_UNRESOLVED_LIST_ELEM => Ok((own, None)),
            Ty::Data(name) => {
                if let Some(tt) = self.table_row_schemas.get(name).cloned() {
                    if depth == 0 {
                        let mut combined = own.union(&tt.row_tags).union(&tt.order_tags);
                        for c in &tt.cols {
                            combined = combined.union(&c.tags);
                        }
                        let cols = tt.cols.iter().map(|c| c.name.clone()).collect();
                        return Ok((combined, Some(cols)));
                    }
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!(
                                "{context} cannot JSON-encode a nested table row `{name}`; pass the row directly or pack rows into a `Table` or `struct`"
                            ),
                        )
                        .with_span(span),
                    );
                    return Err(());
                }
                if let Some(layout) = self.structs.get(name).cloned() {
                    let mut combined = own;
                    for flty in &layout.field_ltys {
                        let (ftags, _) =
                            self.collect_json_encodable_tags(flty, span, context, depth + 1)?;
                        combined = combined.union(&ftags);
                    }
                    return Ok((combined, None));
                }
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!(
                            "{context} cannot JSON-encode type `{name}` (supported: scalars, `Option`, `List`, `Map(Text, V)`, `Table`, `struct`, and table rows)"
                        ),
                    )
                    .with_span(span),
                );
                Err(())
            }
            other => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!(
                            "{context} cannot JSON-encode value of type `{other:?}` (supported: scalars, `Option`, `List`, `Map(Text, V)`, `Table`, `struct`, and table rows)"
                        ),
                    )
                    .with_span(span),
                );
                Err(())
            }
        }
    }

    fn reject_untrusted_input(&mut self, tags: &TagSet, position: &str, span: Span) {
        if tags.contains("untrusted") {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::PrivacyError,
                    format!("[untrusted] values cannot be used as {position}"),
                )
                .with_span(span),
            );
        }
    }

    fn reject_untrusted_csv(
        &mut self,
        table: &TableTy,
        tags: &TagSet,
        sanitized: bool,
        span: Span,
    ) {
        if !sanitized && crate::core::syntax::untrusted_text_columns(table, tags) {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::PrivacyError,
                    "CSV output contains [untrusted] text",
                )
                .with_span(span)
                .with_hint("pass sanitize_formulas: true"),
            );
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "shared privacy/type check across HttpsAllow, LocalHttpAllow, and LocalSocketAllow"
    )]
    fn check_http_json_call(
        &mut self,
        cap_label: &str,
        target_word: &str,
        rex: ExecExpr,
        cap_tags: &TagSet,
        allows: &TagSet,
        method: &str,
        op: ExecHostOp,
        args: &[CallArg],
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
        span: Span,
    ) -> (ExecExpr, LTy) {
        let Some(CallArg::Positional(url_e)) = args.first() else {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!("`{cap_label}.{method}` requires a {target_word} argument"),
                )
                .with_span(span),
            );
            return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
        };
        let (uex, ulty) = self.check_expr(url_e, env, Some(&Ty::Text), pc, scope, ret_ctx);
        let url_tags = self.whole_value_tags(&ulty).union(pc);
        self.reject_untrusted_input(&url_tags, target_word, url_e.span);
        if !url_tags.is_subset(allows) {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::PrivacyError,
                    format!(
                        "cannot send {target_word} tagged {:?} to `{cap_label}` (allows: {:?})",
                        url_tags.elems(),
                        allows.elems()
                    ),
                )
                .with_span(url_e.span),
            );
        }

        let (body_ex, body_eff) = if matches!(method, "get_json" | "delete_json") {
            (None, TagSet::empty())
        } else {
            let body_e = match (args.get(1), named_expr_arg(args, "body")) {
                (Some(CallArg::Positional(e)), None) => Some(e),
                (None | Some(CallArg::Named { .. }), Some(e)) => Some(e),
                (Some(CallArg::Positional(_)), Some(ne)) => {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("duplicate `body:` argument in `{cap_label}.{method}`"),
                        )
                        .with_span(ne.span),
                    );
                    None
                }
                _ => None,
            };
            let Some(be) = body_e else {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!(
                            "`{cap_label}.{method}` requires a `body` (`Text`, `Table`, `struct`, `Map`, or scalar) argument"
                        ),
                    )
                    .with_span(span),
                );
                return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
            };
            let (bex, blty) = self.check_expr(be, env, None, pc, scope, ret_ctx);
            let b_outer = blty.effective_tags();
            let (body_tags, encoded_body) = match &blty.ty {
                Ty::Text => (blty.effective_tags().union(pc), bex),
                Ty::Table(tt) => {
                    let mut combined = blty.effective_tags().union(pc);
                    combined = combined.union(&tt.row_tags).union(&tt.order_tags);
                    for c in &tt.cols {
                        combined = combined.union(&c.tags);
                    }
                    (combined, bex)
                }
                _ => {
                    let ctx_msg = format!("`{cap_label}.{method}` body");
                    match self.collect_json_encodable_tags(&blty, be.span, &ctx_msg, 0) {
                        Ok((tags, row_fields)) => (
                            tags.union(pc),
                            ExecExpr::Prim {
                                op: ExecPrimOp::JsonEncode { row_fields },
                                args: vec![bex],
                            },
                        ),
                        Err(()) => (TagSet::empty(), ExecExpr::Lit(Literal::Text(String::new()))),
                    }
                }
            };
            if !body_tags.is_subset(allows) {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::PrivacyError,
                        format!(
                            "cannot send body tagged {:?} via `{method}` to `{cap_label}` (allows: {:?})",
                            body_tags.elems(),
                            allows.elems()
                        ),
                    )
                    .with_span(be.span),
                );
            }
            (Some(encoded_body), b_outer)
        };

        let (hdr_ex, hdr_non_secret) = if let Some(he) = named_expr_arg(args, "headers") {
            let (hex, hlty) = self.check_expr(he, env, None, pc, scope, ret_ctx);
            let non_secret = self.whole_value_tags(&hlty).remove("secret");
            self.reject_untrusted_input(&non_secret, "HTTP headers", he.span);
            if !non_secret.is_subset(allows) {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::PrivacyError,
                        format!(
                            "cannot send headers tagged {:?} to `{cap_label}` (allows: {:?})",
                            non_secret.elems(),
                            allows.elems()
                        ),
                    )
                    .with_span(he.span),
                );
            }
            (hex, non_secret)
        } else {
            (ExecExpr::Lit(Literal::Unit), TagSet::empty())
        };

        let eff = url_tags
            .union(&hdr_non_secret)
            .union(cap_tags)
            .union(pc)
            .union(&body_eff);
        let res_ty = Ty::Result {
            ok_ty: Box::new(Ty::Data(TY_JSON_RESPONSE.to_string())),
            err_ty: Box::new(Ty::Text),
        };
        let op_args = if let Some(bex) = body_ex {
            vec![rex, uex, bex, hdr_ex]
        } else {
            vec![rex, uex, hdr_ex]
        };
        (ExecExpr::Host { op, args: op_args }, LTy::new(res_ty, eff))
    }

    // -----------------------------------------------------------------------
    // Declaration Registration
    // -----------------------------------------------------------------------

    fn register_enum(&mut self, e: &ast::EnumDecl) {
        let data_name = self.type_key(self.current_mod_idx, &e.name.name);
        let mut ctors = Vec::with_capacity(e.variants.len());
        for (idx, v) in e.variants.iter().enumerate() {
            let mut fields = Vec::with_capacity(v.fields.len());
            for vf in &v.fields {
                match vf {
                    ast::VariantField::Positional { ty, .. } => {
                        fields.push(LTy::public(self.resolve_type(ty)));
                    }
                    ast::VariantField::Named { ty, tags, .. } => {
                        let ts = self.resolve_tags(tags);
                        let base_ty = self.resolve_type(ty);
                        let rty = distribute_tags_into_container_ty(&base_ty, &ts);
                        fields.push(LTy::new(rty, ts));
                    }
                }
            }
            self.ctor_to_enum.insert(
                self.type_key(self.current_mod_idx, &v.name.name),
                (data_name.clone(), idx),
            );
            ctors.push(CtorDecl {
                name: v.name.name.clone(),
                fields,
            });
        }
        self.enums.insert(
            data_name.clone(),
            DataDecl {
                name: data_name,
                ctors,
            },
        );
    }

    fn register_schema_header(&mut self, s: &ast::SchemaDecl) {
        let row_tags = self.resolve_tags(&s.tags);
        let mut cols = Vec::with_capacity(s.fields.len());
        let mut source_names = Vec::with_capacity(s.fields.len());
        let mut seen = HashSet::new();
        let mut seen_sources = HashSet::new();
        for f in &s.fields {
            if !seen.insert(f.name.name.clone()) {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::SchemaError,
                        format!(
                            "duplicate column `{}` in schema `{}`",
                            f.name.name, s.name.name
                        ),
                    )
                    .with_span(f.name.span),
                );
            }
            let source = f.source_name.as_deref().unwrap_or(&f.name.name);
            if source.is_empty() {
                self.diags.push(
                    Diagnostic::error(DiagCode::SchemaError, "empty source header")
                        .with_span(f.span),
                );
            } else if !seen_sources.insert(source) {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::SchemaError,
                        format!(
                            "duplicate source header {source:?} in schema `{}`",
                            s.name.name
                        ),
                    )
                    .with_span(f.span),
                );
            }
            let rty = self.resolve_type(&f.ty);
            let Some(scalar_ty) = rty.to_scalar_ty() else {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::SchemaError,
                        format!(
                            "schema column `{}.{}` must have a scalar type",
                            s.name.name, f.name.name
                        ),
                    )
                    .with_span(f.ty.span),
                );
                continue;
            };
            let tags = self.resolve_tags(&f.tags);
            source_names.push(f.source_name.clone());
            cols.push(ColSpec {
                name: f.name.name.clone(),
                ty: scalar_ty,
                tags,
                bucketed: false,
                agg_kind: AggKind::Raw,
            });
        }
        if cols.is_empty() {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::SchemaError,
                    format!("schema `{}` must declare at least one column", s.name.name),
                )
                .with_span(s.span),
            );
        }
        let key = self.type_key(self.current_mod_idx, &s.name.name);
        let decl = SchemaDecl {
            name: key.clone(),
            keys: s
                .keys
                .iter()
                .map(|key| key.cols.iter().map(|c| c.name.clone()).collect())
                .collect(),
            schema: TableTy {
                cols,
                row_tags,
                order_tags: TagSet::empty(),
                grouped_by: None,
                summarized: false,
                distinct_by: None,
            },
        };
        self.spans.push((key.clone(), s.name.name.clone(), s.span));
        self.schema_order.push(key.clone());
        self.schemas.insert(
            key,
            CompiledSchema {
                decl,
                source_names,
                constraints: vec![None; s.fields.len()],
            },
        );
    }

    fn validate_schema_keys_and_relations(&mut self, s: &ast::SchemaDecl) {
        let key = self.type_key(self.current_mod_idx, &s.name.name);
        let Some(existing) = self.schemas.get(&key).cloned() else {
            return;
        };
        let mut seen_key_cols = std::collections::HashSet::new();
        for key in &s.keys {
            let mut names = HashSet::new();
            for col in &key.cols {
                if !names.insert(&col.name) {
                    self.diags.push(
                        Diagnostic::error(DiagCode::SchemaError, "duplicate column in schema key")
                            .with_span(col.span),
                    );
                }
                if !existing.decl.schema.cols.iter().any(|c| c.name == col.name) {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::SchemaError,
                            format!(
                                "schema `{}` key references unknown column `.{}`",
                                s.name.name, col.name
                            ),
                        )
                        .with_span(col.span),
                    );
                } else {
                    seen_key_cols.insert(col.name.clone());
                }
            }
        }
        for rel in &s.relations {
            let Some(target) = self.visible_schema(&rel.target_schema.name, rel.target_schema.span)
            else {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::SchemaError,
                        format!(
                            "schema `{}` relation `{}` references unknown schema `{}`",
                            s.name.name, rel.name.name, rel.target_schema.name
                        ),
                    )
                    .with_span(rel.target_schema.span),
                );
                continue;
            };
            let check_schema = match rel.kind {
                ast::SchemaRelKind::HasMany => (&target.decl.schema, &rel.target_schema.name),
                ast::SchemaRelKind::BelongsTo => (&existing.decl.schema, &s.name.name),
            };
            if !check_schema
                .0
                .cols
                .iter()
                .any(|c| c.name == rel.on_col.name)
            {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::SchemaError,
                        format!(
                            "relation `{}` references unknown column `.{}` on schema `{}`",
                            rel.name.name, rel.on_col.name, check_schema.1
                        ),
                    )
                    .with_span(rel.on_col.span),
                );
            }
        }
        let _ = seen_key_cols;
    }

    fn compile_schema_constraints(&mut self, s: &ast::SchemaDecl) {
        let key = self.type_key(self.current_mod_idx, &s.name.name);
        let Some(existing) = self.schemas.get(&key).cloned() else {
            return;
        };
        let mut compiled = Vec::with_capacity(s.fields.len());
        let empty_env = HashMap::new();
        for (idx, f) in s.fields.iter().enumerate() {
            if let Some(cond) = &f.constraint {
                let col_spec = existing.decl.schema.cols.get(idx).cloned();
                let Some(cs) = col_spec else {
                    compiled.push(None);
                    continue;
                };
                // Constraints check the non-null inner value when the column is `T?`.
                let inner_ty = match &cs.ty {
                    ScalarTy::Option(inner) => inner.as_ref().clone(),
                    other => other.clone(),
                };
                let self_cols = vec![ColSpec {
                    name: "__self".to_string(),
                    ty: inner_ty,
                    tags: TagSet::empty(),
                    bucketed: false,
                    agg_kind: AggKind::Raw,
                }];
                let (re, re_ty, _) =
                    self.check_row_expr(cond, &self_cols, &empty_env, Some(&Ty::Bool), true);
                if re_ty != Ty::Bool {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::SchemaError,
                            format!(
                                "`where` constraint on `{}.{}` must evaluate to `Bool`",
                                s.name.name, f.name.name
                            ),
                        )
                        .with_span(cond.span),
                    );
                }
                compiled.push(Some(re));
            } else {
                compiled.push(None);
            }
        }
        if let Some(entry) = self.schemas.get_mut(&key) {
            entry.constraints = compiled;
        }
    }

    fn register_struct(&mut self, s: &ast::StructDecl) {
        let mut field_names = Vec::with_capacity(s.fields.len());
        let mut field_ltys = Vec::with_capacity(s.fields.len());
        let mut seen = HashSet::new();
        for f in &s.fields {
            if !seen.insert(f.name.name.clone()) {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!(
                            "duplicate field `{}` in struct `{}`",
                            f.name.name, s.name.name
                        ),
                    )
                    .with_span(f.name.span),
                );
            }
            let tags = self.resolve_tags(&f.tags);
            let base_ty = self.resolve_type(&f.ty);
            let rty = distribute_tags_into_container_ty(&base_ty, &tags);
            field_names.push(f.name.name.clone());
            field_ltys.push(LTy::new(rty, tags));
        }
        let name = self.type_key(self.current_mod_idx, &s.name.name);
        self.structs.insert(
            name.clone(),
            StructLayout {
                name,
                field_names,
                field_ltys,
            },
        );
    }

    fn register_const(&mut self, mod_idx: usize, c: &ast::ConstDecl) {
        let expected = c.ty.as_ref().map(|t| self.resolve_type(t));
        let empty_env = HashMap::new();
        let (expr, lty) = self.check_expr(
            &c.value,
            &empty_env,
            expected.as_ref(),
            &TagSet::empty(),
            LocalScopeKind::Normal,
            None,
        );
        let lit = if let Some(l) = expr.into_lit() {
            l
        } else {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!("`const {}` must be a compile-time literal", c.name.name),
                )
                .with_span(c.value.span),
            );
            Literal::Unit
        };
        let lowered_name = self.lowered_symbol_name(mod_idx, &c.name.name);
        self.const_order.push(lowered_name.clone());
        self.consts.insert(
            lowered_name.clone(),
            ConstDecl {
                name: lowered_name,
                lty,
                value: lit,
            },
        );
    }

    fn register_fn_sig(&mut self, mod_idx: usize, origin: ModuleOrigin, f: &'a ast::FnDecl) {
        if origin == ModuleOrigin::Vendor && f.name.name == "main" {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::CapabilityError,
                    "vendored modules cannot define an entry `main` function",
                )
                .with_span(f.name.span),
            );
        }
        let mut params = Vec::with_capacity(f.params.len());
        let mut row_params = Vec::with_capacity(f.params.len());
        let mut is_pure = true;
        for p in &f.params {
            let (pty, tail) = self.resolve_fn_row_type(&p.ty);
            if f.is_metric
                && let Ty::S3Allow { allows, .. } = &pty
                && !allows.is_empty()
            {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::PrivacyError,
                        "metric S3Allow capabilities require an empty allows list",
                    )
                    .with_span(p.span),
                );
            }
            if f.is_metric
                && !matches!(
                    &pty,
                    Ty::Table(_) | Ty::ReadFiles | Ty::ReadDB(_) | Ty::S3Allow { .. } | Ty::Clock
                )
                && !metric_scalar_type(&pty)
            {
                self.diags.push(
                    Diagnostic::error(DiagCode::CapabilityError,
                        "metric parameters require tables, scalar values, or read-only capabilities")
                        .with_span(p.span),
                );
            }
            row_params.push(tail);
            self.check_capability_policy(&pty, p.span);
            if is_capability_ty(&pty) {
                is_pure = false;
            }
            let ptags = self.resolve_tags(&p.tags);
            let pty = distribute_tags_into_container_ty(&pty, &ptags);
            params.push((p.name.name.clone(), LTy::new(pty, ptags)));
        }
        let (ret, row_ret) = if let Some(r) = &f.ret_ty {
            let (ty, tail) = self.resolve_fn_row_type(&r.ty);
            let tags = self.resolve_tags(&r.tags);
            let ty = distribute_tags_into_container_ty(&ty, &tags);
            if let Some(name) = &tail
                && !row_params.iter().flatten().any(|param| param == name)
            {
                self.diags.push(
                    Diagnostic::error(DiagCode::TypeError, format!("unbound row tail `..{name}`"))
                        .with_span(r.span),
                );
            }
            (Some(LTy::new(ty, tags)), tail)
        } else {
            (None, None)
        };
        if f.is_metric {
            if ret
                .as_ref()
                .is_none_or(|ret| !metric_scalar_type(&ret.ty) || !ret.tags.is_empty())
            {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "a metric requires an explicit public scalar return type",
                    )
                    .with_span(f.ret_ty.as_ref().map_or(f.span, |ret| ret.span)),
                );
            }
            if f.name.name == "main" {
                self.diags.push(
                    Diagnostic::error(DiagCode::ResolveError, "a metric cannot be named main")
                        .with_span(f.name.span),
                );
            }
        }
        let lowered_name = self.lowered_symbol_name(mod_idx, &f.name.name);
        self.spans
            .push((lowered_name.clone(), f.name.name.clone(), f.span));
        self.fn_order.push(lowered_name.clone());
        self.fn_sigs.insert(
            lowered_name.clone(),
            FnSig {
                name: lowered_name,
                params,
                ret,
                is_pure,
                module_idx: mod_idx,
                ast_decl: f,
                row_params,
                row_ret,
            },
        );
    }

    // -----------------------------------------------------------------------
    // Function, Examples, Promise & Test Checking
    // -----------------------------------------------------------------------

    fn resolve_fn_row_type(&mut self, ty: &ast::TypeExpr) -> (Ty, Option<Ident>) {
        if let ast::TypeKind::Named { name, args } = &ty.kind
            && name.name == "Table"
            && !ty.optional
            && let Some(ast::TypeArg::RowRest { name, .. }) = args.last()
        {
            let required = &args[..args.len() - 1];
            if required
                .iter()
                .all(|arg| matches!(arg, ast::TypeArg::NamedType { .. }))
            {
                return (
                    self.resolve_table_type(required, ty.span),
                    Some(name.name.clone()),
                );
            }
        }
        (self.resolve_type(ty), None)
    }

    fn instantiate_row_call(
        &mut self,
        mut sig: FnSig<'a>,
        args: &[(ExecExpr, LTy, Span)],
    ) -> FnSig<'a> {
        if sig.params.len() != args.len() || sig.row_params.iter().all(Option::is_none) {
            return sig;
        }
        let mut tails = HashMap::<Ident, Vec<ColSpec>>::new();
        let template = sig.name.clone();
        for ((tail, (_, param)), (_, actual, span)) in
            sig.row_params.iter().zip(&mut sig.params).zip(args)
        {
            let Some(tail) = tail else { continue };
            let (Ty::Table(required), Ty::Table(actual_table)) = (&param.ty, &actual.ty) else {
                self.diags.push(
                    Diagnostic::error(DiagCode::TypeError, "open row parameter expects a table")
                        .with_span(*span),
                );
                return sig;
            };
            if !table_has_columns(actual_table, required) {
                self.diags.push(Diagnostic::error(DiagCode::TypeError, format!(
                    "table argument for `{template}` must contain required columns with the declared types"
                )).with_span(*span));
                return sig;
            }
            let extra: Vec<_> = actual_table
                .cols
                .iter()
                .filter(|col| required.find_col(&col.name).is_none())
                .cloned()
                .collect();
            if let Some(bound) = tails.get(tail) {
                if bound.len() != extra.len()
                    || !bound
                        .iter()
                        .zip(&extra)
                        .all(|(l, r)| l.name == r.name && l.ty == r.ty)
                {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("table arguments for `{template}` disagree on `..{tail}`"),
                        )
                        .with_span(*span),
                    );
                    return sig;
                }
            } else {
                tails.insert(tail.clone(), extra);
            }
            *param = actual.clone();
        }
        let key = (
            template.clone(),
            sig.params.iter().map(|(_, ty)| ty.clone()).collect(),
        );
        if let Some(name) = self.row_instances.get(&key)
            && let Some(existing) = self.fn_sigs.get(name)
        {
            return existing.clone();
        }
        if self.active_row_templates.contains(&template) {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!("recursive call to `{template}` changes its row type"),
                )
                .with_span(sig.ast_decl.span),
            );
            return sig;
        }
        if let Some(tail) = sig.row_ret.as_ref().and_then(|name| tails.remove(name))
            && let Some(LTy {
                ty: Ty::Table(table),
                ..
            }) = &mut sig.ret
        {
            if tail.iter().any(|col| table.find_col(&col.name).is_some()) {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!("row tail in `{template}` overlaps a declared return column"),
                    )
                    .with_span(sig.ast_decl.span),
                );
                return sig;
            }
            table.cols.extend(tail);
        }
        sig.name = self.fresh("row_instance");
        self.spans.push((
            sig.name.clone(),
            sig.ast_decl.name.name.clone(),
            sig.ast_decl.span,
        ));
        sig.row_params.clear();
        self.row_instances.insert(key, sig.name.clone());
        self.fn_sigs.insert(sig.name.clone(), sig.clone());
        self.active_row_templates.insert(template.clone());
        sig.ret = self.ensure_fn_checked(&sig.name).or(sig.ret);
        self.active_row_templates.remove(&template);
        sig
    }

    fn lower_named_call(
        &mut self,
        sig: FnSig<'a>,
        args: Vec<(ExecExpr, LTy, Span)>,
        span: Span,
        pc: &TagSet,
    ) -> (ExecExpr, LTy) {
        let name = &sig.ast_decl.name.name;
        if !sig.is_pure && !pc.is_empty() {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::PrivacyError,
                    format!(
                        "cannot call impure function `{name}` under sensitive control flow {:?}",
                        pc.elems()
                    ),
                )
                .with_span(span),
            );
        }
        if args.len() != sig.params.len() {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!(
                        "function `{name}` expects {} argument(s), got {}",
                        sig.params.len(),
                        args.len()
                    ),
                )
                .with_span(span),
            );
        }
        let sig = self.instantiate_row_call(sig, &args);
        let ret = self
            .ensure_fn_checked(&sig.name)
            .or(sig.ret)
            .unwrap_or_else(|| LTy::public(Ty::Unit));
        let mut arg_tags = TagSet::empty();
        let args = args
            .into_iter()
            .enumerate()
            .map(|(idx, (expr, actual, span))| {
                arg_tags = arg_tags.union(&actual.tags);
                if let Some((_, expected)) = sig.params.get(idx) {
                    self.coerce_expr(
                        expr,
                        &actual,
                        expected,
                        span,
                        &format!("argument {} of `{name}`", idx + 1),
                    )
                } else {
                    expr
                }
            })
            .collect();
        (
            ExecExpr::Call {
                fn_name: sig.name,
                args,
            },
            taint_return_with_pc(ret, &arg_tags, pc),
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "named calls share argument checking for direct, qualified and piped invocations"
    )]
    fn check_named_call(
        &mut self,
        sig: FnSig<'a>,
        first: Option<(ExecExpr, LTy, Span)>,
        args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        let mut checked = Vec::with_capacity(args.len() + usize::from(first.is_some()));
        checked.extend(first);
        for arg in args {
            let expr = match arg {
                CallArg::Positional(expr) | CallArg::Named { value: expr, .. } => expr,
            };
            let expected = sig.params.get(checked.len()).map(|(_, lty)| &lty.ty);
            let (arg, lty) = self.check_expr(expr, env, expected, pc, scope, ret_ctx);
            checked.push((arg, lty, expr.span));
        }
        self.lower_named_call(sig, checked, span, pc)
    }

    fn require_keys(
        &mut self,
        var: &Ident,
        ty: &LTy,
        keys: Vec<Vec<Ident>>,
        mut body: ExecExpr,
    ) -> ExecExpr {
        for key in keys {
            body = ExecExpr::LetE {
                name: self.fresh("schema_key"),
                lty: LTy::new(Ty::Unit, ty.tags.clone()),
                bound: Box::new(ExecExpr::CheckPromise {
                    ret_var: var.clone(),
                    promise: ExecPromise::UniqueCols(key),
                }),
                body: Box::new(body),
            };
        }
        body
    }

    fn param_schema(&mut self, ty: &ast::TypeExpr) -> Option<CompiledSchema> {
        let ast::TypeKind::Named { name, args } = &ty.kind else {
            return None;
        };
        let [ast::TypeArg::Type(schema)] = args.as_slice() else {
            return None;
        };
        if name.name != "Table" || ty.optional {
            return None;
        }
        let ast::TypeKind::Named { name, args } = &schema.kind else {
            return None;
        };
        if !args.is_empty() || schema.optional {
            return None;
        }
        self.visible_schema(&name.name, name.span)
    }

    fn param_keys(&mut self, ty: &ast::TypeExpr) -> Vec<Vec<Ident>> {
        self.param_schema(ty)
            .map_or_else(Vec::new, |schema| schema.decl.keys)
    }

    fn ensure_fn_checked(&mut self, name: &str) -> Option<LTy> {
        if let Some(done) = self.checked_funs.get(name) {
            return Some(done.ret.clone());
        }
        let sig = self.fn_sigs.get(name)?.clone();
        if !self.in_progress_fns.insert(name.to_string()) {
            // Recursive call: return declared return type if present.
            return sig.ret.clone();
        }

        // Isolate this function's diagnostics, flow tracking, and active loop stacks so
        // lazily checking a callee during a caller's loop fixpoint pass never loses diagnostics.
        let outer_diags = std::mem::take(&mut self.diags);
        let outer_flow = std::mem::take(&mut self.flow_stack);
        let outer_loops = std::mem::take(&mut self.loop_state_stack);
        let declared_ret = if sig.row_ret.is_some() {
            None
        } else {
            sig.ret.clone()
        };
        let outer_decl_ret = std::mem::replace(&mut self.current_fn_declared_ret, declared_ret);
        let outer_mod_idx = std::mem::replace(&mut self.current_mod_idx, sig.module_idx);

        let mut env: HashMap<Ident, VarBinding> = HashMap::new();
        for (pname, plty) in &sig.params {
            env.insert(
                pname.clone(),
                VarBinding {
                    lty: plty.clone(),
                    mutable: false,
                },
            );
        }

        let expected_ret = sig.ret.as_ref().map(|r| r.ty.clone());
        let mut regular_stmts: Vec<&'a Stmt> = Vec::new();
        let mut example_blocks: Vec<(&'a [Stmt], Span)> = Vec::new();
        let mut promise_exprs: Vec<(&'a Expr, Span)> = Vec::new();
        for fs in &sig.ast_decl.body {
            match fs {
                ast::FnStmt::Examples { stmts, span } => {
                    example_blocks.push((stmts.as_slice(), *span));
                }
                ast::FnStmt::Promise { expr, span } => {
                    promise_exprs.push((expr, *span));
                }
                ast::FnStmt::Stmt(st) => regular_stmts.push(st),
            }
        }

        let ret_label = self.fresh("ret");
        self.flow_stack.push(FlowState::default());
        let (mut body_expr, mut inferred_ret) = self.check_stmt_refs_block(
            &regular_stmts,
            &mut env,
            expected_ret.as_ref(),
            &TagSet::empty(),
            LocalScopeKind::Normal,
            Some((
                &ret_label,
                if sig.row_ret.is_some() {
                    None
                } else {
                    expected_ret.as_ref()
                },
            )),
        );
        let fn_flow = self.flow_stack.pop().unwrap_or_default();
        inferred_ret.tags = inferred_ret.tags.union(&fn_flow.ret_tags);

        let final_ret = if let Some(declared) = &sig.ret {
            if sig.row_ret.is_some() {
                if !matches!((&inferred_ret.ty, &declared.ty), (Ty::Table(actual), Ty::Table(expected))
                    if actual.cols.len() == expected.cols.len() && table_has_columns(actual, expected))
                {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "function return table does not match its declared row type",
                        )
                        .with_span(sig.ast_decl.span),
                    );
                }
                inferred_ret
            } else {
                body_expr = self.coerce_expr(
                    body_expr,
                    &inferred_ret,
                    declared,
                    sig.ast_decl.span,
                    "function return value",
                );
                if !matches!(
                    body_expr,
                    ExecExpr::Prim {
                        op: ExecPrimOp::TableCoerce(_),
                        ..
                    }
                ) && let (Ty::Table(inf_tt), Ty::Table(decl_tt)) =
                    (&inferred_ret.ty, &declared.ty)
                    && inf_tt.row_tags == decl_tt.row_tags
                    && inf_tt.cols.len() == decl_tt.cols.len()
                    && inf_tt
                        .cols
                        .iter()
                        .zip(&decl_tt.cols)
                        .all(|(a, b)| a.name == b.name && a.tags == b.tags)
                    && inferred_ret.tags == declared.tags
                {
                    inferred_ret
                } else {
                    declared.clone()
                }
            }
        } else {
            inferred_ret
        };

        // Wrap `return` jumps with an outer `Join` target only when the body actually jumps to it.
        let mut wrapped_body = if expr_jumps_to(&body_expr, &ret_label) {
            let ret_param = self.fresh("ret_val");
            ExecExpr::Join {
                label: ret_label,
                params: vec![(ret_param.clone(), final_ret.clone())],
                rhs: Box::new(ExecExpr::Var(ret_param)),
                body: Box::new(body_expr),
            }
        } else {
            body_expr
        };

        // Compile and attach `promise` postconditions around the return value!
        if !promise_exprs.is_empty() {
            let res_var = self.fresh("promise_res");
            let mut checks = ExecExpr::Var(res_var.clone());
            for (pexpr, pspan) in promise_exprs.iter().rev() {
                let compiled_promise =
                    self.check_promise_expr(pexpr, *pspan, &res_var, &final_ret, &env);
                checks = ExecExpr::LetE {
                    name: self.fresh("p_ok"),
                    lty: LTy::public(Ty::Unit),
                    bound: Box::new(ExecExpr::CheckPromise {
                        ret_var: res_var.clone(),
                        promise: compiled_promise,
                    }),
                    body: Box::new(checks),
                };
            }
            wrapped_body = ExecExpr::LetE {
                name: res_var,
                lty: final_ret.clone(),
                bound: Box::new(wrapped_body),
                body: Box::new(checks),
            };
        }

        if sig.row_params.iter().all(Option::is_none)
            && let Some(entry) = self.fn_sigs.get_mut(name)
        {
            entry.ret = Some(final_ret.clone());
        }

        let exit_tags = if sig.name == "main" {
            self.data_field_tags(&final_ret.ty, &mut HashSet::new())
        } else {
            TagSet::empty()
        };
        for (param, (name, ty)) in sig.ast_decl.params.iter().zip(&sig.params).rev() {
            let keys = self.param_keys(&param.ty);
            wrapped_body = self.require_keys(name, ty, keys, wrapped_body);
        }
        let exec_fn = ExecFun {
            name: sig.name.clone(),
            kind: FunKind::Function,
            is_pure: sig.is_pure,
            params: sig.params.clone(),
            pc: TagSet::empty(),
            ret: final_ret.add_tags(&exit_tags),
            body: wrapped_body,
        };
        self.checked_funs.insert(sig.name.clone(), exec_fn);
        self.in_progress_fns.remove(name);

        // Validate that top-level `main` only declares capability parameters (front-end check
        // matching Core IR v0.1, run after body checking so body privacy diagnostics still fire).
        if sig.name == "main" {
            for (p_ast, (_, plty)) in sig.ast_decl.params.iter().zip(&sig.params) {
                if !is_capability_ty(&plty.ty) {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::CapabilityError,
                            format!(
                                "entry `main` parameter `{}` must be a capability (e.g. `Args`, `Console`, `ReadFiles`, `WriteFiles`, `ReadDB`, `Clock`)",
                                p_ast.name.name
                            ),
                        )
                        .with_span(p_ast.span),
                    );
                }
            }
        }

        // Commit this function's diagnostics and restore caller context before running examples.
        self.committed_diags.extend(std::mem::take(&mut self.diags));
        self.diags = outer_diags;
        self.flow_stack = outer_flow;
        self.loop_state_stack = outer_loops;
        self.current_fn_declared_ret = outer_decl_ret;

        // Now check inline `examples ... end` blocks (in Spec scope, with the function's final sig visible!).
        for (idx, (ex_stmts, ex_span)) in example_blocks
            .into_iter()
            .enumerate()
            .filter(|_| !sig.name.starts_with("__row_instance"))
        {
            let ex_name = format!("__example_{}_{}", sig.name, idx + 1);
            self.spans
                .push((ex_name.clone(), format!("{} (example)", sig.name), ex_span));
            self.check_spec_block(&ex_name, FunKind::ExampleDecl, ex_stmts, true);
        }

        self.current_mod_idx = outer_mod_idx;
        Some(final_ret)
    }

    fn check_promise_expr(
        &mut self,
        expr: &Expr,
        span: Span,
        res_var: &str,
        ret_lty: &LTy,
        fn_env: &HashMap<Ident, VarBinding>,
    ) -> ExecPromise {
        // Case 1: `promise unique(.a, .b)` on a `Table` return type.
        if let ExprKind::Call { callee, args } = &expr.kind
            && let ExprKind::Ident(fname) = &callee.kind
        {
            if fname == "unique" {
                let mut cols = Vec::new();
                if args.is_empty() {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`promise unique` requires at least one column",
                        )
                        .with_span(span),
                    );
                }
                if let Ty::Table(tt) = &ret_lty.ty {
                    for arg in args {
                        if let CallArg::Positional(ae) = arg
                            && let ExprKind::DotField(m) = &ae.kind
                        {
                            if tt.find_col(&m.name).is_none() {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        format!(
                                            "unknown column `.{}` in `promise unique(...)`",
                                            m.name
                                        ),
                                    )
                                    .with_span(m.span),
                                );
                            }
                            if cols.contains(&m.name) {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "duplicate column in `promise unique`",
                                    )
                                    .with_span(m.span),
                                );
                            }
                            cols.push(m.name.clone());
                        } else {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    "`promise unique(...)` expects `.column` arguments",
                                )
                                .with_span(arg.span()),
                            );
                        }
                    }
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`promise unique(...)` is only valid on functions returning a `Table`",
                        )
                        .with_span(span),
                    );
                }
                return ExecPromise::UniqueCols(cols);
            }
            if fname == "all" {
                if let [CallArg::Positional(pred)] = args.as_slice()
                    && let Ty::Table(tt) = &ret_lty.ty
                {
                    let (re, re_ty, _) =
                        self.check_row_expr(pred, &tt.cols, fn_env, Some(&Ty::Bool), false);
                    if re_ty != Ty::Bool {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`promise all(...)` predicate must return `Bool`",
                            )
                            .with_span(pred.span),
                        );
                    }
                    return ExecPromise::AllRows(Box::new(re));
                }
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`promise all(pred)` requires 1 boolean row predicate on a `Table` return type",
                    )
                    .with_span(span),
                );
                return ExecPromise::AllRows(Box::new(ExecRowExpr::Lit(Literal::Bool(true))));
            }
        }

        // Case 2: General boolean expression where `.` refers to `res_var`, and `sum(.col)` /
        // `count()` / etc. on a Table return type operate on `res_var`.
        let mut p_env = fn_env.clone();
        p_env.insert(
            "__promise_self".to_string(),
            VarBinding {
                lty: ret_lty.clone(),
                mutable: false,
            },
        );
        let rewritten =
            rewrite_promise_self(expr, "__promise_self", matches!(ret_lty.ty, Ty::Table(_)));
        let (ex, lty) = self.check_expr(
            &rewritten,
            &p_env,
            Some(&Ty::Bool),
            &TagSet::empty(),
            LocalScopeKind::Spec,
            None,
        );
        if lty.ty != Ty::Bool {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    "`promise` expression must return `Bool`",
                )
                .with_span(span),
            );
        }
        // Substitute `__promise_self` variable ref -> `res_var`.
        let bound = ExecExpr::LetE {
            name: "__promise_self".to_string(),
            lty: ret_lty.clone(),
            bound: Box::new(ExecExpr::Var(res_var.to_string())),
            body: Box::new(ex),
        };
        ExecPromise::BoolExpr(Box::new(bound))
    }

    fn check_test_decl(&mut self, name: &str, t: &ast::TestDecl) {
        self.check_spec_block(name, FunKind::Test, &t.body, false);
    }

    fn check_spec_block(
        &mut self,
        name: &str,
        kind: FunKind,
        stmts: &[Stmt],
        assert_bare_bool_exprs: bool,
    ) {
        let outer_flow = std::mem::take(&mut self.flow_stack);
        let outer_loops = std::mem::take(&mut self.loop_state_stack);
        let outer_decl_ret = self.current_fn_declared_ret.replace(LTy::public(Ty::Unit));

        let mut env = HashMap::new();
        let ret_label = self.fresh("spec_ret");
        let ret_ctx = Some((ret_label.as_str(), Some(&Ty::Unit)));
        self.flow_stack.push(FlowState::default());
        let (body, _) = self.check_block_inner(
            stmts,
            &mut env,
            Some(&Ty::Unit),
            &TagSet::empty(),
            LocalScopeKind::Spec,
            ret_ctx,
            BlockTail::Value,
            Vec::new(),
            assert_bare_bool_exprs,
            name,
        );
        self.flow_stack.pop();

        self.flow_stack = outer_flow;
        self.loop_state_stack = outer_loops;
        self.current_fn_declared_ret = outer_decl_ret;

        let ret_param = self.fresh("spec_done");
        let wrapped = ExecExpr::Join {
            label: ret_label,
            params: vec![(ret_param, LTy::public(Ty::Unit))],
            rhs: Box::new(ExecExpr::Lit(Literal::Unit)),
            body: Box::new(body),
        };
        self.checked_funs.insert(
            name.to_string(),
            ExecFun {
                name: name.to_string(),
                kind,
                is_pure: false,
                params: Vec::new(),
                pc: TagSet::empty(),
                ret: LTy::public(Ty::Unit),
                body: wrapped,
            },
        );
    }

    // -----------------------------------------------------------------------
    // Block & Statement Checking / Lowering
    // -----------------------------------------------------------------------

    fn check_block(
        &mut self,
        stmts: &[Stmt],
        env: &mut HashMap<Ident, VarBinding>,
        expected_ret: Option<&Ty>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        let refs: Vec<&Stmt> = stmts.iter().collect();
        self.check_stmt_refs_inner(
            &refs,
            env,
            expected_ret,
            pc,
            scope,
            ret_ctx,
            BlockTail::Value,
            Vec::new(),
            false,
            "",
        )
    }

    fn check_stmt_refs_block(
        &mut self,
        stmts: &[&Stmt],
        env: &mut HashMap<Ident, VarBinding>,
        expected_ret: Option<&Ty>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        self.check_stmt_refs_inner(
            stmts,
            env,
            expected_ret,
            pc,
            scope,
            ret_ctx,
            BlockTail::Value,
            Vec::new(),
            false,
            "",
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "block checker threads typing env, flow-sensitive pc, loop/branch tail mode, and spec assertion mode"
    )]
    fn check_block_inner(
        &mut self,
        stmts: &[Stmt],
        env: &mut HashMap<Ident, VarBinding>,
        expected_ret: Option<&Ty>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
        tail: BlockTail<'_>,
        prefix_steps: Vec<BlockStep>,
        assert_bare_bool_exprs: bool,
        spec_name: &str,
    ) -> (ExecExpr, LTy) {
        let refs: Vec<&Stmt> = stmts.iter().collect();
        self.check_stmt_refs_inner(
            &refs,
            env,
            expected_ret,
            pc,
            scope,
            ret_ctx,
            tail,
            prefix_steps,
            assert_bare_bool_exprs,
            spec_name,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "zero-clone block checker iterates statement references directly"
    )]
    fn check_stmt_refs_inner(
        &mut self,
        stmts: &[&Stmt],
        env: &mut HashMap<Ident, VarBinding>,
        expected_ret: Option<&Ty>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
        tail: BlockTail<'_>,
        prefix_steps: Vec<BlockStep>,
        assert_bare_bool_exprs: bool,
        spec_name: &str,
    ) -> (ExecExpr, LTy) {
        let mut steps = prefix_steps;
        let mut cur_pc = pc.clone();
        let mut final_lty = LTy::new(Ty::Unit, cur_pc.clone());
        let mut branch_val_var: Option<Ident> = None;

        if stmts.is_empty() {
            match tail {
                BlockTail::Value => {
                    return (
                        if steps.is_empty() {
                            ExecExpr::Lit(Literal::Unit)
                        } else {
                            self.fold_block_steps(steps)
                        },
                        final_lty,
                    );
                }
                BlockTail::StateTuple(names) => {
                    steps.push(BlockStep::Final(build_var_tuple(names)));
                    return (self.fold_block_steps(steps), final_lty);
                }
                BlockTail::ValueAndState(names) => {
                    steps.push(BlockStep::Final(build_val_and_var_tuple(
                        ExecExpr::Lit(Literal::Unit),
                        names,
                    )));
                    return (self.fold_block_steps(steps), final_lty);
                }
            }
        }

        let last_idx = stmts.len() - 1;
        for (idx, st) in stmts.iter().enumerate() {
            let is_last = idx == last_idx;
            let want_val = is_last && !matches!(tail, BlockTail::StateTuple(_));
            let exp_ty = if want_val {
                expected_ret
            } else if matches!(
                st.kind,
                StmtKind::Expr(Expr {
                    kind: ExprKind::IfBlock { .. } | ExprKind::Case { .. },
                    ..
                })
            ) {
                Some(&Ty::Unit)
            } else {
                None
            };
            match &st.kind {
                StmtKind::Var { name, ty, value } => {
                    let ann = ty.as_ref().map(|t| self.resolve_type(t));
                    let (mut rhs, mut rhs_lty) = self.check_expr_in_block(
                        value,
                        env,
                        ann.as_ref(),
                        &mut cur_pc,
                        scope,
                        ret_ctx,
                        &mut steps,
                    );
                    if let Some(a_ty) = ann {
                        let outer_rhs_tags = rhs_lty.tags.union(&cur_pc);
                        let merged_inner_ty = if self.types_compat_no_diag(&a_ty, &rhs_lty.ty) {
                            union_ty_tags(&a_ty, &rhs_lty.ty)
                        } else {
                            a_ty
                        };
                        let target_ty =
                            distribute_tags_into_container_ty(&merged_inner_ty, &outer_rhs_tags);
                        let target = LTy::new(target_ty, outer_rhs_tags);
                        rhs = self.coerce_expr(
                            rhs,
                            &rhs_lty,
                            &target,
                            value.span,
                            "`var` initializer",
                        );
                        rhs_lty = target;
                    }
                    rhs_lty.tags = rhs_lty.tags.union(&cur_pc);
                    env.insert(
                        name.name.clone(),
                        VarBinding {
                            lty: rhs_lty.clone(),
                            mutable: true,
                        },
                    );
                    steps.push(BlockStep::Bind(name.name.clone(), rhs_lty, rhs));
                }
                StmtKind::Assign { lhs, rhs } => {
                    let quarantine_candidate = match &lhs.kind {
                        ExprKind::Tuple(elems) if elems.len() == 2 => match &elems[1].kind {
                            ExprKind::Ident(bad_name) if !bad_name.starts_with('_') => {
                                let was_outer_mut = env.get(bad_name).is_some_and(|b| b.mutable);
                                Some((bad_name.clone(), elems[1].span, was_outer_mut))
                            }
                            _ => None,
                        },
                        _ => None,
                    };
                    self.lower_assign_stmt(lhs, rhs, env, &mut cur_pc, scope, ret_ctx, &mut steps);
                    if let Some((bad_name, bad_span, false)) = quarantine_candidate
                        && let Some(binding) = env.get(&bad_name)
                        && let Ty::Table(tt) = &binding.lty.ty
                        && is_quarantine_bad_row_table(tt)
                        && !stmts_reference_ident(&stmts[idx + 1..], &bad_name)
                    {
                        self.warnings.push(
                            Diagnostic::warning(
                                DiagCode::SchemaError,
                                format!(
                                    "unused quarantine table `{bad_name}`: inspect `{bad_name}.count()`, rename to `_{bad_name}` to ignore, or pass `on_bad_rows: :error` to fail on malformed rows"
                                ),
                            )
                            .with_span(bad_span),
                        );
                    }
                    if want_val
                        && !matches!(expected_ret, Some(Ty::Unit))
                        && let ExprKind::Ident(name) = &lhs.kind
                        && let Some(b) = env.get(name)
                    {
                        final_lty = b.lty.clone();
                        match tail {
                            BlockTail::Value => {
                                steps.push(BlockStep::Final(ExecExpr::Var(name.clone())));
                            }
                            BlockTail::ValueAndState(_) => {
                                let tmp = self.fresh("br_val");
                                steps.push(BlockStep::Bind(
                                    tmp.clone(),
                                    final_lty.clone(),
                                    ExecExpr::Var(name.clone()),
                                ));
                                branch_val_var = Some(tmp);
                            }
                            BlockTail::StateTuple(_) => {}
                        }
                    }
                }
                StmtKind::Assert(cond) => {
                    // Note: stopping under sensitive `cur_pc` is a documented 1-bit termination
                    // channel matching Core IR v0.1 Theorems 2B/2C; message carries no cell data.
                    let (cex, clty) = self.check_expr_in_block(
                        cond,
                        env,
                        Some(&Ty::Bool),
                        &mut cur_pc,
                        scope,
                        ret_ctx,
                        &mut steps,
                    );
                    if clty.ty != Ty::Bool {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`assert` requires a `Bool` expression",
                            )
                            .with_span(cond.span),
                        );
                    }
                    let assert_msg = self.format_assert_message("assertion failed", cond.span);
                    let show_values = clty.tags.is_empty() && cur_pc.is_empty();
                    steps.push(BlockStep::Effect(
                        LTy::new(Ty::Unit, cur_pc.clone()),
                        ExecExpr::Assert {
                            cond: Box::new(cex),
                            message: assert_msg,
                            show_values,
                        },
                    ));
                }
                StmtKind::Return { value, guard } => {
                    let mut ret_pc = cur_pc.clone();
                    let guard_ex = if let Some(g) = guard {
                        let (gex, glty) = self.check_expr_in_block(
                            g,
                            env,
                            Some(&Ty::Bool),
                            &mut cur_pc,
                            scope,
                            ret_ctx,
                            &mut steps,
                        );
                        if glty.ty != Ty::Bool {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    "`return ... if` guard must be `Bool`",
                                )
                                .with_span(g.span),
                            );
                        }
                        let g_tags = glty.effective_tags();
                        ret_pc = ret_pc.union(&g_tags);
                        // Subsequent statements in this block execute only when the guard is false.
                        cur_pc = cur_pc.union(&g_tags);
                        Some(gex)
                    } else {
                        None
                    };

                    let r_exp = ret_ctx.and_then(|(_, t)| t);
                    let mut val_pc = ret_pc.clone();
                    let (val_ex, mut val_lty) = match value {
                        Some(v) => self.check_expr_in_block(
                            v,
                            env,
                            r_exp,
                            &mut val_pc,
                            scope,
                            ret_ctx,
                            &mut steps,
                        ),
                        None => (
                            ExecExpr::Lit(Literal::Unit),
                            LTy::new(Ty::Unit, ret_pc.clone()),
                        ),
                    };
                    ret_pc = ret_pc.union(&val_pc);
                    val_lty.tags = val_lty.tags.union(&ret_pc);
                    let val_ex = if let Some(decl_ret) = self.current_fn_declared_ret.clone() {
                        self.coerce_expr(val_ex, &val_lty, &decl_ret, st.span, "`return` value")
                    } else if let Some(rt) = r_exp {
                        self.coerce_expr(
                            val_ex,
                            &val_lty,
                            &LTy::new(rt.clone(), val_lty.tags.clone()),
                            st.span,
                            "`return` value",
                        )
                    } else {
                        val_ex
                    };
                    self.record_flow_ret(&val_lty.tags, &ret_pc);

                    let jump = if let Some((lbl, _)) = ret_ctx {
                        ExecExpr::Jump {
                            label: lbl.to_string(),
                            args: vec![val_ex],
                        }
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`return` used outside a function",
                            )
                            .with_span(st.span),
                        );
                        val_ex
                    };
                    let eff = wrap_guard_expr(jump, guard_ex);
                    if want_val {
                        final_lty = r_exp.cloned().map_or_else(
                            || val_lty.clone(),
                            |rt| LTy::new(rt, val_lty.tags.clone()),
                        );
                    }
                    steps.push(BlockStep::Effect(LTy::new(Ty::Unit, cur_pc.clone()), eff));
                }
                StmtKind::Break { guard } => {
                    let mut jmp_pc = cur_pc.clone();
                    let guard_ex = self.check_loop_guard(
                        guard.as_ref(),
                        env,
                        &mut cur_pc,
                        &mut jmp_pc,
                        scope,
                        ret_ctx,
                        &mut steps,
                    );
                    self.record_flow_break(&jmp_pc);
                    let jmp = ExecExpr::Jump {
                        label: "__break".to_string(),
                        args: self.capture_active_loop_vars(env),
                    };
                    steps.push(BlockStep::Effect(
                        LTy::new(Ty::Unit, cur_pc.clone()),
                        wrap_guard_expr(jmp, guard_ex),
                    ));
                }
                StmtKind::Continue { guard } => {
                    let mut jmp_pc = cur_pc.clone();
                    let guard_ex = self.check_loop_guard(
                        guard.as_ref(),
                        env,
                        &mut cur_pc,
                        &mut jmp_pc,
                        scope,
                        ret_ctx,
                        &mut steps,
                    );
                    self.record_flow_continue(&jmp_pc);
                    let jmp = ExecExpr::Jump {
                        label: "__continue".to_string(),
                        args: self.capture_active_loop_vars(env),
                    };
                    steps.push(BlockStep::Effect(
                        LTy::new(Ty::Unit, cur_pc.clone()),
                        wrap_guard_expr(jmp, guard_ex),
                    ));
                }
                StmtKind::Stop(opt) => {
                    // Termination under sensitive `cur_pc` matches Core IR v0.1 Theorems 2B/2C;
                    // `detail_tags` ensures any sensitive payload is deterministically redacted.
                    let (detail, detail_tags) = match opt.as_ref() {
                        Some(e) => {
                            let (de, dlty) = self.check_expr_in_block(
                                e,
                                env,
                                None,
                                &mut cur_pc,
                                scope,
                                ret_ctx,
                                &mut steps,
                            );
                            (
                                Some(Box::new(de)),
                                self.whole_value_tags(&dlty).union(&cur_pc),
                            )
                        }
                        None => (None, cur_pc.clone()),
                    };
                    steps.push(BlockStep::Effect(
                        LTy::new(Ty::Unit, cur_pc.clone()),
                        ExecExpr::Stop {
                            kind: BugKind::UserStop,
                            detail,
                            detail_tags,
                        },
                    ));
                }
                StmtKind::For { target, iter, body } => {
                    self.lower_for_stmt(
                        target,
                        iter,
                        body,
                        env,
                        &mut cur_pc,
                        scope,
                        ret_ctx,
                        &mut steps,
                    );
                }
                StmtKind::While { cond, body } => {
                    self.lower_while_stmt(cond, body, env, &mut cur_pc, scope, ret_ctx, &mut steps);
                }
                StmtKind::Expr(e) => {
                    let (ex, mut lty) = self.check_expr_in_block(
                        e,
                        env,
                        exp_ty,
                        &mut cur_pc,
                        scope,
                        ret_ctx,
                        &mut steps,
                    );
                    lty.tags = lty.tags.union(&cur_pc);
                    if assert_bare_bool_exprs && lty.ty == Ty::Bool {
                        let assert_msg = self.format_assert_message(
                            &format!("example assertion failed in `{spec_name}`"),
                            e.span,
                        );
                        let show_values = lty.tags.is_empty() && cur_pc.is_empty();
                        steps.push(BlockStep::Effect(
                            LTy::new(Ty::Unit, cur_pc.clone()),
                            ExecExpr::Assert {
                                cond: Box::new(ex),
                                message: assert_msg,
                                show_values,
                            },
                        ));
                    } else if want_val {
                        match tail {
                            BlockTail::Value => {
                                final_lty = lty;
                                steps.push(BlockStep::Final(ex));
                            }
                            BlockTail::ValueAndState(_) => {
                                if matches!(expected_ret, Some(Ty::Unit)) {
                                    final_lty = LTy::new(Ty::Unit, lty.tags.clone());
                                    steps.push(BlockStep::Effect(lty, ex));
                                } else {
                                    final_lty = lty;
                                    let tmp = self.fresh("br_val");
                                    steps.push(BlockStep::Bind(tmp.clone(), final_lty.clone(), ex));
                                    branch_val_var = Some(tmp);
                                }
                            }
                            BlockTail::StateTuple(_) => steps.push(BlockStep::Effect(lty, ex)),
                        }
                    } else {
                        steps.push(BlockStep::Effect(lty, ex));
                    }
                }
            }
        }

        match tail {
            BlockTail::Value => {}
            BlockTail::StateTuple(names) => {
                steps.push(BlockStep::Final(build_var_tuple(names)));
            }
            BlockTail::ValueAndState(names) => {
                let val_ex =
                    branch_val_var.map_or_else(|| ExecExpr::Lit(Literal::Unit), ExecExpr::Var);
                steps.push(BlockStep::Final(build_val_and_var_tuple(val_ex, names)));
            }
        }

        let folded = self.fold_block_steps(steps);
        (folded, final_lty)
    }

    /// Evaluate an expression inside a statement block, propagating:
    /// 1. Mutable `var` assignments made inside `if ... end` and `case ... end` blocks back into
    ///    `env` and `steps` (value + branch-PC sensitivity tags), and
    /// 2. Any early-exit PC taint (`return`, `or_return`, `try`, `break`, `continue`) into `cur_pc`.
    #[expect(
        clippy::too_many_arguments,
        reason = "block-level expression checker merges branch var mutations and control-flow pc"
    )]
    fn check_expr_in_block(
        &mut self,
        expr: &Expr,
        env: &mut HashMap<Ident, VarBinding>,
        expected: Option<&Ty>,
        cur_pc: &mut TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
        steps: &mut Vec<BlockStep>,
    ) -> (ExecExpr, LTy) {
        self.flow_stack.push(FlowState::default());
        let (out_ex, out_lty) = match &expr.kind {
            ExprKind::IfBlock {
                cond,
                then_body,
                else_ifs,
                else_body,
            } => {
                let written =
                    collect_mutated_outer_vars_if(then_body, else_ifs, else_body.as_ref(), env);
                let mut branch_envs = Vec::new();
                let (if_ex, if_lty) = self.check_if_block_with_state(
                    cond,
                    then_body,
                    else_ifs,
                    else_body.as_ref(),
                    env,
                    expected,
                    cur_pc,
                    scope,
                    ret_ctx,
                    &written,
                    &mut branch_envs,
                );
                if written.is_empty() {
                    (if_ex, if_lty)
                } else {
                    merge_branch_mut_vars(env, &written, &branch_envs, &if_lty.tags);
                    let res_tmp = self.fresh("if_res");
                    let mut tup_ltys = Vec::with_capacity(1 + written.len());
                    tup_ltys.push(if_lty.clone());
                    for v in &written {
                        tup_ltys.push(
                            env.get(v)
                                .map_or_else(|| LTy::public(Ty::Unit), |b| b.lty.clone()),
                        );
                    }
                    steps.push(BlockStep::Bind(
                        res_tmp.clone(),
                        LTy::new(Ty::Tuple(tup_ltys), if_lty.tags.clone()),
                        if_ex,
                    ));
                    for (i, v) in written.iter().enumerate() {
                        let vlty = env
                            .get(v)
                            .map_or_else(|| LTy::public(Ty::Unit), |b| b.lty.clone());
                        steps.push(BlockStep::Bind(
                            v.clone(),
                            vlty,
                            ExecExpr::Proj {
                                tup: Box::new(ExecExpr::Var(res_tmp.clone())),
                                idx: BigInt::from(i + 1),
                            },
                        ));
                    }
                    (
                        ExecExpr::Proj {
                            tup: Box::new(ExecExpr::Var(res_tmp)),
                            idx: BigInt::ZERO,
                        },
                        if_lty,
                    )
                }
            }
            ExprKind::Case { scrut, lines } => {
                let written = collect_mutated_outer_vars_case(lines, env);
                let mut arm_envs = Vec::new();
                let (case_ex, case_lty) = self.check_case_with_state(
                    scrut,
                    lines,
                    expr.span,
                    env,
                    expected,
                    cur_pc,
                    scope,
                    ret_ctx,
                    &written,
                    &mut arm_envs,
                );
                if written.is_empty() {
                    (case_ex, case_lty)
                } else {
                    merge_branch_mut_vars(env, &written, &arm_envs, &case_lty.tags);
                    let res_tmp = self.fresh("case_res");
                    let mut tup_ltys = Vec::with_capacity(1 + written.len());
                    tup_ltys.push(case_lty.clone());
                    for v in &written {
                        tup_ltys.push(
                            env.get(v)
                                .map_or_else(|| LTy::public(Ty::Unit), |b| b.lty.clone()),
                        );
                    }
                    steps.push(BlockStep::Bind(
                        res_tmp.clone(),
                        LTy::new(Ty::Tuple(tup_ltys), case_lty.tags.clone()),
                        case_ex,
                    ));
                    for (i, v) in written.iter().enumerate() {
                        let vlty = env
                            .get(v)
                            .map_or_else(|| LTy::public(Ty::Unit), |b| b.lty.clone());
                        steps.push(BlockStep::Bind(
                            v.clone(),
                            vlty,
                            ExecExpr::Proj {
                                tup: Box::new(ExecExpr::Var(res_tmp.clone())),
                                idx: BigInt::from(i + 1),
                            },
                        ));
                    }
                    (
                        ExecExpr::Proj {
                            tup: Box::new(ExecExpr::Var(res_tmp)),
                            idx: BigInt::ZERO,
                        },
                        case_lty,
                    )
                }
            }
            _ => self.check_expr(expr, env, expected, cur_pc, scope, ret_ctx),
        };
        let sub_flow = self.flow_stack.pop().unwrap_or_default();
        if let Some(parent) = self.flow_stack.last_mut() {
            parent.merge_from(&sub_flow);
        }
        *cur_pc = cur_pc
            .union(&sub_flow.ret_exit_pc)
            .union(&sub_flow.break_pc)
            .union(&sub_flow.continue_pc);
        (out_ex, out_lty)
    }

    fn capture_active_loop_vars(&self, env: &HashMap<Ident, VarBinding>) -> Vec<ExecExpr> {
        if let Some(active) = self.loop_state_stack.last() {
            return active.iter().map(|n| ExecExpr::Var(n.clone())).collect();
        }
        let mut names: Vec<&String> = env
            .iter()
            .filter(|(_, b)| b.mutable)
            .map(|(k, _)| k)
            .collect();
        names.sort();
        names
            .into_iter()
            .map(|n| ExecExpr::Var(n.clone()))
            .collect()
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "loop guard checking updates both jump pc and post-guard block pc"
    )]
    fn check_loop_guard(
        &mut self,
        guard: Option<&Expr>,
        env: &mut HashMap<Ident, VarBinding>,
        cur_pc: &mut TagSet,
        jmp_pc: &mut TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
        steps: &mut Vec<BlockStep>,
    ) -> Option<ExecExpr> {
        let g = guard?;
        let (gex, glty) =
            self.check_expr_in_block(g, env, Some(&Ty::Bool), cur_pc, scope, ret_ctx, steps);
        if glty.ty != Ty::Bool {
            self.diags.push(
                Diagnostic::error(DiagCode::TypeError, "loop guard must evaluate to `Bool`")
                    .with_span(g.span),
            );
        }
        let g_tags = glty.effective_tags();
        *jmp_pc = jmp_pc.union(&g_tags);
        *cur_pc = cur_pc.union(&g_tags);
        Some(gex)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "assignment lowering carries block state and typing context"
    )]
    fn lower_assign_stmt(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        env: &mut HashMap<Ident, VarBinding>,
        cur_pc: &mut TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
        steps: &mut Vec<BlockStep>,
    ) {
        let mut expected_rhs = if let ExprKind::Ident(name) = &lhs.kind
            && let Some(prev) = env.get(name)
            && prev.mutable
            && !is_unresolved_list(&prev.lty.ty)
        {
            Some(prev.lty.ty.clone())
        } else {
            None
        };
        let (mut rhs_ex, mut rhs_lty) = self.check_expr_in_block(
            rhs,
            env,
            expected_rhs.take().as_ref(),
            cur_pc,
            scope,
            ret_ctx,
            steps,
        );
        rhs_lty.tags = rhs_lty.tags.union(cur_pc);
        match &lhs.kind {
            ExprKind::Ident(name) => {
                let was_mut = env.get(name).is_some_and(|b| b.mutable);
                if let Some(prev) = env.get_mut(name).cloned()
                    && prev.mutable
                {
                    let merged_tags = prev.lty.tags.union(&rhs_lty.tags);
                    if is_unresolved_list(&prev.lty.ty) && matches!(rhs_lty.ty, Ty::List(_)) {
                        let new_ty = distribute_tags_into_container_ty(&rhs_lty.ty, &merged_tags);
                        if let Some(slot) = env.get_mut(name) {
                            slot.lty = LTy::new(new_ty, merged_tags);
                        }
                    } else {
                        let merged_inner_ty =
                            if self.types_compat_no_diag(&prev.lty.ty, &rhs_lty.ty) {
                                union_ty_tags(&prev.lty.ty, &rhs_lty.ty)
                            } else {
                                prev.lty.ty.clone()
                            };
                        let target_ty =
                            distribute_tags_into_container_ty(&merged_inner_ty, &merged_tags);
                        let target = LTy::new(target_ty, merged_tags.clone());
                        rhs_ex = self.coerce_expr(
                            rhs_ex,
                            &rhs_lty,
                            &target,
                            rhs.span,
                            &format!("assignment to `var {name}`"),
                        );
                        rhs_lty = target.clone();
                        if let Some(slot) = env.get_mut(name) {
                            slot.lty = target;
                        }
                    }
                } else {
                    env.insert(
                        name.clone(),
                        VarBinding {
                            lty: rhs_lty.clone(),
                            mutable: was_mut,
                        },
                    );
                }
                steps.push(BlockStep::Bind(name.clone(), rhs_lty, rhs_ex));
            }
            ExprKind::Underscore => {
                steps.push(BlockStep::Effect(rhs_lty, rhs_ex));
            }
            ExprKind::Tuple(elems) => {
                let tmp = self.fresh("tup");
                let elem_ltys = match &rhs_lty.ty {
                    Ty::Tuple(ts) if ts.len() == elems.len() => ts.clone(),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!("cannot destructure non-tuple into {}-tuple", elems.len()),
                            )
                            .with_span(lhs.span),
                        );
                        vec![LTy::public(Ty::Unit); elems.len()]
                    }
                };
                steps.push(BlockStep::Bind(tmp.clone(), rhs_lty.clone(), rhs_ex));
                for (i, (el, el_lty)) in elems.iter().zip(elem_ltys).enumerate() {
                    let proj = ExecExpr::Proj {
                        tup: Box::new(ExecExpr::Var(tmp.clone())),
                        idx: BigInt::from(i),
                    };
                    let tagged_el =
                        LTy::new(el_lty.ty, el_lty.tags.union(&rhs_lty.tags).union(cur_pc));
                    match &el.kind {
                        ExprKind::Ident(n) => {
                            let was_mut = env.get(n).is_some_and(|b| b.mutable);
                            if let Some(prev) = env.get_mut(n)
                                && prev.mutable
                            {
                                let merged_tags = prev.lty.tags.union(&tagged_el.tags);
                                if is_unresolved_list(&prev.lty.ty)
                                    && matches!(tagged_el.ty, Ty::List(_))
                                {
                                    prev.lty = LTy::new(tagged_el.ty.clone(), merged_tags);
                                } else {
                                    prev.lty.tags = merged_tags;
                                }
                            } else {
                                env.insert(
                                    n.clone(),
                                    VarBinding {
                                        lty: tagged_el.clone(),
                                        mutable: was_mut,
                                    },
                                );
                            }
                            steps.push(BlockStep::Bind(n.clone(), tagged_el, proj));
                        }
                        ExprKind::Underscore => {}
                        _ => {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    "unsupported tuple destructuring target",
                                )
                                .with_span(el.span),
                            );
                        }
                    }
                }
            }
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "assignment target must be a variable or tuple of variables",
                    )
                    .with_span(lhs.span),
                );
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "for-loop lowering runs monotone fixpoint sensitivity analysis and preserves loop-carried state"
    )]
    fn lower_for_stmt(
        &mut self,
        target: &ast::ForTarget,
        iter: &Expr,
        body: &[Stmt],
        env: &mut HashMap<Ident, VarBinding>,
        cur_pc: &mut TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
        steps: &mut Vec<BlockStep>,
    ) {
        let (iter_ex, iter_lty) =
            self.check_expr_in_block(iter, env, None, cur_pc, scope, ret_ctx, steps);
        let loop_pc = cur_pc.union(&iter_lty.tags);
        let (list_ex, elem_lty, base_loop_pc) = match &iter_lty.ty {
            Ty::List(el) => (iter_ex, el.as_ref().clone(), loop_pc),
            Ty::Map { key, val } if matches!(target, ast::ForTarget::Tuple(parts, _) if parts.len() == 2) => {
                (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::Ext(Box::new(ExtPrimOp::MapEntries))),
                        args: vec![iter_ex],
                    },
                    LTy::public(Ty::Tuple(vec![key.as_ref().clone(), val.as_ref().clone()])),
                    loop_pc,
                )
            }
            Ty::Table(tt) => {
                let row_ty_name = self.register_table_row_type(tt);
                let row_lty = LTy::new(Ty::Data(row_ty_name.clone()), tt.row_tags.clone());
                let extra = loop_pc.union(&tt.row_tags);
                (
                    ExecExpr::Prim {
                        op: ExecPrimOp::TableRowsToList(row_ty_name),
                        args: vec![iter_ex],
                    },
                    row_lty,
                    extra,
                )
            }
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`for ... in ...` requires a `List`, a `Table`, or a two-part tuple target and a `Map`",
                    )
                    .with_span(iter.span),
                );
                (iter_ex, LTy::public(Ty::Unit), loop_pc)
            }
        };

        let item_var = match target {
            ast::ForTarget::Name(n) => n.name.clone(),
            ast::ForTarget::Wildcard(_) => self.fresh("ignored"),
            ast::ForTarget::Tuple(_, _) => self.fresh("for_tup"),
        };

        let mut state_names: Vec<Ident> = env
            .iter()
            .filter(|(_, b)| b.mutable)
            .map(|(k, _)| k.clone())
            .collect();
        state_names.sort();

        // Monotone fixpoint over `(cur_loop_pc, mutable var tags)` so cross-iteration flows
        // (`b = a; a = secret`) and guarded `break if secret` taint all modified loop vars!
        let diag_mark = self.diags.len();
        let warn_mark = self.warnings.len();
        let mut cur_loop_pc = base_loop_pc;
        let mut working_env = env.clone();
        let mut final_body = ExecExpr::Lit(Literal::Unit);
        let mut final_loop_flow = FlowState::default();

        self.loop_state_stack.push(state_names.clone());
        for iter_idx in 0..MAX_LOOP_FIXPOINT_ITERS {
            self.diags.truncate(diag_mark);
            self.warnings.truncate(warn_mark);
            let mut body_env = working_env.clone();
            body_env.insert(
                item_var.clone(),
                VarBinding {
                    lty: elem_lty.clone(),
                    mutable: false,
                },
            );
            let mut prefix_steps = Vec::new();
            if let ast::ForTarget::Tuple(parts, _) = target
                && let Ty::Tuple(ts) = &elem_lty.ty
            {
                for (i, (pt, tlty)) in parts.iter().zip(ts).enumerate() {
                    if let ast::ForTarget::Name(n) = pt {
                        body_env.insert(
                            n.name.clone(),
                            VarBinding {
                                lty: tlty.clone(),
                                mutable: false,
                            },
                        );
                        prefix_steps.push(BlockStep::Bind(
                            n.name.clone(),
                            tlty.clone(),
                            ExecExpr::Proj {
                                tup: Box::new(ExecExpr::Var(item_var.clone())),
                                idx: BigInt::from(i),
                            },
                        ));
                    }
                }
            }

            self.flow_stack.push(FlowState::default());
            let (body_ex, _) = self.check_block_inner(
                body,
                &mut body_env,
                None,
                &cur_loop_pc,
                scope,
                ret_ctx,
                BlockTail::StateTuple(&state_names),
                prefix_steps,
                false,
                "",
            );
            let loop_flow = self.flow_stack.pop().unwrap_or_default();

            let mut changed = false;
            let next_pc = cur_loop_pc
                .union(&loop_flow.break_pc)
                .union(&loop_flow.ret_exit_pc);
            if next_pc != cur_loop_pc {
                cur_loop_pc = next_pc;
                changed = true;
            }
            if merge_loop_mut_vars(&mut working_env, &body_env, &state_names) {
                changed = true;
            }

            final_body = body_ex;
            final_loop_flow = loop_flow;
            if !changed || iter_idx + 1 == MAX_LOOP_FIXPOINT_ITERS {
                break;
            }
        }
        self.loop_state_stack.pop();

        let state_vars = commit_loop_mut_vars(env, &working_env, &state_names);
        if let Some(parent_flow) = self.flow_stack.last_mut() {
            parent_flow.ret_tags = parent_flow.ret_tags.union(&final_loop_flow.ret_tags);
            parent_flow.ret_exit_pc = parent_flow.ret_exit_pc.union(&final_loop_flow.ret_exit_pc);
        }
        *cur_pc = cur_pc.union(&final_loop_flow.ret_exit_pc);

        steps.push(BlockStep::Loop(Box::new(LoopStep::For {
            item_var,
            iter_expr: list_ex,
            state_vars,
            body: final_body,
        })));
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "while-loop lowering runs monotone fixpoint analysis across condition and body"
    )]
    fn lower_while_stmt(
        &mut self,
        cond: &Expr,
        body: &[Stmt],
        env: &mut HashMap<Ident, VarBinding>,
        cur_pc: &mut TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
        steps: &mut Vec<BlockStep>,
    ) {
        let mut state_names: Vec<Ident> = env
            .iter()
            .filter(|(_, b)| b.mutable)
            .map(|(k, _)| k.clone())
            .collect();
        state_names.sort();

        let diag_mark = self.diags.len();
        let warn_mark = self.warnings.len();
        let mut cur_loop_pc = cur_pc.clone();
        let mut working_env = env.clone();
        let mut final_cond = ExecExpr::Lit(Literal::Bool(false));
        let mut final_body = ExecExpr::Lit(Literal::Unit);
        let mut final_loop_flow = FlowState::default();

        self.loop_state_stack.push(state_names.clone());
        for iter_idx in 0..MAX_LOOP_FIXPOINT_ITERS {
            self.diags.truncate(diag_mark);
            self.warnings.truncate(warn_mark);
            let (cond_ex, cond_lty) = self.check_expr(
                cond,
                &working_env,
                Some(&Ty::Bool),
                &cur_loop_pc,
                scope,
                ret_ctx,
            );
            if cond_lty.ty != Ty::Bool {
                self.diags.push(
                    Diagnostic::error(DiagCode::TypeError, "`while` condition must be `Bool`")
                        .with_span(cond.span),
                );
            }
            let iter_pc = cur_loop_pc.union(&cond_lty.tags);
            let mut body_env = working_env.clone();

            self.flow_stack.push(FlowState::default());
            let (body_ex, _) = self.check_block_inner(
                body,
                &mut body_env,
                None,
                &iter_pc,
                scope,
                ret_ctx,
                BlockTail::StateTuple(&state_names),
                Vec::new(),
                false,
                "",
            );
            let loop_flow = self.flow_stack.pop().unwrap_or_default();

            let mut changed = false;
            let next_pc = iter_pc
                .union(&loop_flow.break_pc)
                .union(&loop_flow.ret_exit_pc);
            if next_pc != cur_loop_pc {
                cur_loop_pc = next_pc;
                changed = true;
            }
            if merge_loop_mut_vars(&mut working_env, &body_env, &state_names) {
                changed = true;
            }

            final_cond = cond_ex;
            final_body = body_ex;
            final_loop_flow = loop_flow;
            if !changed || iter_idx + 1 == MAX_LOOP_FIXPOINT_ITERS {
                break;
            }
        }
        self.loop_state_stack.pop();

        let state_vars = commit_loop_mut_vars(env, &working_env, &state_names);
        if let Some(parent_flow) = self.flow_stack.last_mut() {
            parent_flow.ret_tags = parent_flow.ret_tags.union(&final_loop_flow.ret_tags);
            parent_flow.ret_exit_pc = parent_flow.ret_exit_pc.union(&final_loop_flow.ret_exit_pc);
        }
        *cur_pc = cur_pc.union(&final_loop_flow.ret_exit_pc);

        steps.push(BlockStep::Loop(Box::new(LoopStep::While {
            cond: final_cond,
            state_vars,
            body: final_body,
        })));
    }

    fn fold_block_steps(&mut self, steps: Vec<BlockStep>) -> ExecExpr {
        let mut acc = ExecExpr::Lit(Literal::Unit);
        for step in steps.into_iter().rev() {
            match step {
                BlockStep::Final(e) => acc = e,
                BlockStep::Bind(name, lty, mut bound) => {
                    if matches!(
                        bound,
                        ExecExpr::Jump { .. } | ExecExpr::Stop { .. } | ExecExpr::Fail(_)
                    ) {
                        // Unconditional control transfer makes `acc` unreachable; keep jump in tail position.
                        acc = bound;
                    } else if expr_has_any_jump(&bound) {
                        // Lower conditional early exits (`if { return }`, `or_return`, `try`, etc.)
                        // via a Core IR tail-position `Join` continuation so `no_free_jumps` holds!
                        let cont_lbl = self.fresh("cont");
                        rewrite_tail_to_jump(&mut bound, &cont_lbl);
                        acc = ExecExpr::Join {
                            label: cont_lbl,
                            params: vec![(name, lty)],
                            rhs: Box::new(acc),
                            body: Box::new(bound),
                        };
                    } else {
                        acc = ExecExpr::LetE {
                            name,
                            lty,
                            bound: Box::new(bound),
                            body: Box::new(acc),
                        };
                    }
                }
                BlockStep::Effect(lty, mut e) => {
                    if matches!(
                        e,
                        ExecExpr::Jump { .. } | ExecExpr::Stop { .. } | ExecExpr::Fail(_)
                    ) || (matches!(acc, ExecExpr::Lit(Literal::Unit)) && lty.ty == Ty::Unit)
                    {
                        acc = e;
                    } else if expr_has_any_jump(&e) {
                        let cont_lbl = self.fresh("cont");
                        let tmp = self.fresh("seq");
                        rewrite_tail_to_jump(&mut e, &cont_lbl);
                        acc = ExecExpr::Join {
                            label: cont_lbl,
                            params: vec![(tmp, lty)],
                            rhs: Box::new(acc),
                            body: Box::new(e),
                        };
                    } else {
                        let tmp = self.fresh("seq");
                        acc = ExecExpr::LetE {
                            name: tmp,
                            lty,
                            bound: Box::new(e),
                            body: Box::new(acc),
                        };
                    }
                }
                BlockStep::Loop(lp) => match *lp {
                    LoopStep::For {
                        item_var,
                        iter_expr,
                        state_vars,
                        body,
                    } => {
                        acc = ExecExpr::ForLoop {
                            item_var,
                            iter_expr: Box::new(iter_expr),
                            state_vars,
                            body: Box::new(body),
                            after: Box::new(acc),
                        };
                    }
                    LoopStep::While {
                        cond,
                        state_vars,
                        body,
                    } => {
                        acc = ExecExpr::WhileLoop {
                            cond: Box::new(cond),
                            state_vars,
                            body: Box::new(body),
                            after: Box::new(acc),
                        };
                    }
                },
            }
        }
        acc
    }

    fn register_table_row_type(&mut self, tt: &TableTy) -> Ident {
        let name = format!("{TY_TABLE_ROW_PREFIX}{}", self.table_row_schemas.len() + 1);
        self.table_row_schemas.insert(name.clone(), tt.clone());
        name
    }

    fn display_layouts(&self) -> HashMap<Ident, StructLayout> {
        let mut layouts = HashMap::new();
        for (name, tt) in &self.table_row_schemas {
            let row_tags = tt.row_tags.union(&tt.order_tags);
            layouts.insert(
                name.clone(),
                StructLayout {
                    name: String::new(),
                    field_names: tt.cols.iter().map(|c| c.name.clone()).collect(),
                    field_ltys: tt
                        .cols
                        .iter()
                        .map(|c| LTy::new(c.ty.to_ty(), c.tags.union(&row_tags)))
                        .collect(),
                },
            );
        }
        for data in self.enums.values() {
            for ctor in data.ctors.iter().filter(|c| !c.fields.is_empty()) {
                layouts.insert(
                    enum_ctor_layout_key(&data.name, &ctor.name),
                    StructLayout {
                        name: ctor.name.clone(),
                        field_names: Vec::new(),
                        field_ltys: ctor.fields.clone(),
                    },
                );
            }
        }
        layouts
    }

    // -----------------------------------------------------------------------
    // Expression Checking & Lowering
    // -----------------------------------------------------------------------

    fn check_expr(
        &mut self,
        expr: &Expr,
        env: &HashMap<Ident, VarBinding>,
        expected: Option<&Ty>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        match &expr.kind {
            ExprKind::Int(raw) => self.check_int_lit(raw, expected, expr.span),
            ExprKind::Decimal(raw) => self.check_decimal_lit(raw, expected, expr.span),
            ExprKind::Date(raw) => match parse_iso_date(raw) {
                Ok(days) => (ExecExpr::Lit(Literal::date(days)), LTy::public(Ty::Date)),
                Err(e) => {
                    self.diags.push(
                        Diagnostic::error(DiagCode::TypeError, e.message).with_span(expr.span),
                    );
                    (ExecExpr::Lit(Literal::date(0i64)), LTy::public(Ty::Date))
                }
            },
            ExprKind::Timestamp(raw) => match parse_iso_timestamp(raw) {
                Ok(us) => (
                    ExecExpr::Lit(Literal::timestamp(us)),
                    LTy::public(Ty::Timestamp),
                ),
                Err(e) => {
                    self.diags.push(
                        Diagnostic::error(DiagCode::TypeError, e.message).with_span(expr.span),
                    );
                    (
                        ExecExpr::Lit(Literal::timestamp(0i64)),
                        LTy::public(Ty::Timestamp),
                    )
                }
            },
            ExprKind::Text { value, .. } => (
                ExecExpr::Lit(Literal::Text(value.clone())),
                LTy::public(Ty::Text),
            ),
            ExprKind::InterpText { parts, .. } => {
                self.check_interp_text(parts, env, pc, scope, ret_ctx)
            }
            ExprKind::Atom(a) => (
                ExecExpr::Lit(Literal::Text(format!(":{a}"))),
                LTy::public(Ty::Text),
            ),
            ExprKind::Bool(b) => (ExecExpr::Lit(Literal::Bool(*b)), LTy::public(Ty::Bool)),
            ExprKind::None => check_none_literal(expected),
            ExprKind::Ident(name) => {
                if let Some(b) = env.get(name) {
                    (ExecExpr::Var(name.clone()), b.lty.clone())
                } else if let Some(const_name) = self.resolve_scoped_const_name(name)
                    && let Some(c) = self.consts.get(&const_name)
                {
                    (ExecExpr::ConstRef(const_name.clone()), c.lty.clone())
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::ResolveError,
                            format!("unknown identifier `{name}`"),
                        )
                        .with_span(expr.span),
                    );
                    (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit))
                }
            }
            ExprKind::CapName(name) => {
                if name == "Unit" {
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                }
                if name == "None" && self.scoped_enum_ctor("None").is_none() {
                    return check_none_literal(expected);
                }
                if let Some((enum_name, idx)) = self.scoped_enum_ctor(name) {
                    let fields_len = self
                        .enums
                        .get(&enum_name)
                        .and_then(|d| d.ctors.get(idx))
                        .map_or(0, |c| c.fields.len());
                    if fields_len == 0 {
                        return (
                            ExecExpr::Ctor {
                                type_name: enum_name.clone(),
                                ctor_name: name.clone(),
                                args: Vec::new(),
                            },
                            LTy::new(Ty::Data(enum_name), pc.clone()),
                        );
                    }
                } else if self.resolved.modules[self.current_mod_idx]
                    .module
                    .header
                    .uses
                    .iter()
                    .filter_map(|usage| self.module_idx_for_use(usage))
                    .any(|module| self.ctor_to_enum.contains_key(&self.type_key(module, name)))
                {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::ResolveError,
                            format!("constructor `{name}` is not in scope"),
                        )
                        .with_span(expr.span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                }
                (
                    ExecExpr::Lit(Literal::Text(name.clone())),
                    LTy::public(Ty::Text),
                )
            }
            ExprKind::Underscore | ExprKind::DotField(_) | ExprKind::DotSelf => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "column/self shorthand (`.` / `.col`) is only valid inside a table pipeline or `schema`/`promise` clause",
                    )
                    .with_span(expr.span),
                );
                (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit))
            }
            ExprKind::Paren(inner) => self.check_expr(inner, env, expected, pc, scope, ret_ctx),
            ExprKind::Tuple(elems) => {
                let exp_elems = match expected {
                    Some(Ty::Tuple(ts)) if ts.len() == elems.len() => Some(ts),
                    _ => None,
                };
                let mut exs = Vec::with_capacity(elems.len());
                let mut ltys = Vec::with_capacity(elems.len());
                for (i, e) in elems.iter().enumerate() {
                    let e_exp = exp_elems.and_then(|ts| ts.get(i));
                    let (mut ex, mut lty) =
                        self.check_expr(e, env, e_exp.map(|l| &l.ty), pc, scope, ret_ctx);
                    if let Some(el_exp) = e_exp {
                        let widened =
                            LTy::new(el_exp.ty.clone(), el_exp.tags.union(&lty.tags).union(pc));
                        if self.types_compat_no_diag(&lty.ty, &widened.ty) && lty.ty != widened.ty {
                            ex = self.coerce_expr(ex, &lty, &widened, e.span, "tuple element");
                            lty = widened;
                        }
                    }
                    exs.push(ex);
                    ltys.push(lty);
                }
                (ExecExpr::Tuple(exs), LTy::new(Ty::Tuple(ltys), pc.clone()))
            }
            ExprKind::List(elems) => {
                let exp_elem = match expected {
                    Some(Ty::List(el)) => Some(el.as_ref().clone()),
                    _ => None,
                };
                if elems.is_empty() {
                    let elem_lty = exp_elem.unwrap_or_else(|| {
                        LTy::public(Ty::Data(TY_UNRESOLVED_LIST_ELEM.to_string()))
                    });
                    return (
                        ExecExpr::Prim {
                            op: ExecPrimOp::Core(PrimOp::ListLit(elem_lty.clone())),
                            args: Vec::new(),
                        },
                        LTy::new(Ty::List(Box::new(elem_lty)), pc.clone()),
                    );
                }
                let mut exs = Vec::with_capacity(elems.len());
                let has_expected = exp_elem.is_some();
                let mut inferred_elem: Option<LTy> = exp_elem;
                for e in elems {
                    let hint = inferred_elem.as_ref().map(|l| &l.ty);
                    let (ex, lty) = self.check_expr(e, env, hint, pc, scope, ret_ctx);
                    inferred_elem = Some(match inferred_elem {
                        None => lty.clone(),
                        Some(prev) => {
                            if is_unresolved_list(&lty.ty) && matches!(prev.ty, Ty::List(_)) {
                                LTy::new(prev.ty, prev.tags.union(&lty.tags))
                            } else if is_unresolved_list(&prev.ty) && matches!(lty.ty, Ty::List(_))
                            {
                                LTy::new(lty.ty.clone(), prev.tags.union(&lty.tags))
                            } else if let (Ty::Option(p_in), Ty::Option(c_in)) = (&prev.ty, &lty.ty)
                                && is_unresolved_empty(p_in)
                            {
                                LTy::new(Ty::Option(c_in.clone()), prev.tags.union(&lty.tags))
                            } else if let (Ty::Option(_p_in), Ty::Option(c_in)) =
                                (&prev.ty, &lty.ty)
                                && is_unresolved_empty(c_in)
                            {
                                LTy::new(prev.ty, prev.tags.union(&lty.tags))
                            } else if let Ty::Option(inner) = &prev.ty
                                && (is_unresolved_empty(inner)
                                    || self.types_compat_no_diag(&lty.ty, inner))
                            {
                                let inner = if is_unresolved_empty(inner) {
                                    lty.ty.clone()
                                } else {
                                    union_ty_tags(inner, &lty.ty)
                                };
                                LTy::new(Ty::Option(Box::new(inner)), prev.tags.union(&lty.tags))
                            } else if !has_expected
                                && let Ty::Option(inner) = &lty.ty
                                && (is_unresolved_empty(inner)
                                    || self.types_compat_no_diag(&prev.ty, inner))
                            {
                                LTy::new(
                                    Ty::Option(Box::new(union_ty_tags(&prev.ty, inner))),
                                    prev.tags.union(&lty.tags),
                                )
                            } else if self.types_compat_no_diag(&lty.ty, &prev.ty) {
                                LTy::new(
                                    union_ty_tags(&prev.ty, &lty.ty),
                                    prev.tags.union(&lty.tags),
                                )
                            } else {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        format!(
                                            "list literal elements must all have the same type: expected `{:?}`, found `{:?}`",
                                            prev.ty, lty.ty
                                        ),
                                    )
                                    .with_span(e.span),
                                );
                                LTy::new(prev.ty, prev.tags.union(&lty.tags))
                            }
                        }
                    });
                    exs.push((ex, lty, e.span));
                }
                let el = inferred_elem.unwrap_or_else(|| LTy::public(Ty::Unit));
                let exs = exs
                    .into_iter()
                    .map(|(ex, actual, span)| {
                        self.coerce_expr(ex, &actual, &el, span, "list literal element")
                    })
                    .collect();
                (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::ListLit(el.clone())),
                        args: exs,
                    },
                    LTy::new(Ty::List(Box::new(el)), pc.clone()),
                )
            }
            ExprKind::Map(entries) => {
                let (exp_k, exp_v) = match expected {
                    Some(Ty::Map { key, val }) => {
                        (Some(key.as_ref().clone()), Some(val.as_ref().clone()))
                    }
                    _ => (None, None),
                };
                if entries.is_empty() {
                    let k_lty = exp_k.unwrap_or_else(|| LTy::public(Ty::Text));
                    let v_lty =
                        exp_v.unwrap_or_else(|| LTy::public(Ty::Data(TY_UNRESOLVED_EMPTY.into())));
                    return (
                        ExecExpr::Prim {
                            op: ExecPrimOp::Core(PrimOp::MapLit {
                                key_lty: k_lty.clone(),
                                val_lty: if is_unresolved_empty(&v_lty.ty) {
                                    LTy::public(Ty::Unit)
                                } else {
                                    v_lty.clone()
                                },
                            }),
                            args: Vec::new(),
                        },
                        LTy::new(
                            Ty::Map {
                                key: Box::new(k_lty),
                                val: Box::new(v_lty),
                            },
                            pc.clone(),
                        ),
                    );
                }
                let mut k_opt = exp_k;
                let mut v_opt = exp_v;
                let mut args = Vec::with_capacity(entries.len() * 2);
                for (k, v) in entries {
                    let khint = k_opt.as_ref().map(|l| &l.ty);
                    // Map keys written as bare identifiers (`{requests: 0}`) are Text keys!
                    let (kex, klty) = match &k.kind {
                        ExprKind::Ident(s) | ExprKind::CapName(s) => (
                            ExecExpr::Lit(Literal::Text(s.clone())),
                            LTy::public(Ty::Text),
                        ),
                        _ => self.check_expr(k, env, khint, pc, scope, ret_ctx),
                    };
                    if !crate::core::check::is_equatable_ty(&klty.ty) {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!("map key type `{:?}` does not support equality", klty.ty),
                            )
                            .with_span(k.span),
                        );
                    }
                    let vhint = v_opt.as_ref().map(|l| &l.ty);
                    let (vex, vlty) = self.check_expr(v, env, vhint, pc, scope, ret_ctx);
                    k_opt = Some(match k_opt {
                        None => klty,
                        Some(prev) => {
                            if !self.types_compat_no_diag(&klty.ty, &prev.ty) {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        format!(
                                            "map literal keys must all have the same type: expected `{:?}`, found `{:?}`",
                                            prev.ty, klty.ty
                                        ),
                                    )
                                    .with_span(k.span),
                                );
                            }
                            LTy::new(
                                union_ty_tags(&prev.ty, &klty.ty),
                                prev.tags.union(&klty.tags),
                            )
                        }
                    });
                    v_opt = Some(match v_opt {
                        None => vlty,
                        Some(prev) => {
                            if is_unresolved_list(&prev.ty) && matches!(vlty.ty, Ty::List(_)) {
                                LTy::new(vlty.ty, prev.tags.union(&vlty.tags))
                            } else if is_unresolved_list(&vlty.ty) && matches!(prev.ty, Ty::List(_))
                            {
                                LTy::new(prev.ty, prev.tags.union(&vlty.tags))
                            } else if self.types_compat_no_diag(&vlty.ty, &prev.ty) {
                                LTy::new(
                                    union_ty_tags(&prev.ty, &vlty.ty),
                                    prev.tags.union(&vlty.tags),
                                )
                            } else {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        format!(
                                            "map literal values must all have the same type: expected `{:?}`, found `{:?}`",
                                            prev.ty, vlty.ty
                                        ),
                                    )
                                    .with_span(v.span),
                                );
                                LTy::new(prev.ty, prev.tags.union(&vlty.tags))
                            }
                        }
                    });
                    args.push(kex);
                    args.push(vex);
                }
                let k_lty = k_opt.unwrap_or_else(|| LTy::public(Ty::Text));
                let v_lty = v_opt.unwrap_or_else(|| LTy::public(Ty::Unit));
                (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::MapLit {
                            key_lty: k_lty.clone(),
                            val_lty: v_lty.clone(),
                        }),
                        args,
                    },
                    LTy::new(
                        Ty::Map {
                            key: Box::new(k_lty),
                            val: Box::new(v_lty),
                        },
                        pc.clone(),
                    ),
                )
            }
            ExprKind::Unary { op, expr: inner } => {
                self.check_unary(*op, inner, expr.span, env, expected, pc, scope, ret_ctx)
            }
            ExprKind::Binary { op, lhs, rhs } => {
                self.check_binary(*op, lhs, rhs, expr.span, env, expected, pc, scope, ret_ctx)
            }
            ExprKind::Field { .. } | ExprKind::Call { .. } | ExprKind::Index { .. } => {
                self.check_postfix_chain(expr, env, expected, pc, scope, ret_ctx)
            }
            ExprKind::IfInline {
                cond,
                then_expr,
                else_ifs,
                else_expr,
            } => self.check_if_inline(
                cond, then_expr, else_ifs, else_expr, env, expected, pc, scope, ret_ctx,
            ),
            ExprKind::IfBlock {
                cond,
                then_body,
                else_ifs,
                else_body,
            } => {
                let mut ignored_envs = Vec::new();
                self.check_if_block_with_state(
                    cond,
                    then_body,
                    else_ifs,
                    else_body.as_ref(),
                    env,
                    expected,
                    pc,
                    scope,
                    ret_ctx,
                    &[],
                    &mut ignored_envs,
                )
            }
            ExprKind::Case { scrut, lines } => {
                let mut ignored_envs = Vec::new();
                self.check_case_with_state(
                    scrut,
                    lines,
                    expr.span,
                    env,
                    expected,
                    pc,
                    scope,
                    ret_ctx,
                    &[],
                    &mut ignored_envs,
                )
            }
            ExprKind::Lambda {
                params,
                ret_ty,
                body,
            } => {
                let fn_hint = match expected {
                    Some(Ty::Option(inner)) => Some(inner.as_ref()),
                    other => other,
                };
                let (expected_params, fn_pc, expected_ret) = match fn_hint {
                    Some(Ty::Fn {
                        params,
                        pc: expected_pc,
                        ret,
                    }) => (params.as_slice(), pc.union(expected_pc), Some(&ret.ty)),
                    _ => (&[][..], pc.clone(), None),
                };
                let mut lambda_env = env.clone();
                let mut param_names = HashSet::new();
                let mut lambda_params = Vec::with_capacity(params.len());
                for (idx, param) in params.iter().enumerate() {
                    let inferred = || {
                        expected_params
                            .get(idx)
                            .cloned()
                            .unwrap_or_else(|| LTy::public(Ty::Int))
                    };
                    let (name, lty) = match param {
                        ast::LambdaParam::Name(n) => (n.name.clone(), inferred()),
                        ast::LambdaParam::Typed(p) => {
                            (p.name.name.clone(), self.resolve_lty(&p.ty, &p.tags))
                        }
                        ast::LambdaParam::Wildcard(_) => (self.fresh("wild"), inferred()),
                    };
                    if !param_names.insert(name.clone()) {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!("duplicate closure parameter `{name}`"),
                            )
                            .with_span(expr.span),
                        );
                    }
                    lambda_env.insert(
                        name.clone(),
                        VarBinding {
                            lty: lty.clone(),
                            mutable: false,
                        },
                    );
                    lambda_params.push((name, lty));
                }
                let mut_captures = collect_captured_mut_vars_lambda(body, env, &param_names);
                if !mut_captures.is_empty() {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::PrivacyError,
                            format!(
                                "closure cannot capture mutable `var` binding(s) {mut_captures:?}"
                            ),
                        )
                        .with_span(expr.span),
                    );
                }
                let declared_ret = ret_ty
                    .as_ref()
                    .map(|r| self.resolve_lty(&r.ty, &r.tags).add_tags(&fn_pc));
                let expected_ret = declared_ret.as_ref().map(|lty| &lty.ty).or(expected_ret);
                let ret_label = self.fresh("lambda_ret");
                let lambda_ctx = Some((ret_label.as_str(), expected_ret));
                let outer_decl_ret =
                    std::mem::replace(&mut self.current_fn_declared_ret, declared_ret.clone());
                let outer_loops = std::mem::take(&mut self.loop_state_stack);
                let outer_flow = std::mem::take(&mut self.flow_stack);
                self.flow_stack.push(FlowState::default());
                let (mut body_expr, mut body_lty) = match body {
                    ast::LambdaBody::Expr(ex) => {
                        self.check_expr(ex, &lambda_env, expected_ret, &fn_pc, scope, lambda_ctx)
                    }
                    ast::LambdaBody::Block(stmts) => self.check_block(
                        stmts,
                        &mut lambda_env,
                        expected_ret,
                        &fn_pc,
                        scope,
                        lambda_ctx,
                    ),
                };
                let lambda_flow = self.flow_stack.pop().unwrap_or_default();
                self.flow_stack = outer_flow;
                self.loop_state_stack = outer_loops;
                self.current_fn_declared_ret = outer_decl_ret;
                body_lty.tags = body_lty.tags.union(&lambda_flow.ret_tags).union(&fn_pc);
                let ret = if let Some(declared) = declared_ret {
                    body_expr = self.coerce_expr(
                        body_expr,
                        &body_lty,
                        &declared,
                        expr.span,
                        "closure return value",
                    );
                    declared
                } else {
                    body_lty
                };
                if expr_jumps_to(&body_expr, &ret_label) {
                    let name = self.fresh("lambda_result");
                    body_expr = ExecExpr::Join {
                        label: ret_label,
                        params: vec![(name.clone(), ret.clone())],
                        rhs: Box::new(ExecExpr::Var(name)),
                        body: Box::new(body_expr),
                    };
                }
                let fn_ty = Ty::Fn {
                    params: lambda_params.iter().map(|(_, lty)| lty.clone()).collect(),
                    pc: fn_pc.clone(),
                    ret: Box::new(ret.clone()),
                };
                (
                    ExecExpr::Lam {
                        params: lambda_params,
                        pc: fn_pc,
                        ret,
                        body: Arc::new(body_expr),
                    },
                    LTy::new(fn_ty, pc.clone()),
                )
            }
            ExprKind::TableLit { headers, rows } => {
                self.check_table_lit(headers, rows, expr.span, env, expected, pc, scope, ret_ctx)
            }
        }
    }

    fn check_int_lit(&mut self, raw: &str, expected: Option<&Ty>, span: Span) -> (ExecExpr, LTy) {
        let cleaned: String = raw.chars().filter(|&c| c != '_').collect();
        let val: i64 = match cleaned.parse() {
            Ok(v) => v,
            Err(_) => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!("integer literal `{raw}` out of Int64 range"),
                    )
                    .with_span(span),
                );
                0
            }
        };
        match expected {
            Some(Ty::Decimal) => {
                let scaled = parse_decimal_bigint(&cleaned).unwrap_or(BigInt::ZERO);
                (
                    ExecExpr::Lit(Literal::Decimal(scaled)),
                    LTy::public(Ty::Decimal),
                )
            }
            Some(Ty::Float) => (
                ExecExpr::Lit(Literal::Float(Float64::from_f64(val as f64))),
                LTy::public(Ty::Float),
            ),
            _ => (ExecExpr::Lit(Literal::int(val)), LTy::public(Ty::Int)),
        }
    }

    fn check_decimal_lit(
        &mut self,
        raw: &str,
        expected: Option<&Ty>,
        span: Span,
    ) -> (ExecExpr, LTy) {
        let cleaned: String = raw.chars().filter(|&c| c != '_').collect();
        let has_exp = cleaned.contains('e') || cleaned.contains('E');
        let want_float = has_exp
            || matches!(expected, Some(Ty::Float))
            || matches!(expected, Some(Ty::Option(inner)) if matches!(inner.as_ref(), Ty::Float));
        if want_float {
            match cleaned.parse::<f64>() {
                Ok(f) => (
                    ExecExpr::Lit(Literal::Float(Float64::from_f64(f))),
                    LTy::public(Ty::Float),
                ),
                Err(_) => {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("invalid float literal `{raw}`"),
                        )
                        .with_span(span),
                    );
                    (
                        ExecExpr::Lit(Literal::Float(Float64::ZERO)),
                        LTy::public(Ty::Float),
                    )
                }
            }
        } else {
            match parse_decimal_bigint(&cleaned) {
                Ok(d) => (ExecExpr::Lit(Literal::Decimal(d)), LTy::public(Ty::Decimal)),
                Err(e) => {
                    self.diags
                        .push(Diagnostic::error(DiagCode::TypeError, e.message).with_span(span));
                    (
                        ExecExpr::Lit(Literal::Decimal(BigInt::ZERO)),
                        LTy::public(Ty::Decimal),
                    )
                }
            }
        }
    }

    fn check_interp_text(
        &mut self,
        parts: &[ast::InterpPart],
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        let mut acc: Option<ExecExpr> = None;
        let mut tags = TagSet::empty();
        for part in parts {
            let piece = match part {
                ast::InterpPart::Literal { value, .. } => {
                    if value.is_empty() {
                        continue;
                    }
                    ExecExpr::Lit(Literal::Text(value.clone()))
                }
                ast::InterpPart::Expr(ex) => {
                    let (e, lty) = self.check_expr(ex, env, None, pc, scope, ret_ctx);
                    tags = tags.union(&self.whole_value_tags(&lty));
                    if lty.ty == Ty::Text {
                        e
                    } else {
                        ExecExpr::Prim {
                            op: ExecPrimOp::ValToText,
                            args: vec![e],
                        }
                    }
                }
            };
            acc = Some(match acc {
                None => piece,
                Some(prev) => ExecExpr::Prim {
                    op: ExecPrimOp::Core(PrimOp::ConcatText),
                    args: vec![prev, piece],
                },
            });
        }
        (
            acc.unwrap_or_else(|| ExecExpr::Lit(Literal::Text(String::new()))),
            LTy::new(Ty::Text, tags),
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "unary expression checker propagates typing context"
    )]
    fn check_unary(
        &mut self,
        op: UnaryOp,
        inner: &Expr,
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        expected: Option<&Ty>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        match op {
            UnaryOp::Not => {
                let (e, lty) = self.check_expr(inner, env, Some(&Ty::Bool), pc, scope, ret_ctx);
                if lty.ty != Ty::Bool {
                    self.diags.push(
                        Diagnostic::error(DiagCode::TypeError, "`not` requires a `Bool` operand")
                            .with_span(span),
                    );
                }
                (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::NotBool),
                        args: vec![e],
                    },
                    LTy::new(Ty::Bool, lty.tags),
                )
            }
            UnaryOp::Neg => {
                let (e, lty) = self.check_expr(inner, env, expected, pc, scope, ret_ctx);
                let pop = match lty.ty {
                    Ty::Int => ExecPrimOp::Core(PrimOp::NegInt),
                    Ty::Decimal => ExecPrimOp::Core(PrimOp::NegDec),
                    Ty::Float => ExecPrimOp::NegFloat,
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "unary `-` requires a numeric operand",
                            )
                            .with_span(span),
                        );
                        ExecPrimOp::Core(PrimOp::NegInt)
                    }
                };
                (
                    ExecExpr::Prim {
                        op: pop,
                        args: vec![e],
                    },
                    lty,
                )
            }
            UnaryOp::Try => {
                let (e, lty) = self.check_expr(inner, env, None, pc, scope, ret_ctx);
                let (ok_ty, err_ty) = match &lty.ty {
                    Ty::Result { ok_ty, err_ty } => {
                        (ok_ty.as_ref().clone(), err_ty.as_ref().clone())
                    }
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`try` requires a `Result(T, E)` expression",
                            )
                            .with_span(span),
                        );
                        return (e, lty);
                    }
                };
                let ok_var = self.fresh("try_ok");
                let err_var = self.fresh("try_err");
                let err_tags = lty.tags.union(&err_ty.all_tags());
                let ret_pc = pc.union(&lty.tags);
                let ret_ty = ret_ctx.and_then(|(_, t)| t);
                let err_arm_body = match (ret_ctx, ret_ty) {
                    (Some((lbl, _)), Some(Ty::Result { ok_ty: f_ok, .. })) => {
                        self.record_flow_ret(&err_tags, &ret_pc);
                        ExecExpr::Jump {
                            label: lbl.to_string(),
                            args: vec![ExecExpr::Prim {
                                op: ExecPrimOp::Core(PrimOp::ErrVal(f_ok.as_ref().clone())),
                                args: vec![ExecExpr::Var(err_var.clone())],
                            }],
                        }
                    }
                    // In `fn main(...) : Int`, `try` propagates fatal I/O errors cleanly as Fail!
                    // Still propagate `ret_pc` so post-`try` statements cannot launder the Ok/Err
                    // discriminant of a sensitive `Result`, and redact sensitive error payloads.
                    _ => {
                        if !ret_pc.is_empty() {
                            self.record_flow_ret(&TagSet::empty(), &ret_pc);
                        }
                        let shown_tags =
                            err_tags.union(&self.data_field_tags(&err_ty, &mut HashSet::new()));
                        if !shown_tags.is_empty() {
                            ExecExpr::Fail(Box::new(ExecExpr::Lit(Literal::Text(
                                crate::oracle::value::redact_tags(&shown_tags),
                            ))))
                        } else {
                            ExecExpr::Fail(Box::new(ExecExpr::Prim {
                                op: ExecPrimOp::ValToText,
                                args: vec![ExecExpr::Var(err_var.clone())],
                            }))
                        }
                    }
                };
                let case_ex = ExecExpr::CaseE {
                    scrut: Box::new(e),
                    arms: vec![
                        ExecCaseArm {
                            pattern: ExecPattern::Ctor {
                                ctor: "Ok".to_string(),
                                args: vec![ExecPattern::Bind(ok_var.clone())],
                            },
                            body: ExecExpr::Var(ok_var),
                        },
                        ExecCaseArm {
                            pattern: ExecPattern::Ctor {
                                ctor: "Error".to_string(),
                                args: vec![ExecPattern::Bind(err_var)],
                            },
                            body: err_arm_body,
                        },
                    ],
                };
                (case_ex, LTy::new(ok_ty, lty.tags))
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "binary expression checker iteratively folds long left-associative chains, pipes, and coalescing"
    )]
    fn check_binary(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        expected: Option<&Ty>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        if op == BinOp::Pipe {
            return self.check_pipe_chain(lhs, rhs, span, env, pc, scope, ret_ctx);
        }

        if op == BinOp::Coalesce {
            let (lex, llty) = self.check_expr(lhs, env, None, pc, scope, ret_ctx);
            let inner_ty = match &llty.ty {
                Ty::Option(t) => t.as_ref().clone(),
                _ => {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`??` left operand must be `Option(T)` (`T?`)",
                        )
                        .with_span(lhs.span),
                    );
                    llty.ty.clone()
                }
            };
            let rhs_pc = pc.union(&llty.effective_tags());
            let (rex, rlty) = self.check_expr(rhs, env, Some(&inner_ty), &rhs_pc, scope, ret_ctx);
            let tags = llty.tags.union(&rlty.tags);
            // Short-circuit coalesce via CaseE so `rhs` is only evaluated when `lhs` is `none`.
            let some_v = self.fresh("coal_v");
            let case_ex = ExecExpr::CaseE {
                scrut: Box::new(lex),
                arms: vec![
                    ExecCaseArm {
                        pattern: ExecPattern::Ctor {
                            ctor: "Some".to_string(),
                            args: vec![ExecPattern::Bind(some_v.clone())],
                        },
                        body: ExecExpr::Var(some_v),
                    },
                    ExecCaseArm {
                        pattern: ExecPattern::Ctor {
                            ctor: "None".to_string(),
                            args: Vec::new(),
                        },
                        body: rex,
                    },
                ],
            };
            return (case_ex, LTy::new(inner_ty, tags));
        }

        // Iteratively flatten arbitrarily long left-associative binary chains (`1 + 1 + ...`)
        // so 200,000+ term expressions check in O(1) call stack.
        let mut chain: Vec<(BinOp, &Expr, Span)> = Vec::new();
        chain.push((op, rhs, span));
        let mut base = lhs;
        while let ExprKind::Binary {
            op: lop,
            lhs: llhs,
            rhs: lrhs,
        } = &base.kind
        {
            if matches!(lop, BinOp::Pipe | BinOp::Coalesce) {
                break;
            }
            chain.push((*lop, lrhs.as_ref(), base.span));
            base = llhs.as_ref();
        }

        let (mut acc_ex, mut acc_lty) = self.check_expr(base, env, None, pc, scope, ret_ctx);
        let mut lhs_expr_opt: Option<&Expr> = Some(base);
        while let Some((cur_op, cur_rhs, cur_span)) = chain.pop() {
            let (next_ex, next_lty) = self.check_binary_step(
                cur_op,
                acc_ex,
                acc_lty,
                lhs_expr_opt,
                cur_rhs,
                cur_span,
                env,
                expected,
                pc,
                scope,
                ret_ctx,
            );
            acc_ex = next_ex;
            acc_lty = next_lty;
            lhs_expr_opt = None;
        }
        (acc_ex, acc_lty)
    }

    fn check_binary_operands(
        &mut self,
        op: BinOp,
        lty: &Ty,
        rty: &Ty,
        lhs: Option<&Expr>,
        rhs: &Expr,
        fallback: Span,
    ) {
        if !self.diags.is_empty() && (*lty == Ty::Unit || *rty == Ty::Unit) {
            return;
        }
        let message = match op {
            BinOp::And | BinOp::Or => {
                if *lty == Ty::Bool && *rty == Ty::Bool {
                    return;
                }
                format!(
                    "`{}` requires `Bool` operands, found {lty:?} and {rty:?}",
                    op.as_str()
                )
            }
            BinOp::Eq | BinOp::Ne => {
                if lty == rty
                    || matches!(
                        (lty, rty),
                        (Ty::List(_), Ty::List(_))
                            | (Ty::Tuple(_), Ty::Tuple(_))
                            | (Ty::Map { .. }, Ty::Map { .. })
                            | (Ty::Result { .. }, Ty::Result { .. })
                    )
                {
                    return;
                }
                format!(
                    "incompatible operand types for `{}`: {lty:?} and {rty:?}",
                    op.as_str()
                )
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                if lty == rty
                    && matches!(
                        option_inner(lty),
                        Ty::Int
                            | Ty::Decimal
                            | Ty::Float
                            | Ty::Text
                            | Ty::Date
                            | Ty::Timestamp
                            | Ty::Duration
                            | Ty::Bool
                    )
                {
                    return;
                }
                format!("incompatible operand types for comparison: {lty:?} and {rty:?}")
            }
            _ => return,
        };
        let mut diag = Diagnostic::error(DiagCode::TypeError, message)
            .with_span(self.operator_span(op, rhs, fallback));
        if let Some(hint) = comparison_hint(op, lty, rty, lhs, rhs) {
            diag = diag.with_hint(hint);
        }
        self.diags.push(diag);
    }

    fn operator_span(&self, op: BinOp, rhs: &Expr, fallback: Span) -> Span {
        let symbol = op.as_str();
        self.sm
            .file(rhs.span.file)
            .and_then(|file| file.source.get(..rhs.span.start as usize))
            .map(str::trim_end)
            .filter(|before| before.ends_with(symbol))
            .and_then(|before| {
                let end = u32::try_from(before.len()).ok()?;
                let start = end.checked_sub(u32::try_from(symbol.len()).ok()?)?;
                Some(Span::new(rhs.span.file, start, end))
            })
            .unwrap_or(fallback)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "single binary step combines already-checked LHS with RHS expression"
    )]
    fn check_binary_step(
        &mut self,
        op: BinOp,
        mut lex: ExecExpr,
        mut llty: LTy,
        lhs_lit_expr: Option<&Expr>,
        rhs: &Expr,
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        expected: Option<&Ty>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        if op == BinOp::Is {
            let rhs_name = match &rhs.kind {
                ExprKind::None => Some("None".to_string()),
                ExprKind::CapName(n) | ExprKind::Ident(n) => Some(n.clone()),
                _ => None,
            };
            let tags = llty.effective_tags();
            let Some(name) = rhs_name else {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "right side of `is` must be a type or variant name",
                    )
                    .with_span(rhs.span),
                );
                return (
                    ExecExpr::Lit(Literal::Bool(false)),
                    LTy::new(Ty::Bool, tags),
                );
            };
            let variant = match (name.as_str(), &llty.ty) {
                ("None" | "Some", Ty::Option(_)) => Some(name.clone()),
                ("Ok" | "Error", Ty::Result { .. }) => Some(name.clone()),
                (_, Ty::Data(dname))
                    if self
                        .enums
                        .get(dname)
                        .is_some_and(|d| d.ctors.iter().any(|c| c.name == name)) =>
                {
                    Some(name.clone())
                }
                _ => None,
            };
            if let Some(variant) = variant {
                return (
                    ExecExpr::Prim {
                        op: ExecPrimOp::IsVariant(variant),
                        args: vec![lex],
                    },
                    LTy::new(Ty::Bool, tags),
                );
            }
            let type_matches = match name.as_str() {
                "Int" => matches!(llty.ty, Ty::Int),
                "Decimal" => matches!(llty.ty, Ty::Decimal),
                "Float" => matches!(llty.ty, Ty::Float),
                "Text" => matches!(llty.ty, Ty::Text),
                "Bool" => matches!(llty.ty, Ty::Bool),
                "Date" => matches!(llty.ty, Ty::Date),
                "Timestamp" => matches!(llty.ty, Ty::Timestamp),
                "Duration" => matches!(llty.ty, Ty::Duration),
                "Bytes" => matches!(llty.ty, Ty::Bytes),
                "List" => matches!(llty.ty, Ty::List(_)),
                "Map" => matches!(llty.ty, Ty::Map { .. }),
                "Table" => matches!(llty.ty, Ty::Table(_)),
                "Option" => matches!(llty.ty, Ty::Option(_)),
                "Result" => matches!(llty.ty, Ty::Result { .. }),
                other => matches!(&llty.ty, Ty::Data(dname) if dname == other),
            };
            let known_type = matches!(
                name.as_str(),
                "Int"
                    | "Decimal"
                    | "Float"
                    | "Text"
                    | "Bool"
                    | "Date"
                    | "Timestamp"
                    | "Duration"
                    | "Bytes"
                    | "List"
                    | "Map"
                    | "Table"
                    | "Option"
                    | "Result"
            ) || self.enums.contains_key(&name)
                || self.structs.contains_key(&name)
                || self.schemas.contains_key(&name);
            if !known_type {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!("unknown type or variant `{name}` on right side of `is`"),
                    )
                    .with_span(rhs.span),
                );
            }
            return (
                ExecExpr::Lit(Literal::Bool(type_matches)),
                LTy::new(Ty::Bool, tags),
            );
        }
        let rhs_hint = match &llty.ty {
            Ty::Option(inner)
                if matches!(op, BinOp::Eq | BinOp::Ne) && !matches!(rhs.kind, ExprKind::None) =>
            {
                Some(inner.as_ref())
            }
            t => Some(t),
        };
        let short_circuit_pc;
        let rhs_pc = if matches!(op, BinOp::And | BinOp::Or) {
            short_circuit_pc = pc.union(&llty.effective_tags());
            &short_circuit_pc
        } else {
            pc
        };
        let (mut rex, mut rlty) = self.check_expr(rhs, env, rhs_hint, rhs_pc, scope, ret_ctx);

        // Numeric literal cross-coercion when left side was a literal and right side resolved concretely.
        if llty.ty != rlty.ty {
            if let Some(lhs) = lhs_lit_expr
                && matches!(llty.ty, Ty::Decimal)
                && matches!(rlty.ty, Ty::Float)
                && is_numeric_lit(lhs)
            {
                (lex, llty) = self.check_decimal_from_expr(lhs, &Ty::Float);
            } else if let Some(lhs) = lhs_lit_expr
                && matches!(llty.ty, Ty::Int)
                && matches!(rlty.ty, Ty::Decimal | Ty::Float)
                && is_numeric_lit(lhs)
            {
                (lex, llty) = self.check_decimal_from_expr(lhs, &rlty.ty);
            } else if matches!(rlty.ty, Ty::Int | Ty::Decimal)
                && matches!(llty.ty, Ty::Float)
                && is_numeric_lit(rhs)
            {
                (rex, rlty) = self.check_decimal_from_expr(rhs, &Ty::Float);
            } else if matches!(rlty.ty, Ty::Int)
                && matches!(llty.ty, Ty::Decimal)
                && is_numeric_lit(rhs)
            {
                (rex, rlty) = self.check_decimal_from_expr(rhs, &Ty::Decimal);
            }
        }

        let tags = if matches!(op, BinOp::Eq | BinOp::Ne)
            && !matches!(rhs.kind, ExprKind::None)
            && !matches!(lhs_lit_expr.map(|e| &e.kind), Some(ExprKind::None))
        {
            self.whole_value_tags(&llty)
                .union(&self.whole_value_tags(&rlty))
        } else {
            llty.tags.union(&rlty.tags)
        };
        let _ = expected;

        match op {
            BinOp::And | BinOp::Or => {
                self.check_binary_operands(op, &llty.ty, &rlty.ty, lhs_lit_expr, rhs, span);
                let ex = if op == BinOp::And {
                    ExecExpr::IfE {
                        cond: Box::new(lex),
                        then_br: Box::new(rex),
                        else_br: Box::new(ExecExpr::Lit(Literal::Bool(false))),
                    }
                } else {
                    ExecExpr::IfE {
                        cond: Box::new(lex),
                        then_br: Box::new(ExecExpr::Lit(Literal::Bool(true))),
                        else_br: Box::new(rex),
                    }
                };
                (ex, LTy::new(Ty::Bool, tags))
            }
            BinOp::Eq | BinOp::Ne => {
                // Refine polymorphic `none` against a concrete option on either side.
                if matches!(&llty.ty, Ty::Option(li) if is_unresolved_empty(li))
                    && matches!(&rlty.ty, Ty::Option(ri) if !is_unresolved_empty(ri))
                {
                    let target = LTy::new(rlty.ty.clone(), llty.tags.clone());
                    lex = self.coerce_expr(lex, &llty, &target, span, "comparison operand");
                    llty.ty = rlty.ty.clone();
                } else if matches!(&rlty.ty, Ty::Option(ri) if is_unresolved_empty(ri))
                    && matches!(&llty.ty, Ty::Option(li) if !is_unresolved_empty(li))
                {
                    let target = LTy::new(llty.ty.clone(), rlty.tags.clone());
                    rex = self.coerce_expr(rex, &rlty, &target, rhs.span, "comparison operand");
                    rlty.ty = llty.ty.clone();
                }

                // Coerce `Option(T) == T` or `T == Option(T)` cleanly.
                if let Ty::Option(inner) = &llty.ty
                    && **inner == rlty.ty
                {
                    rex = ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::SomeVal(rlty.ty.clone())),
                        args: vec![rex],
                    };
                    rlty.ty = llty.ty.clone();
                } else if let Ty::Option(inner) = &rlty.ty
                    && **inner == llty.ty
                {
                    lex = ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::SomeVal(llty.ty.clone())),
                        args: vec![lex],
                    };
                    llty.ty = rlty.ty.clone();
                }

                // Table structural equality (ignoring hidden `group_meta`, coercing literal schemas).
                if let (Ty::Table(ltt), Ty::Table(rtt)) = (&llty.ty, &rlty.ty) {
                    if !ltt.cols.is_empty() {
                        let resolved_cols: Vec<ColSpec> = ltt
                            .cols
                            .iter()
                            .map(|lc| {
                                let resolved_ty =
                                    match (&lc.ty, rtt.find_col(&lc.name).map(|rc| &rc.ty)) {
                                        (
                                            ScalarTy::Option(li),
                                            Some(rty @ ScalarTy::Option(ri)),
                                        ) if matches!(li.as_ref(), ScalarTy::Unit)
                                            && !matches!(ri.as_ref(), ScalarTy::Unit) =>
                                        {
                                            rty.clone()
                                        }
                                        _ => lc.ty.clone(),
                                    };
                                ColSpec {
                                    ty: resolved_ty,
                                    ..lc.clone()
                                }
                            })
                            .collect();
                        let target_tt = TableTy {
                            cols: resolved_cols,
                            ..ltt.clone()
                        };
                        if target_tt.cols != ltt.cols {
                            lex = ExecExpr::Prim {
                                op: ExecPrimOp::TableCoerce(target_tt.clone()),
                                args: vec![lex],
                            };
                        }
                        if target_tt.cols != rtt.cols {
                            rex = ExecExpr::Prim {
                                op: ExecPrimOp::TableCoerce(target_tt),
                                args: vec![rex],
                            };
                        }
                    }
                    let eq_ex = ExecExpr::Prim {
                        op: ExecPrimOp::TableEq,
                        args: vec![lex, rex],
                    };
                    let out = if op == BinOp::Ne {
                        ExecExpr::Prim {
                            op: ExecPrimOp::Core(PrimOp::NotBool),
                            args: vec![eq_ex],
                        }
                    } else {
                        eq_ex
                    };
                    return (
                        out,
                        LTy::new(
                            Ty::Bool,
                            llty.effective_tags().union(&rlty.effective_tags()),
                        ),
                    );
                }
                if matches!(
                    (&llty.ty, &rlty.ty),
                    (Ty::DynamicTable(_), Ty::Table(_))
                        | (Ty::Table(_), Ty::DynamicTable(_))
                        | (Ty::DynamicTable(_), Ty::DynamicTable(_))
                ) {
                    let eq_ex = ExecExpr::Prim {
                        op: ExecPrimOp::TableEq,
                        args: vec![lex, rex],
                    };
                    let out = if op == BinOp::Ne {
                        ExecExpr::Prim {
                            op: ExecPrimOp::Core(PrimOp::NotBool),
                            args: vec![eq_ex],
                        }
                    } else {
                        eq_ex
                    };
                    return (
                        out,
                        LTy::new(
                            Ty::Bool,
                            llty.effective_tags().union(&rlty.effective_tags()),
                        ),
                    );
                }

                self.check_binary_operands(op, &llty.ty, &rlty.ty, lhs_lit_expr, rhs, span);
                let pop = if op == BinOp::Eq {
                    PrimOp::Eq
                } else {
                    PrimOp::Ne
                };
                (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(pop),
                        args: vec![lex, rex],
                    },
                    LTy::new(Ty::Bool, tags),
                )
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                self.check_binary_operands(op, &llty.ty, &rlty.ty, lhs_lit_expr, rhs, span);
                let pop = match op {
                    BinOp::Lt => PrimOp::Lt,
                    BinOp::Le => PrimOp::Le,
                    BinOp::Gt => PrimOp::Gt,
                    _ => PrimOp::Ge,
                };
                (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(pop),
                        args: vec![lex, rex],
                    },
                    LTy::new(Ty::Bool, tags),
                )
            }
            BinOp::Add => {
                let (pop, rty) = match (&llty.ty, &rlty.ty) {
                    (Ty::Int, Ty::Int) => (ExecPrimOp::Core(PrimOp::AddInt), Ty::Int),
                    (Ty::Decimal, Ty::Decimal) => (ExecPrimOp::Core(PrimOp::AddDec), Ty::Decimal),
                    (Ty::Float, Ty::Float) => (ExecPrimOp::AddFloat, Ty::Float),
                    (Ty::Text, Ty::Text) => (ExecPrimOp::Core(PrimOp::ConcatText), Ty::Text),
                    (Ty::Date, Ty::Duration) => (
                        scalar_stdlib_prim(ScalarStdlibOp::DateAddDuration),
                        Ty::Date,
                    ),
                    (Ty::Timestamp, Ty::Duration) => {
                        (ExecPrimOp::Core(PrimOp::AddDuration), Ty::Timestamp)
                    }
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "incompatible operand types for `+`",
                            )
                            .with_span(span),
                        );
                        (ExecPrimOp::Core(PrimOp::AddInt), llty.ty.clone())
                    }
                };
                (
                    ExecExpr::Prim {
                        op: pop,
                        args: vec![lex, rex],
                    },
                    LTy::new(rty, tags),
                )
            }
            BinOp::Sub => {
                let (pop, rty) = match (&llty.ty, &rlty.ty) {
                    (Ty::Int, Ty::Int) => (ExecPrimOp::Core(PrimOp::SubInt), Ty::Int),
                    (Ty::Decimal, Ty::Decimal) => (ExecPrimOp::Core(PrimOp::SubDec), Ty::Decimal),
                    (Ty::Float, Ty::Float) => (ExecPrimOp::SubFloat, Ty::Float),
                    (Ty::Date, Ty::Date) => {
                        (scalar_stdlib_prim(ScalarStdlibOp::DateDiff), Ty::Duration)
                    }
                    (Ty::Timestamp, Ty::Timestamp) => {
                        (ExecPrimOp::Core(PrimOp::DiffTimestamp), Ty::Duration)
                    }
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "incompatible operand types for `-`",
                            )
                            .with_span(span),
                        );
                        (ExecPrimOp::Core(PrimOp::SubInt), llty.ty.clone())
                    }
                };
                (
                    ExecExpr::Prim {
                        op: pop,
                        args: vec![lex, rex],
                    },
                    LTy::new(rty, tags),
                )
            }
            BinOp::Mul => {
                let (pop, rty) = match (&llty.ty, &rlty.ty) {
                    (Ty::Int, Ty::Int) => (ExecPrimOp::Core(PrimOp::MulInt), Ty::Int),
                    (Ty::Decimal, Ty::Decimal) => (ExecPrimOp::Core(PrimOp::MulDec), Ty::Decimal),
                    (Ty::Float, Ty::Float) => (ExecPrimOp::MulFloat, Ty::Float),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "incompatible operand types for `*`",
                            )
                            .with_span(span),
                        );
                        (ExecPrimOp::Core(PrimOp::MulInt), llty.ty.clone())
                    }
                };
                (
                    ExecExpr::Prim {
                        op: pop,
                        args: vec![lex, rex],
                    },
                    LTy::new(rty, tags),
                )
            }
            BinOp::Div => {
                let (pop, rty) = match (&llty.ty, &rlty.ty) {
                    (Ty::Int, Ty::Int) => (ExecPrimOp::Core(PrimOp::DivInt), Ty::Int),
                    (Ty::Decimal, Ty::Decimal) => (ExecPrimOp::Core(PrimOp::DivDec), Ty::Decimal),
                    (Ty::Float, Ty::Float) => (ExecPrimOp::DivFloat, Ty::Float),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "incompatible operand types for `/`",
                            )
                            .with_span(span),
                        );
                        (ExecPrimOp::Core(PrimOp::DivInt), llty.ty.clone())
                    }
                };
                (
                    ExecExpr::Prim {
                        op: pop,
                        args: vec![lex, rex],
                    },
                    LTy::new(rty, tags),
                )
            }
            BinOp::Mod => {
                if llty.ty != Ty::Int || rlty.ty != Ty::Int {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!(
                                "`%` requires Int operands, found {:?} and {:?}",
                                llty.ty, rlty.ty
                            ),
                        )
                        .with_span(span),
                    );
                }
                (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::ModInt),
                        args: vec![lex, rex],
                    },
                    LTy::new(Ty::Int, tags),
                )
            }
            BinOp::Is => unreachable!("handled before RHS expression checking"),
            BinOp::Pipe | BinOp::Coalesce => unreachable!("handled above"),
        }
    }

    fn check_decimal_from_expr(&mut self, expr: &Expr, target: &Ty) -> (ExecExpr, LTy) {
        match &expr.kind {
            ExprKind::Int(raw) => self.check_int_lit(raw, Some(target), expr.span),
            ExprKind::Decimal(raw) => self.check_decimal_lit(raw, Some(target), expr.span),
            ExprKind::Unary {
                op: UnaryOp::Neg,
                expr: inner,
            } => {
                let (e, lty) = self.check_decimal_from_expr(inner, target);
                let pop = match target {
                    Ty::Float => ExecPrimOp::NegFloat,
                    Ty::Decimal => ExecPrimOp::Core(PrimOp::NegDec),
                    _ => ExecPrimOp::Core(PrimOp::NegInt),
                };
                (
                    ExecExpr::Prim {
                        op: pop,
                        args: vec![e],
                    },
                    lty,
                )
            }
            _ => (ExecExpr::Lit(Literal::Unit), LTy::public(target.clone())),
        }
    }

    // -----------------------------------------------------------------------
    // Pipelines (`|>`): Relational Table Verbs, Charts & Report Builders
    // -----------------------------------------------------------------------

    #[expect(
        clippy::too_many_arguments,
        reason = "iterative pipe chain checker processes arbitrarily long pipelines in O(1) stack and O(N) time"
    )]
    fn check_pipe_chain(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        // Iteratively peel all left-associative `|>` stages onto a heap Vec so
        // 200,000-stage pipes check in O(N) time and O(1) stack!
        let mut stages: Vec<(&Expr, Span, Span)> = Vec::new();
        stages.push((rhs, span, lhs.span));
        let mut base = lhs;
        while let ExprKind::Binary {
            op: BinOp::Pipe,
            lhs: llhs,
            rhs: lrhs,
        } = &base.kind
        {
            stages.push((lrhs.as_ref(), base.span, llhs.span));
            base = llhs.as_ref();
        }

        let observe = self.tooling.as_ref().is_some_and(|m| m.file == span.file);
        let collect_plans = observe && self.tooling.as_ref().is_some_and(|m| m.collect_plans);
        let plan_mark = self.tooling.as_ref().map_or(0, |m| m.plans.len());
        let mut spine = Vec::new();
        let mut valid_prefix = true;
        let base_errors = if observe {
            self.diags.len() + self.committed_diags.len()
        } else {
            0
        };
        let (mut cur_ex, mut cur_lty) = self.check_expr(base, env, None, pc, scope, ret_ctx);
        if observe {
            valid_prefix = base_errors == self.diags.len() + self.committed_diags.len();
        }
        while let Some((stage_rhs, stage_span, lhs_span)) = stages.pop() {
            let mut fields = Vec::new();
            let mut projection = stage_rhs;
            while let ExprKind::Field { receiver, member } = &projection.kind {
                fields.push(member);
                projection = receiver;
            }
            if let ExprKind::DotField(member) = &projection.kind {
                fields.push(member);
                let errors_before = self.diags.len() + self.committed_diags.len();
                for field in fields.into_iter().rev() {
                    (cur_ex, cur_lty) =
                        self.check_field_access_on_val(cur_ex, cur_lty, field, field.span, scope);
                }
                valid_prefix &= errors_before == self.diags.len() + self.committed_diags.len();
                continue;
            }
            let ExprKind::Call { callee, args } = &stage_rhs.kind else {
                let mut diag = Diagnostic::error(
                    DiagCode::TypeError,
                    "right-hand side of `|>` must be a call",
                )
                .with_span(stage_rhs.span);
                if matches!(&cur_lty.ty, Ty::Table(_))
                    && let ExprKind::Ident(name) = &stage_rhs.kind
                {
                    match name.as_str() {
                        "empty?" => {
                            diag = diag.with_hint(
                                "`.empty?` is a `Table` property, not a `|>` pipeline verb; access `tbl.empty?` instead",
                            );
                        }
                        "first!" => {
                            diag = diag.with_hint(
                                "`.first!` is a `Table` property, not a `|>` pipeline verb; access `tbl.first!` instead",
                            );
                        }
                        "first" => {
                            diag = diag.with_hint(
                                "`Table` has property `.first!` (not a `|>` pipeline verb); access `tbl.first!` instead",
                            );
                        }
                        "count" | "profile" => {
                            diag = diag.with_hint(format!(
                                "`.{name}()` is a `Table` method, not a `|>` pipeline verb; call `tbl.{name}()` instead"
                            ));
                        }
                        _ => {}
                    }
                }
                self.diags.push(diag);
                valid_prefix = false;
                continue;
            };
            if let ExprKind::Field { receiver, member } = &callee.kind
                && let Some(namespace) = extract_cap_path(receiver)
            {
                let function = self
                    .scoped_namespace(&namespace)
                    .and_then(|name| self.resolved.module_index.get(&name).copied())
                    .and_then(|module| self.namespace_function(module, &member.name));
                let Some(sig) = function else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::ResolveError,
                            format!(
                                "function `{}.{}` requires an explicit import and exposure",
                                namespace, member.name
                            ),
                        )
                        .with_span(callee.span),
                    );
                    valid_prefix = false;
                    continue;
                };
                let errors_before = self.diags.len() + self.committed_diags.len();
                (cur_ex, cur_lty) = self.check_named_call(
                    sig,
                    Some((cur_ex, cur_lty, lhs_span)),
                    args,
                    stage_span,
                    env,
                    pc,
                    scope,
                    ret_ctx,
                );
                valid_prefix &= errors_before == self.diags.len() + self.committed_diags.len();
                continue;
            }
            let ExprKind::Ident(verb) = &callee.kind else {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "right-hand side of `|>` must be a verb/function call",
                    )
                    .with_span(callee.span),
                );
                valid_prefix = false;
                continue;
            };

            // Report pipeline verbs (`add_summary`, `add_chart`, `add_table`).
            if let Ty::Report(rtags) = &cur_lty.ty {
                let rtags = rtags.clone();
                let (next_ex, next_lty) = self.check_report_pipe(
                    cur_ex,
                    rtags,
                    cur_lty.tags,
                    verb,
                    args,
                    stage_span,
                    env,
                    pc,
                    scope,
                    ret_ctx,
                );
                cur_ex = next_ex;
                cur_lty = next_lty;
                continue;
            }

            if let Ty::Table(in_tt) = &cur_lty.ty
                && (TABLE_VERBS.contains(&verb.as_str())
                    || self.resolve_scoped_fn_name(verb).is_none())
            {
                let in_tt = in_tt.clone();
                let observed = observe && valid_prefix;
                let terminal =
                    collect_plans && (verb.starts_with("chart_") || verb == "format_csv");
                if terminal && !spine.is_empty() {
                    self.save_tooling_plan(&cur_ex, &mut spine, env, lhs_span, plan_mark);
                }
                let previous = if collect_plans && !terminal && valid_prefix {
                    match &cur_ex {
                        ExecExpr::Rel(plan) => Some((
                            pipeline_anchor(plan),
                            matches!(plan.as_ref(), ExecPlan::GroupBy { .. }),
                        )),
                        _ => None,
                    }
                } else {
                    None
                };
                let errors_before = if observed {
                    self.diags.len() + self.committed_diags.len()
                } else {
                    0
                };
                if observed && let Some(tooling) = self.tooling.as_mut() {
                    tooling.stages.insert(
                        stage_rhs.span,
                        ToolingStage {
                            verb: verb.clone(),
                            input: in_tt.clone(),
                            input_tags: cur_lty.effective_tags(),
                            output_tags: None,
                        },
                    );
                }
                let (next_ex, next_lty) = if verb.starts_with("chart_") {
                    self.check_chart_verb(
                        cur_ex,
                        &in_tt,
                        &cur_lty.tags,
                        verb,
                        args,
                        stage_span,
                        env,
                        pc,
                        scope,
                        ret_ctx,
                    )
                } else {
                    let in_plan = expr_to_plan(cur_ex);
                    self.check_table_verb(
                        in_plan,
                        in_tt,
                        cur_lty.tags,
                        verb,
                        callee.span,
                        args,
                        stage_span,
                        env,
                        pc,
                        scope,
                        ret_ctx,
                    )
                };
                if observed {
                    valid_prefix = errors_before == self.diags.len() + self.committed_diags.len();
                    if valid_prefix {
                        if let Some(observation) = self
                            .tooling
                            .as_mut()
                            .and_then(|m| m.stages.get_mut(&stage_rhs.span))
                        {
                            observation.output_tags = Some(next_lty.effective_tags());
                        }
                        if collect_plans
                            && !terminal
                            && let ExecExpr::Rel(plan) = &next_ex
                            && !append_tooling_stage(&mut spine, previous, plan, stage_rhs.span)
                        {
                            spine.clear();
                        }
                    }
                }
                cur_ex = next_ex;
                cur_lty = next_lty;
                continue;
            }

            // Generic pipe `x |> f(a, b)` -> `f(x, a, b)` reusing the already-checked `(cur_ex, cur_lty)`!
            let errors_before = if observe {
                self.diags.len() + self.committed_diags.len()
            } else {
                0
            };
            let (next_ex, next_lty) = self.check_pipe_generic_call(
                callee, verb, cur_ex, cur_lty, lhs_span, args, stage_span, env, pc, scope, ret_ctx,
            );
            if observe && errors_before != self.diags.len() + self.committed_diags.len() {
                valid_prefix = false;
            }
            cur_ex = next_ex;
            cur_lty = next_lty;
        }
        if collect_plans && valid_prefix && !spine.is_empty() {
            self.save_tooling_plan(&cur_ex, &mut spine, env, span, plan_mark);
        }
        (cur_ex, cur_lty)
    }

    fn save_tooling_plan(
        &mut self,
        expr: &ExecExpr,
        spine: &mut Vec<Option<Span>>,
        env: &HashMap<Ident, VarBinding>,
        extent: Span,
        plan_mark: usize,
    ) {
        let spine = std::mem::take(spine);
        if let (Some(tooling), ExecExpr::Rel(plan)) = (self.tooling.as_mut(), expr)
            && let Some(nodes) = exec_pipeline_nodes(plan)
        {
            let indices: HashMap<_, _> = nodes
                .iter()
                .enumerate()
                .map(|(i, node)| (std::ptr::from_ref(*node).addr(), i))
                .collect();
            let anchors: HashMap<_, _> = nodes
                .iter()
                .enumerate()
                .map(|(i, node)| (pipeline_anchor(node), i))
                .collect();
            let mut stages = vec![None; nodes.len()];
            let mut current = plan.as_ref();
            for stage in spine.into_iter().rev() {
                stages[indices[&std::ptr::from_ref(current).addr()]] = stage;
                let Some(child) = exec_pipeline_child(current) else {
                    break;
                };
                current = child;
            }
            // An already observed parenthesized input or join/union argument is now a
            // subtree of this plan. Retire its snapshot so it is not split out of context.
            let mut nested_plans = tooling.plans.split_off(plan_mark);
            nested_plans.retain(|nested| {
                if nested.extent.start < extent.start
                    || nested.extent.end > extent.end
                    || nested.extent == extent
                {
                    return true;
                }
                let Some(&start) = anchors.get(&nested.anchor) else {
                    return true;
                };
                if start + nested.stages.len() > stages.len() {
                    return true;
                }
                let commuted_group = matches!(nested.plan, ExecPlan::GroupBy { .. })
                    && matches!(nodes[start], ExecPlan::Filter { .. })
                    && start > 0
                    && matches!(nodes[start - 1], ExecPlan::GroupBy { .. });
                for (i, stage) in nested.stages.iter().copied().enumerate() {
                    if stage.is_some() {
                        let target = if commuted_group && i == 0 {
                            start - 1
                        } else {
                            start + i
                        };
                        stages[target] = stage;
                    }
                }
                false
            });
            tooling.plans.extend(nested_plans);
            tooling.plans.push(ToolingPlan {
                plan: plan.as_ref().clone(),
                scope: env
                    .iter()
                    .map(|(name, binding)| (name.clone(), binding.lty.clone()))
                    .collect(),
                stages,
                anchor: pipeline_anchor(plan),
                extent,
            });
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "generic pipe call passes pre-evaluated first argument to avoid O(2^N) re-checking"
    )]
    fn check_pipe_generic_call(
        &mut self,
        callee: &Expr,
        fname: &str,
        first_ex: ExecExpr,
        first_lty: LTy,
        first_span: Span,
        rest_args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        if fname == "date_trunc" {
            if let Some(CallArg::Positional(b)) = rest_args.first() {
                if let ExprKind::Atom(unit) = &b.kind {
                    if unit == "month" && first_lty.ty == Ty::Date {
                        return (
                            ExecExpr::Prim {
                                op: ExecPrimOp::Core(PrimOp::DateTruncMonth),
                                args: vec![first_ex],
                            },
                            first_lty,
                        );
                    }
                    return (
                        ExecExpr::Prim {
                            op: ExecPrimOp::DateTruncUnit(unit.clone()),
                            args: vec![first_ex],
                        },
                        first_lty,
                    );
                }
                let (eb, lb) = self.check_expr(b, env, Some(&Ty::Duration), pc, scope, ret_ctx);
                return (
                    ExecExpr::Prim {
                        op: ExecPrimOp::DateTruncDuration,
                        args: vec![first_ex, eb],
                    },
                    LTy::new(first_lty.ty, first_lty.tags.union(&lb.tags)),
                );
            }
            self.diags.push(
                Diagnostic::error(DiagCode::TypeError, "`date_trunc` expects 2 arguments")
                    .with_span(span),
            );
            return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
        }

        if fname == "months_between" || fname == "days_between" {
            let [CallArg::Positional(b)] = rest_args else {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!("`{fname}` expects 2 `Date` arguments"),
                    )
                    .with_span(span),
                );
                return (ExecExpr::Lit(Literal::int(0i64)), LTy::public(Ty::Int));
            };
            if first_lty.ty != Ty::Date {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!("`{fname}` expects `Date` as first argument"),
                    )
                    .with_span(first_span),
                );
            }
            let (eb, lb) = self.check_expr(b, env, Some(&Ty::Date), pc, scope, ret_ctx);
            if lb.ty != Ty::Date {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!("`{fname}` expects `Date` as second argument"),
                    )
                    .with_span(b.span),
                );
            }
            let op = if fname == "months_between" {
                ExecPrimOp::MonthsBetween
            } else {
                ExecPrimOp::DaysBetween
            };
            return (
                ExecExpr::Prim {
                    op,
                    args: vec![first_ex, eb],
                },
                LTy::new(Ty::Int, first_lty.tags.union(&lb.tags)),
            );
        }
        if fname == "add_days" {
            let Some(days_e) = extract_one_arg(rest_args, "days") else {
                self.diags.push(
                    Diagnostic::error(DiagCode::TypeError, "`add_days` expects `(Date, Int)`")
                        .with_span(span),
                );
                return (first_ex, first_lty);
            };
            return self.check_date_add_days_expr(
                first_ex, first_lty, first_span, days_e, env, pc, scope, ret_ctx,
            );
        }
        if fname == "at_midnight_in_tz" {
            let Some(tz_e) = extract_one_arg(rest_args, "tz") else {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`at_midnight_in_tz` expects `(Date, Text)`",
                    )
                    .with_span(span),
                );
                return (
                    ExecExpr::Lit(Literal::timestamp(0i64)),
                    LTy::new(Ty::Timestamp, first_lty.tags),
                );
            };
            return self.check_date_midnight_tz_expr(
                first_ex, first_lty, first_span, tz_e, env, pc, scope, ret_ctx,
            );
        }
        if (fname == "in_tz" || fname == "date_in_tz")
            && let [CallArg::Positional(z)] = rest_args
        {
            if first_lty.ty != Ty::Timestamp {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!("`{fname}` expects `Timestamp` as first argument"),
                    )
                    .with_span(first_span),
                );
            }
            let (ez, lz) = self.check_expr(z, env, Some(&Ty::Text), pc, scope, ret_ctx);
            if lz.ty != Ty::Text {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!("`{fname}` expects a `Text` IANA timezone name"),
                    )
                    .with_span(z.span),
                );
            }
            let (op, out_ty) = if fname == "in_tz" {
                (ExecPrimOp::InTz, Ty::Text)
            } else {
                (ExecPrimOp::DateInTz, Ty::Date)
            };
            return (
                ExecExpr::Prim {
                    op,
                    args: vec![first_ex, ez],
                },
                LTy::new(out_ty, first_lty.tags.union(&lz.tags)),
            );
        }

        if let Some(resolved_fname) = self.resolve_scoped_fn_name(fname)
            && let Some(sig) = self.fn_sigs.get(&resolved_fname).cloned()
        {
            return self.check_named_call(
                sig,
                Some((first_ex, first_lty, first_span)),
                rest_args,
                span,
                env,
                pc,
                scope,
                ret_ctx,
            );
        }

        // Higher-order function value in generic pipe (`x |> f(a)`).
        let (fex, flty) = self.check_expr(callee, env, None, pc, scope, ret_ctx);
        self.check_hof_app(
            fex,
            flty,
            Some((first_ex, first_lty, first_span)),
            rest_args,
            span,
            env,
            pc,
            scope,
            ret_ctx,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "report builder verb checking propagates sensitivity tags"
    )]
    fn check_report_pipe(
        &mut self,
        rep_ex: ExecExpr,
        rep_tags: TagSet,
        outer_tags: TagSet,
        verb: &str,
        args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        let Some(CallArg::Positional(arg0)) = args.first() else {
            self.diags.push(
                Diagnostic::error(DiagCode::TypeError, format!("`{verb}` requires 1 argument"))
                    .with_span(span),
            );
            return (rep_ex, LTy::new(Ty::Report(rep_tags), outer_tags));
        };
        let (aex, alty) = self.check_expr(arg0, env, None, pc, scope, ret_ctx);
        let merged = rep_tags.union(&self.whole_value_tags(&alty));
        let exec_op = match verb {
            "add_summary" => ExecPrimOp::Core(PrimOp::ReportAddSummary),
            "add_chart" => ExecPrimOp::Core(PrimOp::ReportAddChart),
            "add_table" => ExecPrimOp::Core(PrimOp::ReportAddTable),
            "add_heading" => {
                let mut level = 2u8;
                for extra in args.iter().skip(1) {
                    if let CallArg::Named { name, value, .. } = extra
                        && name.name == "level"
                        && let ExprKind::Int(raw) = &value.kind
                        && let Ok(n) = raw.parse::<u8>()
                    {
                        level = n.clamp(1, 6);
                    }
                }
                ExecPrimOp::ReportAddHeading { level }
            }
            "add_markdown" => ExecPrimOp::ReportAddMarkdown,
            "add_kpi_row" => ExecPrimOp::ReportAddKpiRow,
            "add_callout" => {
                let mut kind = "info".to_string();
                for extra in args.iter().skip(1) {
                    if let CallArg::Named { name, value, .. } = extra
                        && name.name == "kind"
                    {
                        match &value.kind {
                            ExprKind::Atom(a) => kind.clone_from(a),
                            ExprKind::Text { value: s, .. } => kind.clone_from(s),
                            _ => {}
                        }
                    }
                }
                ExecPrimOp::ReportAddCallout { kind }
            }
            "add_profile" => ExecPrimOp::ReportAddProfile,
            "add_tabs" => ExecPrimOp::ReportAddTabs,
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!("unknown `Report` verb `{verb}`"),
                    )
                    .with_span(span),
                );
                return (rep_ex, LTy::new(Ty::Report(merged), outer_tags));
            }
        };
        (
            ExecExpr::Prim {
                op: exec_op,
                args: vec![rep_ex, aex],
            },
            LTy::new(Ty::Report(merged), outer_tags),
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "chart builder verb validates column refs and propagates table sensitivity tags"
    )]
    fn check_chart_verb(
        &mut self,
        tbl_ex: ExecExpr,
        in_tt: &TableTy,
        outer_tags: &TagSet,
        verb: &str,
        args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        let kind = match verb {
            "chart_bar" => ChartKind::Bar,
            "chart_line" => ChartKind::Line,
            "chart_scatter" => ChartKind::Scatter,
            "chart_histogram" => ChartKind::Histogram,
            "chart_heatmap" => ChartKind::Heatmap,
            _ => {
                self.diags.push(
                    Diagnostic::error(DiagCode::TypeError, format!("unknown chart verb `{verb}`"))
                        .with_span(span),
                );
                ChartKind::Bar
            }
        };
        let mut x_col: Option<Ident> = None;
        let mut y_col: Option<Ident> = None;
        let mut color_col: Option<Ident> = None;
        let mut value_col: Option<Ident> = None;
        let mut title_expr: Option<ExecExpr> = None;
        let mut trendline_expr: Option<ExecExpr> = None;
        let mut bins_expr: Option<ExecExpr> = None;
        let mut extra_tags = TagSet::empty();

        for arg in args {
            match arg {
                CallArg::Named { name, value, .. } => match name.name.as_str() {
                    "x" | "y" | "color" | "value" | "column" => {
                        if let ExprKind::DotField(m) = &value.kind {
                            if let Some(c) = in_tt.find_col(&m.name) {
                                extra_tags = extra_tags.union(&c.tags);
                                match name.name.as_str() {
                                    "x" | "column" => x_col = Some(m.name.clone()),
                                    "y" => y_col = Some(m.name.clone()),
                                    "color" => color_col = Some(m.name.clone()),
                                    "value" => value_col = Some(m.name.clone()),
                                    _ => {}
                                }
                            } else {
                                self.unknown_column(
                                    format!("unknown column `.{}` in `{verb}`", m.name),
                                    &m.name,
                                    &in_tt.cols,
                                    m.span,
                                );
                            }
                        } else {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!(
                                        "`{}:` in `{verb}` expects a `.column` reference",
                                        name.name
                                    ),
                                )
                                .with_span(value.span),
                            );
                        }
                    }
                    "title" => {
                        let (tex, tlty) =
                            self.check_expr(value, env, Some(&Ty::Text), pc, scope, ret_ctx);
                        if tlty.ty != Ty::Text {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!("`title:` in `{verb}` must be `Text`"),
                                )
                                .with_span(value.span),
                            );
                        }
                        extra_tags = extra_tags.union(&tlty.effective_tags());
                        title_expr = Some(tex);
                    }
                    "trendline" => {
                        let (mex, mlty) =
                            self.check_expr(value, env, Some(&Ty::LinearModel), pc, scope, ret_ctx);
                        if mlty.ty != Ty::LinearModel {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!("`trendline:` in `{verb}` must be a `LinearModel`"),
                                )
                                .with_span(value.span),
                            );
                        }
                        extra_tags = extra_tags.union(&mlty.effective_tags());
                        trendline_expr = Some(mex);
                    }
                    "bins" => {
                        let (bex, blty) =
                            self.check_expr(value, env, Some(&Ty::Int), pc, scope, ret_ctx);
                        if blty.ty != Ty::Int {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!("`bins:` in `{verb}` must be `Int`"),
                                )
                                .with_span(value.span),
                            );
                        }
                        extra_tags = extra_tags.union(&blty.effective_tags());
                        bins_expr = Some(bex);
                    }
                    _ => {}
                },
                CallArg::Positional(e) => {
                    if let ExprKind::DotField(m) = &e.kind {
                        if let Some(c) = in_tt.find_col(&m.name) {
                            extra_tags = extra_tags.union(&c.tags);
                            if x_col.is_none() {
                                x_col = Some(m.name.clone());
                            } else if y_col.is_none() {
                                y_col = Some(m.name.clone());
                            }
                        } else {
                            self.unknown_column(
                                format!("unknown column `.{}` in `{verb}`", m.name),
                                &m.name,
                                &in_tt.cols,
                                m.span,
                            );
                        }
                    }
                }
            }
        }
        let chart_tags = in_tt
            .row_tags
            .union(&in_tt.order_tags)
            .union(&extra_tags)
            .union(outer_tags);
        let mut prim_args = vec![tbl_ex];
        let has_title_expr = if let Some(tex) = title_expr {
            prim_args.push(tex);
            true
        } else {
            false
        };
        let has_trendline_expr = if let Some(mex) = trendline_expr {
            prim_args.push(mex);
            true
        } else {
            false
        };
        let has_bins_expr = if let Some(bex) = bins_expr {
            prim_args.push(bex);
            true
        } else {
            false
        };
        (
            ExecExpr::Prim {
                op: ExecPrimOp::ChartMakeEx {
                    kind,
                    x_col,
                    y_col,
                    color_col,
                    value_col,
                    has_title_expr,
                    has_trendline_expr,
                    has_bins_expr,
                },
                args: prim_args,
            },
            LTy::new(Ty::Chart(chart_tags), TagSet::empty()),
        )
    }

    fn unknown_column(&mut self, message: String, name: &str, cols: &[ColSpec], span: Span) {
        let mut diag = Diagnostic::error(DiagCode::TypeError, message).with_span(span);
        if let Some(best) = nearest(name, cols.iter().map(|c| c.name.as_str())) {
            diag = diag.with_hint(format!("did you mean `.{best}`?"));
        }
        self.diags.push(diag);
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "relational verb checker updates structural TableTy and privacy metadata"
    )]
    fn check_table_verb(
        &mut self,
        in_plan: ExecPlan,
        in_tt: TableTy,
        outer_tags: TagSet,
        verb: &str,
        verb_span: Span,
        args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        if in_tt.cols.is_empty() && !self.diags.is_empty() {
            return (
                ExecExpr::Rel(Box::new(in_plan)),
                LTy::new(Ty::Table(in_tt), outer_tags),
            );
        }
        match verb {
            "where" => {
                let Some(CallArg::Positional(pred)) = args.first() else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`where` expects 1 predicate argument",
                        )
                        .with_span(span),
                    );
                    return (
                        ExecExpr::Rel(Box::new(in_plan)),
                        LTy::new(Ty::Table(in_tt), outer_tags),
                    );
                };
                let (re, re_ty, re_tags) =
                    self.check_row_expr(pred, &in_tt.cols, env, Some(&Ty::Bool), false);
                if re_ty != Ty::Bool {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`where` predicate must return `Bool`",
                        )
                        .with_span(pred.span),
                    );
                }
                let mut out_tt = in_tt;
                out_tt.row_tags = out_tt.row_tags.union(&re_tags);
                unsummarize(&mut out_tt);
                let plan = preserve_unconsumed_grouping(
                    ExecPlan::Filter {
                        input: Box::new(in_plan),
                        pred: re,
                    },
                    &mut out_tt,
                    &[],
                );
                (
                    ExecExpr::Rel(Box::new(plan)),
                    LTy::new(Ty::Table(out_tt), outer_tags),
                )
            }
            "select" => {
                let mut keep_cols = Vec::new();
                let mut renames = Vec::new();
                let mut out_cols = Vec::new();
                for arg in args {
                    match arg {
                        CallArg::Positional(e) => {
                            if let ExprKind::DotField(m) = &e.kind {
                                if let Some(cs) = in_tt.find_col(&m.name) {
                                    keep_cols.push(m.name.clone());
                                    out_cols.push(cs.clone());
                                } else {
                                    self.unknown_column(
                                        format!("unknown column `.{}` in `select`", m.name),
                                        &m.name,
                                        &in_tt.cols,
                                        m.span,
                                    );
                                }
                            } else {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "`select` expects `.col` or `alias: .col`",
                                    )
                                    .with_span(e.span),
                                );
                            }
                        }
                        CallArg::Named { name, value, .. } => {
                            if let ExprKind::DotField(m) = &value.kind {
                                if let Some(cs) = in_tt.find_col(&m.name) {
                                    keep_cols.push(m.name.clone());
                                    renames.push((m.name.clone(), name.name.clone()));
                                    let mut renamed = cs.clone();
                                    renamed.name = name.name.clone();
                                    out_cols.push(renamed);
                                } else {
                                    self.unknown_column(
                                        format!("unknown column `.{}` in `select`", m.name),
                                        &m.name,
                                        &in_tt.cols,
                                        m.span,
                                    );
                                }
                            } else {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "`select` alias value must be `.col`",
                                    )
                                    .with_span(value.span),
                                );
                            }
                        }
                    }
                }
                if out_cols.is_empty() {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`select` must retain at least one column",
                        )
                        .with_span(span),
                    );
                }
                let mut plan = ExecPlan::Select {
                    input: Box::new(in_plan),
                    cols: keep_cols,
                };
                if !renames.is_empty() {
                    plan = ExecPlan::Rename {
                        input: Box::new(plan),
                        pairs: renames.clone(),
                    };
                }
                let mut out_tt = in_tt;
                out_tt.cols = out_cols;
                unsummarize(&mut out_tt);
                let plan = preserve_unconsumed_grouping(plan, &mut out_tt, &renames);
                (
                    ExecExpr::Rel(Box::new(plan)),
                    LTy::new(Ty::Table(out_tt), outer_tags),
                )
            }
            "drop" => {
                let mut drop_cols = Vec::new();
                for arg in args {
                    if let CallArg::Positional(e) = arg
                        && let ExprKind::DotField(m) = &e.kind
                    {
                        if in_tt.find_col(&m.name).is_none() {
                            self.unknown_column(
                                format!("unknown column `.{}` in `drop`", m.name),
                                &m.name,
                                &in_tt.cols,
                                m.span,
                            );
                        }
                        drop_cols.push(m.name.clone());
                    }
                }
                let mut out_tt = in_tt;
                out_tt.cols.retain(|c| !drop_cols.contains(&c.name));
                unsummarize(&mut out_tt);
                if out_tt.cols.is_empty() {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`drop` cannot remove all columns from a table",
                        )
                        .with_span(span),
                    );
                }
                let plan = preserve_unconsumed_grouping(
                    ExecPlan::Drop {
                        input: Box::new(in_plan),
                        cols: drop_cols,
                    },
                    &mut out_tt,
                    &[],
                );
                (
                    ExecExpr::Rel(Box::new(plan)),
                    LTy::new(Ty::Table(out_tt), outer_tags),
                )
            }
            "rename" => {
                let mut pairs = Vec::new();
                let mut out_tt = in_tt;
                unsummarize(&mut out_tt);
                for arg in args {
                    if let CallArg::Named { name, value, .. } = arg
                        && let ExprKind::DotField(m) = &value.kind
                    {
                        if let Some(c) = out_tt.cols.iter_mut().find(|c| c.name == m.name) {
                            c.name = name.name.clone();
                            pairs.push((m.name.clone(), name.name.clone()));
                        } else {
                            self.unknown_column(
                                format!("unknown column `.{}` in `rename`", m.name),
                                &m.name,
                                &out_tt.cols,
                                m.span,
                            );
                        }
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`rename` expects `new_name: .old_name`",
                            )
                            .with_span(arg.span()),
                        );
                    }
                }
                let plan = preserve_unconsumed_grouping(
                    ExecPlan::Rename {
                        input: Box::new(in_plan),
                        pairs: pairs.clone(),
                    },
                    &mut out_tt,
                    &pairs,
                );
                (
                    ExecExpr::Rel(Box::new(plan)),
                    LTy::new(Ty::Table(out_tt), outer_tags),
                )
            }
            "derive" => {
                let mut items = Vec::new();
                let mut out_tt = in_tt;
                unsummarize(&mut out_tt);
                for arg in args {
                    let CallArg::Named { name, value, .. } = arg else {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`derive` expects `col_name: expr` arguments",
                            )
                            .with_span(arg.span()),
                        );
                        continue;
                    };
                    // Detect `bucket(.col, cuts: [...], labels: [...])` built-in declassifier.
                    if let ExprKind::Call {
                        callee,
                        args: bargs,
                    } = &value.kind
                        && let ExprKind::Ident(fn_name) = &callee.kind
                        && fn_name == "bucket"
                    {
                        if let Some((item, spec)) =
                            self.check_bucket_call(&name.name, bargs, &out_tt, value.span)
                        {
                            upsert_col(&mut out_tt.cols, spec);
                            items.push(item);
                        }
                        continue;
                    }
                    // Detect `coarsen(.col, allow: [...], other: "...")` built-in declassifier.
                    if let ExprKind::Call {
                        callee,
                        args: cargs,
                    } = &value.kind
                        && let ExprKind::Ident(fn_name) = &callee.kind
                        && fn_name == "coarsen"
                    {
                        if let Some((item, spec)) =
                            self.check_coarsen_call(&name.name, cargs, &out_tt, value.span)
                        {
                            upsert_col(&mut out_tt.cols, spec);
                            items.push(item);
                        }
                        continue;
                    }
                    let (re, re_ty, re_tags) =
                        self.check_row_expr(value, &out_tt.cols, env, None, false);
                    let scalar_ty = re_ty.to_scalar_ty().unwrap_or_else(|| {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!("derived column `{}` must have a scalar type", name.name),
                            )
                            .with_span(value.span),
                        );
                        ScalarTy::Unit
                    });
                    let is_bucketed =
                        crate::runtime::ir::is_exec_row_expr_coarsened(&re, &out_tt.cols)
                            && crate::core::check::valid_bucketed_ty(&scalar_ty);
                    let spec = ColSpec {
                        name: name.name.clone(),
                        ty: scalar_ty,
                        tags: re_tags,
                        bucketed: is_bucketed,
                        agg_kind: AggKind::Raw,
                    };
                    upsert_col(&mut out_tt.cols, spec.clone());
                    items.push(ExecDeriveItem::ColExpr {
                        name: name.name.clone(),
                        expr: Box::new(re),
                        spec,
                    });
                }
                let plan = preserve_unconsumed_grouping(
                    ExecPlan::Derive {
                        input: Box::new(in_plan),
                        items,
                    },
                    &mut out_tt,
                    &[],
                );
                (
                    ExecExpr::Rel(Box::new(plan)),
                    LTy::new(Ty::Table(out_tt), outer_tags),
                )
            }
            "sort_by" | "sort_desc" => {
                let default_dir = if verb == "sort_desc" {
                    SortDir::Desc
                } else {
                    SortDir::Asc
                };
                if args.is_empty() {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`{verb}` requires at least one sort column"),
                        )
                        .with_span(span),
                    );
                }
                let mut keys: Vec<(Ident, SortDir)> = Vec::new();
                let mut key_tags = TagSet::empty();
                let mut last_was_bare_col = false;
                for arg in args {
                    let CallArg::Positional(e) = arg else {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!("`{verb}` does not accept named arguments"),
                            )
                            .with_span(span),
                        );
                        last_was_bare_col = false;
                        continue;
                    };
                    if let ExprKind::Atom(dir_atom) = &e.kind
                        && (dir_atom == "asc" || dir_atom == "desc")
                    {
                        if last_was_bare_col && let Some(prev) = keys.last_mut() {
                            prev.1 = if dir_atom == "desc" {
                                SortDir::Desc
                            } else {
                                SortDir::Asc
                            };
                            last_was_bare_col = false;
                            continue;
                        }
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!(
                                    "`:{dir_atom}` in `{verb}` must follow a `.column` argument"
                                ),
                            )
                            .with_span(e.span),
                        );
                        last_was_bare_col = false;
                        continue;
                    }
                    let is_bare = matches!(&e.kind, ExprKind::DotField(_));
                    if let Some((col_name, col_dir)) = self.check_sort_key_expr(
                        e,
                        &in_tt,
                        default_dir,
                        &format!("`{verb}`"),
                        "sort",
                    ) {
                        if keys.iter().any(|(k, _)| k == &col_name) {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!("duplicate sort column `.{col_name}` in `{verb}`"),
                                )
                                .with_span(e.span),
                            );
                        } else if let Some(c) = in_tt.find_col(&col_name) {
                            key_tags = key_tags.union(&c.tags);
                            keys.push((col_name, col_dir));
                        }
                    }
                    last_was_bare_col = is_bare;
                }
                let mut out_tt = in_tt;
                for c in &mut out_tt.cols {
                    c.agg_kind = AggKind::Raw;
                }
                out_tt.order_tags = out_tt.order_tags.union(&key_tags);
                out_tt.grouped_by = None;
                out_tt.summarized = false;
                out_tt.distinct_by = None;
                (
                    ExecExpr::Rel(Box::new(ExecPlan::Sort {
                        input: Box::new(in_plan),
                        keys,
                    })),
                    LTy::new(Ty::Table(out_tt), outer_tags),
                )
            }
            "distinct" => {
                let mut cols = Vec::new();
                let mut key_tags = TagSet::empty();
                if args.is_empty() {
                    for c in &in_tt.cols {
                        if !crate::core::check::is_equatable_ty(&c.ty.to_ty()) {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!(
                                        "`distinct` column `.{}` of type `{:?}` is not equatable",
                                        c.name, c.ty
                                    ),
                                )
                                .with_span(span),
                            );
                        }
                        key_tags = key_tags.union(&c.tags);
                    }
                } else {
                    for arg in args {
                        if let CallArg::Positional(e) = arg
                            && let ExprKind::DotField(m) = &e.kind
                        {
                            if let Some(c) = in_tt.find_col(&m.name) {
                                if !crate::core::check::is_equatable_ty(&c.ty.to_ty()) {
                                    self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::TypeError,
                                            format!(
                                                "`distinct` column `.{}` of type `{:?}` is not equatable",
                                                c.name, c.ty
                                            ),
                                        )
                                        .with_span(m.span),
                                    );
                                }
                                key_tags = key_tags.union(&c.tags);
                                cols.push(m.name.clone());
                            } else {
                                self.unknown_column(
                                    format!("unknown column `.{}` in `distinct`", m.name),
                                    &m.name,
                                    &in_tt.cols,
                                    m.span,
                                );
                            }
                        }
                    }
                }
                if !args.is_empty()
                    && (cols.len() != args.len() || !crate::core::check::distinct_idents(&cols))
                {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`distinct` expects distinct column references",
                        )
                        .with_span(span),
                    );
                }
                let key_count = if args.is_empty() {
                    in_tt.cols.len()
                } else {
                    cols.len()
                };
                let ord_dep = if key_count == in_tt.cols.len() {
                    TagSet::empty()
                } else {
                    in_tt.order_tags.clone()
                };
                let mut out_tt = in_tt;
                out_tt.row_tags = out_tt.row_tags.union(&key_tags).union(&ord_dep);
                unsummarize(&mut out_tt);
                let plan = preserve_unconsumed_grouping(
                    ExecPlan::Distinct {
                        input: Box::new(in_plan),
                        cols,
                    },
                    &mut out_tt,
                    &[],
                );
                (
                    ExecExpr::Rel(Box::new(plan)),
                    LTy::new(Ty::Table(out_tt), outer_tags),
                )
            }
            "dedupe_by" => self.check_dedupe_by_verb(in_plan, in_tt, outer_tags, args, span),
            "limit" => {
                let n = match args.first() {
                    Some(CallArg::Positional(Expr {
                        kind: ExprKind::Int(raw),
                        ..
                    })) => raw.replace('_', "").parse::<u64>().unwrap_or(0),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`limit` expects a non-negative integer literal",
                            )
                            .with_span(span),
                        );
                        0
                    }
                };
                let mut out_tt = in_tt;
                for c in &mut out_tt.cols {
                    c.agg_kind = AggKind::Raw;
                }
                out_tt.row_tags = out_tt.row_tags.union(&out_tt.order_tags);
                out_tt.grouped_by = None;
                out_tt.summarized = false;
                out_tt.distinct_by = None;
                (
                    ExecExpr::Rel(Box::new(ExecPlan::Limit {
                        input: Box::new(in_plan),
                        n: BigInt::from(n),
                    })),
                    LTy::new(Ty::Table(out_tt), outer_tags),
                )
            }
            "group_by" => {
                let mut keys = Vec::new();
                let mut key_tags = TagSet::empty();
                for arg in args {
                    if let CallArg::Positional(e) = arg
                        && let ExprKind::DotField(m) = &e.kind
                    {
                        if let Some(c) = in_tt.find_col(&m.name) {
                            key_tags = key_tags.union(&c.tags);
                            keys.push(m.name.clone());
                        } else {
                            self.unknown_column(
                                format!("unknown grouping column `.{}`", m.name),
                                &m.name,
                                &in_tt.cols,
                                m.span,
                            );
                        }
                    }
                }
                let mut out_tt = in_tt;
                for c in &mut out_tt.cols {
                    c.agg_kind = if keys.contains(&c.name) {
                        AggKind::GroupKey
                    } else {
                        AggKind::Raw
                    };
                }
                out_tt.row_tags = out_tt.row_tags.union(&key_tags);
                out_tt.grouped_by = Some(keys.clone());
                out_tt.summarized = false;
                out_tt.distinct_by = None;
                (
                    ExecExpr::Rel(Box::new(ExecPlan::GroupBy {
                        input: Box::new(in_plan),
                        keys,
                    })),
                    LTy::new(Ty::Table(out_tt), outer_tags),
                )
            }
            "summarize" => self.check_summarize_verb(in_plan, in_tt, outer_tags, args, span, env),
            "suppress_small_groups" => {
                self.check_suppress_verb(in_plan, in_tt, outer_tags, args, span, pc)
            }
            "shuffle" => self.check_shuffle_verb(
                in_plan, in_tt, outer_tags, args, span, env, pc, scope, ret_ctx,
            ),
            "suppress_small_cells" => {
                self.check_suppress_cells_verb(in_plan, in_tt, outer_tags, args, span, pc)
            }
            "format_csv" => self.check_format_csv_call(
                ExecExpr::Rel(Box::new(in_plan)),
                &in_tt,
                &outer_tags,
                args,
                span,
                env,
                pc,
                scope,
                ret_ctx,
            ),
            "window" => self.check_window_verb(in_plan, in_tt, outer_tags, args, span, env),
            "fill_gaps" => self.check_fill_gaps_verb(in_plan, in_tt, outer_tags, args, span),
            "pivot_wider" => self.check_pivot_wider_verb(in_plan, in_tt, outer_tags, args, span),
            "unnest_split" | "unnest_json_array" => {
                let parsed = args.split_first().and_then(|(first, rest)| {
                    let CallArg::Positional(first) = first else {
                        return None;
                    };
                    let ExprKind::DotField(col) = &first.kind else {
                        return None;
                    };
                    match (verb, rest) {
                        ("unnest_json_array", []) => Some((col, None)),
                        ("unnest_split", [CallArg::Named { name, value, .. }])
                            if name.name == "sep" =>
                        {
                            match &value.kind {
                                ExprKind::Text { value, .. } if !value.is_empty() => {
                                    Some((col, Some(value.clone())))
                                }
                                _ => None,
                            }
                        }
                        _ => None,
                    }
                });
                let Some((col, separator)) = parsed else {
                    let message = if verb == "unnest_split" {
                        "`unnest_split` expects `(.column, sep: \"non-empty text\")`"
                    } else {
                        "`unnest_json_array` expects `(.column)`"
                    };
                    self.diags
                        .push(Diagnostic::error(DiagCode::TypeError, message).with_span(span));
                    return (
                        ExecExpr::Rel(Box::new(in_plan)),
                        LTy::new(Ty::Table(in_tt), outer_tags),
                    );
                };
                if in_tt.find_col(&col.name).is_none() {
                    self.unknown_column(
                        format!("unknown column `.{}`", col.name),
                        &col.name,
                        &in_tt.cols,
                        col.span,
                    );
                    return (
                        ExecExpr::Rel(Box::new(in_plan)),
                        LTy::new(Ty::Table(in_tt), outer_tags),
                    );
                }
                match crate::core::check::unnest_table_ty(in_tt.clone(), &col.name) {
                    Ok(out) => (
                        ExecExpr::Rel(Box::new(ExecPlan::Unnest {
                            input: Box::new(in_plan),
                            col: col.name.clone(),
                            separator,
                        })),
                        LTy::new(Ty::Table(out), outer_tags),
                    ),
                    Err(e) => {
                        self.diags.push(
                            Diagnostic::error(DiagCode::TypeError, e.to_string())
                                .with_span(col.span),
                        );
                        (
                            ExecExpr::Rel(Box::new(in_plan)),
                            LTy::new(Ty::Table(in_tt), outer_tags),
                        )
                    }
                }
            }
            "pivot_longer" => self.check_pivot_longer_verb(in_plan, in_tt, outer_tags, args, span),
            "crosstab" => self.check_crosstab_verb(in_plan, in_tt, outer_tags, args, span),
            "cross_join" | "union_by_name" => {
                let [CallArg::Positional(other)] = args else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`{verb}` requires one table argument"),
                        )
                        .with_span(span),
                    );
                    return (
                        ExecExpr::Rel(Box::new(in_plan)),
                        LTy::new(Ty::Table(in_tt), outer_tags),
                    );
                };
                let (right, other_lty) = self.check_expr(other, env, None, pc, scope, ret_ctx);
                let Ty::Table(other_tt) = &other_lty.ty else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`{verb}` requires a table argument"),
                        )
                        .with_span(other.span),
                    );
                    return (
                        ExecExpr::Rel(Box::new(in_plan)),
                        LTy::new(Ty::Table(in_tt), outer_tags),
                    );
                };
                let mut right = expr_to_plan(right);
                let mut left = in_plan;
                let mut cols = in_tt.cols.clone();
                let plan = if verb == "cross_join" {
                    if other_tt
                        .cols
                        .iter()
                        .any(|col| in_tt.find_col(&col.name).is_some())
                    {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`cross_join` requires distinct column names across both tables",
                            )
                            .with_span(span),
                        );
                    }
                    cols.extend(other_tt.cols.iter().cloned());
                    let mut key = self.fresh("cross_key");
                    while in_tt.find_col(&key).is_some() || other_tt.find_col(&key).is_some() {
                        key = self.fresh("cross_key");
                    }
                    crate::runtime::lower_core::cross_join_plan(left, right, key)
                } else {
                    for col in &mut cols {
                        if let Some(other) = other_tt.find_col(&col.name) {
                            if col.ty != other.ty {
                                let widened = ensure_option_scalar(&col.ty);
                                if widened == ensure_option_scalar(&other.ty) {
                                    col.ty = widened;
                                    col.bucketed = false;
                                } else {
                                    self.diags.push(Diagnostic::error(
                                        DiagCode::TypeError, format!("column `.{}` has incompatible types across `union_by_name`", col.name),
                                    ).with_span(span));
                                }
                            }
                            col.tags = col.tags.union(&other.tags);
                            col.bucketed &= other.bucketed;
                        } else {
                            col.ty = ensure_option_scalar(&col.ty);
                            col.bucketed = false;
                        }
                    }
                    cols.extend(
                        other_tt
                            .cols
                            .iter()
                            .filter(|col| in_tt.find_col(&col.name).is_none())
                            .cloned()
                            .map(|mut col| {
                                col.ty = ensure_option_scalar(&col.ty);
                                col.bucketed = false;
                                col
                            }),
                    );
                    left = crate::runtime::lower_core::align_named_union(left, &in_tt, &cols);
                    right = crate::runtime::lower_core::align_named_union(right, other_tt, &cols);
                    ExecPlan::Union {
                        left: Box::new(left),
                        right: Box::new(right),
                    }
                };
                for col in &mut cols {
                    col.agg_kind = AggKind::Raw;
                }
                let out_tt = TableTy {
                    cols,
                    row_tags: in_tt.row_tags.union(&other_tt.row_tags),
                    order_tags: in_tt.order_tags.union(&other_tt.order_tags),
                    ..TableTy::default()
                };
                (
                    ExecExpr::Rel(Box::new(plan)),
                    LTy::new(Ty::Table(out_tt), outer_tags.union(&other_lty.tags)),
                )
            }
            "union" => {
                let Some(CallArg::Positional(other_e)) = args.first() else {
                    self.diags.push(
                        Diagnostic::error(DiagCode::TypeError, "`union` requires 1 table argument")
                            .with_span(span),
                    );
                    return (
                        ExecExpr::Rel(Box::new(in_plan)),
                        LTy::new(Ty::Table(in_tt), outer_tags),
                    );
                };
                let (oex, olty) = self.check_expr(other_e, env, None, pc, scope, ret_ctx);
                let mut out_tt = in_tt;
                clear_table_grouping(&mut out_tt);
                if let Ty::Table(ott) = &olty.ty {
                    if ott.cols.len() != out_tt.cols.len()
                        || out_tt
                            .cols
                            .iter()
                            .zip(&ott.cols)
                            .any(|(a, b)| a.name != b.name || a.ty != b.ty)
                    {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`union` requires tables with matching column names and types",
                            )
                            .with_span(span),
                        );
                    } else {
                        for (a, b) in out_tt.cols.iter_mut().zip(&ott.cols) {
                            a.tags = a.tags.union(&b.tags);
                            a.bucketed = a.bucketed && b.bucketed;
                            a.agg_kind = AggKind::Raw;
                        }
                        out_tt.row_tags = out_tt.row_tags.union(&ott.row_tags);
                        out_tt.order_tags = out_tt.order_tags.union(&ott.order_tags);
                    }
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`union` argument must be a `Table`",
                        )
                        .with_span(other_e.span),
                    );
                }
                let rplan = expr_to_plan(oex);
                (
                    ExecExpr::Rel(Box::new(ExecPlan::Union {
                        left: Box::new(in_plan),
                        right: Box::new(rplan),
                    })),
                    LTy::new(Ty::Table(out_tt), outer_tags.union(&olty.tags)),
                )
            }
            "redact" => {
                let col_name = match args.first() {
                    Some(CallArg::Positional(Expr {
                        kind: ExprKind::DotField(m),
                        ..
                    })) => m.name.clone(),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`redact` expects a `.column` argument",
                            )
                            .with_span(span),
                        );
                        String::new()
                    }
                };
                let mut out_tt = in_tt;
                clear_table_grouping(&mut out_tt);
                if let Some(c) = out_tt.cols.iter_mut().find(|c| c.name == col_name) {
                    if !matches!(&c.ty, ScalarTy::Text)
                        && !matches!(&c.ty, ScalarTy::Option(inner) if matches!(inner.as_ref(), ScalarTy::Text))
                    {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!(
                                    "`redact` column `.{col_name}` must have type `Text` or `Text?`, found `{:?}`",
                                    c.ty
                                ),
                            )
                            .with_span(span),
                        );
                    }
                    c.ty = ScalarTy::Text;
                    c.tags = c.tags.structurally_cleared(&c.tags).union(pc);
                    c.bucketed = false;
                } else if !col_name.is_empty() {
                    self.unknown_column(
                        format!("unknown column `.{col_name}` in `redact`"),
                        &col_name,
                        &out_tt.cols,
                        span,
                    );
                }
                (
                    ExecExpr::Rel(Box::new(ExecPlan::Redact {
                        input: Box::new(in_plan),
                        col: col_name,
                        replacement: "[REDACTED]".to_string(),
                    })),
                    LTy::new(Ty::Table(out_tt), outer_tags),
                )
            }
            "pseudonymize" => {
                let col_name = match args.first() {
                    Some(CallArg::Positional(Expr {
                        kind: ExprKind::DotField(m),
                        ..
                    })) => m.name.clone(),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`pseudonymize` expects `.column, key: secret`",
                            )
                            .with_span(span),
                        );
                        String::new()
                    }
                };
                let mut key_expr: Option<&Expr> = None;
                let mut version: Option<String> = None;
                let mut clears: Option<Vec<String>> = None;
                for arg in args.iter().skip(1) {
                    match arg {
                        CallArg::Positional(e) => {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    "unexpected positional argument in `pseudonymize`",
                                )
                                .with_span(e.span),
                            );
                        }
                        CallArg::Named { name, value, .. } if name.name == "key" => {
                            if key_expr.is_some() {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "duplicate `key:` argument in `pseudonymize`",
                                    )
                                    .with_span(name.span),
                                );
                            } else {
                                key_expr = Some(value);
                            }
                        }
                        CallArg::Named { name, value, .. } if name.name == "version" => {
                            if version.is_some() {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "duplicate `version:` argument in `pseudonymize`",
                                    )
                                    .with_span(name.span),
                                );
                                continue;
                            }
                            match &value.kind {
                                ExprKind::Text { value: v, .. }
                                    if !v.is_empty()
                                        && v.bytes().all(|b| {
                                            b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
                                        }) =>
                                {
                                    version = Some(v.clone());
                                }
                                _ => {
                                    self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::TypeError,
                                            "`pseudonymize` version must be a non-empty ASCII alphanumeric string literal containing only `_` or `-` separators",
                                        )
                                        .with_span(value.span),
                                    );
                                }
                            }
                        }
                        CallArg::Named { name, value, .. } if name.name == "clears" => {
                            if clears.is_some() {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "duplicate `clears:` argument in `pseudonymize`",
                                    )
                                    .with_span(name.span),
                                );
                                continue;
                            }
                            match &value.kind {
                                ExprKind::List(items) => {
                                    let mut tags = Vec::new();
                                    for item in items {
                                        let tag = match &item.kind {
                                            ExprKind::Ident(t) => Some(t.clone()),
                                            ExprKind::Text { value: t, .. } => Some(t.clone()),
                                            _ => None,
                                        };
                                        if let Some(tag) = tag {
                                            if tag == "secret" {
                                                self.diags.push(
                                                    Diagnostic::error(
                                                        DiagCode::PrivacyError,
                                                        "`pseudonymize` cannot clear the `secret` tag",
                                                    )
                                                    .with_span(item.span),
                                                );
                                            } else if tag.is_empty() {
                                                self.diags.push(
                                                    Diagnostic::error(
                                                        DiagCode::TypeError,
                                                        "`pseudonymize` clears tags must be non-empty",
                                                    )
                                                    .with_span(item.span),
                                                );
                                            } else {
                                                tags.push(tag);
                                            }
                                        } else {
                                            self.diags.push(
                                                Diagnostic::error(
                                                    DiagCode::TypeError,
                                                    "`pseudonymize` clears must be a list of tag identifiers or string literals",
                                                )
                                                .with_span(item.span),
                                            );
                                        }
                                    }
                                    tags.sort();
                                    tags.dedup();
                                    clears = Some(tags);
                                }
                                _ => {
                                    self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::TypeError,
                                            "`pseudonymize` clears must be a list literal `[tag1, ...]`",
                                        )
                                        .with_span(value.span),
                                    );
                                }
                            }
                        }
                        CallArg::Named { name, .. } => {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!("unknown argument `{}:` in `pseudonymize`", name.name),
                                )
                                .with_span(name.span),
                            );
                        }
                    }
                }
                let secret_ex = if let Some(ke) = key_expr {
                    let (sex, slty) = self.check_expr(ke, env, None, pc, scope, ret_ctx);
                    if !matches!(slty.ty, Ty::Secret(_) | Ty::FakeSecret) {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::CapabilityError,
                                "`pseudonymize(..., key: ...)` requires a `Secret` capability",
                            )
                            .with_span(ke.span),
                        );
                    }
                    sex
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::CapabilityError,
                            "`pseudonymize` requires a `key: secret` argument",
                        )
                        .with_span(span),
                    );
                    ExecExpr::Lit(Literal::Unit)
                };
                let clears = clears.unwrap_or_else(|| vec!["pii".to_string()]);
                let mut out_tt = in_tt;
                clear_table_grouping(&mut out_tt);
                if let Some(c) = out_tt.cols.iter_mut().find(|c| c.name == col_name) {
                    if !crate::core::check::is_equatable_ty(&c.ty.to_ty()) {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!(
                                    "`pseudonymize` column `.{col_name}` of type `{:?}` is not equatable",
                                    c.ty
                                ),
                            )
                            .with_span(span),
                        );
                    }
                    c.ty = ScalarTy::Text;
                    c.tags = c
                        .tags
                        .structurally_cleared(&TagSet::of_list(clears.clone()))
                        .union(pc);
                    c.bucketed = false;
                } else if !col_name.is_empty() {
                    self.unknown_column(
                        format!("unknown column `.{col_name}` in `pseudonymize`"),
                        &col_name,
                        &out_tt.cols,
                        span,
                    );
                }
                (
                    ExecExpr::Rel(Box::new(ExecPlan::Pseudonymize {
                        input: Box::new(in_plan),
                        col: col_name,
                        secret: Box::new(secret_ex),
                        version,
                        clears,
                    })),
                    LTy::new(Ty::Table(out_tt), outer_tags),
                )
            }
            "asof_join" => self.check_asof_join(
                in_plan, in_tt, outer_tags, args, span, env, pc, scope, ret_ctx,
            ),
            "join_one"
            | "join_many_to_one"
            | "join_many"
            | "left_join_one"
            | "left_join_many_to_one"
            | "left_join_many"
            | "full_join"
            | "semi_join"
            | "anti_join" => {
                let kind = match verb {
                    "join_one" => JoinKind::InnerOne,
                    "join_many_to_one" => JoinKind::InnerManyToOne,
                    "join_many" => JoinKind::InnerMany,
                    "left_join_one" => JoinKind::LeftOne,
                    "left_join_many" | "full_join" => JoinKind::LeftMany,
                    "left_join_many_to_one" => JoinKind::LeftManyToOne,
                    "semi_join" => JoinKind::Semi,
                    _ => JoinKind::Anti,
                };
                self.check_join_verb(
                    kind,
                    verb == "full_join",
                    in_plan,
                    in_tt,
                    outer_tags,
                    args,
                    span,
                    env,
                    pc,
                    scope,
                    ret_ctx,
                )
            }
            _ => {
                let mut diag = Diagnostic::error(
                    DiagCode::TypeError,
                    format!("unknown table pipeline verb `{verb}`"),
                )
                .with_span(verb_span);
                match verb {
                    "count" => {
                        diag = diag.with_hint(
                            "`.count()` is a `Table` method, not a `|>` pipeline verb; call `tbl.count()` instead (or bind the pipeline result first)",
                        );
                    }
                    "empty?" => {
                        diag = diag.with_hint(
                            "`.empty?` is a `Table` property, not a `|>` pipeline verb; access `tbl.empty?` without `()` instead",
                        );
                    }
                    "first!" => {
                        diag = diag.with_hint(
                            "`.first!` is a `Table` property, not a `|>` pipeline verb; access `tbl.first!` without `()` instead",
                        );
                    }
                    "first" => {
                        diag = diag.with_hint(
                            "`Table` has property `.first!` (not a `|>` pipeline verb or `.first`); access `tbl.first!` without `()` instead (check `tbl.empty?` first if it may be empty)",
                        );
                    }
                    "profile" => {
                        diag = diag.with_hint(
                            "`.profile()` is a `Table` method, not a `|>` pipeline verb; call `tbl.profile()` instead",
                        );
                    }
                    "sum" | "mean" | "stddev" => {
                        diag = diag.with_hint(format!(
                            "`.{verb}(.col)` is a `Table` method, not a `|>` pipeline verb; call `tbl.{verb}(.col)` or use `|> summarize(...)` instead"
                        ));
                    }
                    "filter" => {
                        diag = diag.with_hint("did you mean `where`?");
                    }
                    "mutate" => {
                        diag = diag.with_hint("did you mean `derive`?");
                    }
                    "sort" | "order_by" | "arrange" => {
                        diag = diag.with_hint("did you mean `sort_by` or `sort_desc`?");
                    }
                    "head" | "take" => {
                        diag = diag.with_hint("did you mean `limit`?");
                    }
                    "agg" | "aggregate" => {
                        diag = diag.with_hint("did you mean `summarize`?");
                    }
                    _ => {
                        if let Some(best) = nearest(verb, TABLE_VERBS.iter().copied()) {
                            diag = diag.with_hint(format!("did you mean `{best}`?"));
                        }
                    }
                }
                self.diags.push(diag);
                (
                    ExecExpr::Rel(Box::new(in_plan)),
                    LTy::new(Ty::Table(in_tt), outer_tags),
                )
            }
        }
    }

    fn check_bucket_call(
        &mut self,
        out_col: &str,
        args: &[CallArg],
        in_tt: &TableTy,
        span: Span,
    ) -> Option<(ExecDeriveItem, ColSpec)> {
        let source = match args.first() {
            Some(CallArg::Positional(Expr {
                kind: ExprKind::DotField(m),
                ..
            })) => m.name.clone(),
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`bucket` expects `.col, cuts: [...], labels: [...]`",
                    )
                    .with_span(span),
                );
                return None;
            }
        };
        let Some(src_col) = in_tt.find_col(&source) else {
            self.unknown_column(
                format!("unknown column `.{source}` in `bucket`"),
                &source,
                &in_tt.cols,
                span,
            );
            return None;
        };
        let cuts_arg = args.iter().find_map(|a| match a {
            CallArg::Named { name, value, .. } if name.name == "cuts" => Some(value),
            _ => None,
        });
        let labels_arg = args.iter().find_map(|a| match a {
            CallArg::Named { name, value, .. } if name.name == "labels" => Some(value),
            _ => None,
        });
        let target_ty = src_col.ty.to_ty();
        let mut cuts = Vec::new();
        if let Some(Expr {
            kind: ExprKind::List(items),
            ..
        }) = cuts_arg
        {
            for it in items {
                let (e, _) = self.check_expr(
                    it,
                    &HashMap::new(),
                    Some(&target_ty),
                    &TagSet::empty(),
                    LocalScopeKind::Normal,
                    None,
                );
                if let Some(l) = e.into_lit() {
                    cuts.push(l);
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::PrivacyError,
                            "`bucket` cuts must be compile-time constant literals",
                        )
                        .with_span(it.span),
                    );
                }
            }
        } else {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    "`bucket` requires `cuts: [...]` list literal",
                )
                .with_span(span),
            );
        }
        let mut labels = Vec::new();
        if let Some(Expr {
            kind: ExprKind::List(items),
            ..
        }) = labels_arg
        {
            for it in items {
                if let ExprKind::Text { value: s, .. } = &it.kind {
                    labels.push(s.clone());
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::PrivacyError,
                            "`bucket` labels must be compile-time string literals",
                        )
                        .with_span(it.span),
                    );
                }
            }
        } else {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    "`bucket` requires `labels: [...]` list literal",
                )
                .with_span(span),
            );
        }
        if labels.len() != cuts.len() + 1 {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!(
                        "`bucket` requires `labels.len() == cuts.len() + 1` (got {} labels for {} cuts)",
                        labels.len(),
                        cuts.len()
                    ),
                )
                .with_span(span),
            );
        }
        let spec = ColSpec {
            name: out_col.to_string(),
            ty: ScalarTy::Text,
            tags: src_col.tags.remove("untrusted"),
            bucketed: true,
            agg_kind: AggKind::Raw,
        };
        Some((
            ExecDeriveItem::BucketCol {
                name: out_col.to_string(),
                source,
                cuts,
                labels,
            },
            spec,
        ))
    }

    fn check_coarsen_call(
        &mut self,
        out_col: &str,
        args: &[CallArg],
        in_tt: &TableTy,
        span: Span,
    ) -> Option<(ExecDeriveItem, ColSpec)> {
        let source = match args.first() {
            Some(CallArg::Positional(Expr {
                kind: ExprKind::DotField(m),
                ..
            })) => m.name.clone(),
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`coarsen` expects `.col, allow: [...], other: \"...\"`",
                    )
                    .with_span(span),
                );
                return None;
            }
        };
        let Some(src_col) = in_tt.find_col(&source) else {
            self.unknown_column(
                format!("unknown column `.{source}` in `coarsen`"),
                &source,
                &in_tt.cols,
                span,
            );
            return None;
        };
        let is_text = matches!(&src_col.ty, ScalarTy::Text)
            || matches!(&src_col.ty, ScalarTy::Option(inner) if matches!(inner.as_ref(), ScalarTy::Text));
        if !is_text {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!(
                        "`coarsen` requires a `Text` or `Text?` column, found `{:?}` on `.{source}`",
                        src_col.ty
                    ),
                )
                .with_span(span),
            );
            return None;
        }
        let mut valid = true;
        let mut allow_arg: Option<&Expr> = None;
        let mut other_arg: Option<&Expr> = None;
        for arg in args.iter().skip(1) {
            match arg {
                CallArg::Positional(e) => {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`coarsen` expects named arguments `allow: [...]` and `other: \"...\"` after `.col`",
                        )
                        .with_span(e.span),
                    );
                    valid = false;
                }
                CallArg::Named { name, value, .. } if name.name == "allow" => {
                    if allow_arg.is_some() {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "duplicate `allow:` argument in `coarsen`",
                            )
                            .with_span(name.span),
                        );
                        valid = false;
                    } else {
                        allow_arg = Some(value);
                    }
                }
                CallArg::Named { name, value, .. } if name.name == "other" => {
                    if other_arg.is_some() {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "duplicate `other:` argument in `coarsen`",
                            )
                            .with_span(name.span),
                        );
                        valid = false;
                    } else {
                        other_arg = Some(value);
                    }
                }
                CallArg::Named { name, .. } => {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("unknown argument `{}:` in `coarsen`", name.name),
                        )
                        .with_span(name.span),
                    );
                    valid = false;
                }
            }
        }
        let mut allow = Vec::new();
        match allow_arg {
            Some(Expr {
                kind: ExprKind::List(items),
                span: list_span,
            }) => {
                for it in items {
                    if let ExprKind::Text { value: s, .. } = &it.kind {
                        allow.push(s.clone());
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::PrivacyError,
                                "`coarsen` `allow:` entries must be compile-time string literals",
                            )
                            .with_span(it.span),
                        );
                        valid = false;
                    }
                }
                if allow.is_empty() && valid {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`coarsen` requires a non-empty `allow: [...]` list",
                        )
                        .with_span(*list_span),
                    );
                    valid = false;
                }
            }
            Some(other_expr) => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`coarsen` requires `allow: [...]` list literal",
                    )
                    .with_span(other_expr.span),
                );
                valid = false;
            }
            None => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`coarsen` requires `allow: [...]` list literal",
                    )
                    .with_span(span),
                );
                valid = false;
            }
        }
        let other = match other_arg {
            Some(Expr {
                kind: ExprKind::Text { value: s, .. },
                ..
            }) => s.clone(),
            Some(other_expr) => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::PrivacyError,
                        "`coarsen` `other:` must be a compile-time string literal",
                    )
                    .with_span(other_expr.span),
                );
                valid = false;
                String::new()
            }
            None => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`coarsen` requires `other: \"...\"` string literal",
                    )
                    .with_span(span),
                );
                valid = false;
                String::new()
            }
        };
        if !valid {
            return None;
        }
        let spec = ColSpec {
            name: out_col.to_string(),
            ty: ScalarTy::Text,
            tags: src_col.tags.remove("untrusted"),
            bucketed: true,
            agg_kind: AggKind::Raw,
        };
        Some((
            ExecDeriveItem::CoarsenCol {
                name: out_col.to_string(),
                source,
                allow,
                other,
            },
            spec,
        ))
    }

    fn check_sort_key_expr(
        &mut self,
        expr: &Expr,
        in_tt: &TableTy,
        default_dir: SortDir,
        ctx_name: &str,
        entry_label: &str,
    ) -> Option<(Ident, SortDir)> {
        match &expr.kind {
            ExprKind::DotField(m) => {
                if in_tt.find_col(&m.name).is_some() {
                    Some((m.name.clone(), default_dir))
                } else {
                    self.unknown_column(
                        format!("unknown {entry_label} column `.{}` in {ctx_name}", m.name),
                        &m.name,
                        &in_tt.cols,
                        m.span,
                    );
                    None
                }
            }
            ExprKind::Call { callee, args } if matches!(&callee.kind, ExprKind::Ident(n) if n == "asc" || n == "desc") =>
            {
                let ExprKind::Ident(fname) = &callee.kind else {
                    return None;
                };
                let dir = if fname == "desc" {
                    SortDir::Desc
                } else {
                    SortDir::Asc
                };
                if args.len() != 1 {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`{fname}(.col)` in {ctx_name} expects 1 `.column` argument"),
                        )
                        .with_span(expr.span),
                    );
                    return None;
                }
                let Some(CallArg::Positional(Expr {
                    kind: ExprKind::DotField(m),
                    ..
                })) = args.first()
                else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`{fname}(.col)` in {ctx_name} expects a `.column` argument"),
                        )
                        .with_span(expr.span),
                    );
                    return None;
                };
                if in_tt.find_col(&m.name).is_some() {
                    Some((m.name.clone(), dir))
                } else {
                    self.unknown_column(
                        format!("unknown {entry_label} column `.{}` in {ctx_name}", m.name),
                        &m.name,
                        &in_tt.cols,
                        m.span,
                    );
                    None
                }
            }
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!("{ctx_name} entries must be `.col`, `asc(.col)`, or `desc(.col)`"),
                    )
                    .with_span(expr.span),
                );
                None
            }
        }
    }

    fn parse_dedupe_order_spec(
        &mut self,
        expr: &Expr,
        in_tt: &TableTy,
    ) -> Option<(Ident, SortDir)> {
        self.check_sort_key_expr(
            expr,
            in_tt,
            SortDir::Asc,
            "`dedupe_by(order_by: ...)`",
            "`order_by`",
        )
    }

    fn check_dedupe_by_verb(
        &mut self,
        in_plan: ExecPlan,
        in_tt: TableTy,
        outer_tags: TagSet,
        args: &[CallArg],
        span: Span,
    ) -> (ExecExpr, LTy) {
        let mut keys: Vec<Ident> = Vec::new();
        let mut key_tags = TagSet::empty();
        let mut order_by: Vec<(Ident, SortDir)> = Vec::new();
        let mut ord_tags = TagSet::empty();
        let mut keep = DedupeKeep::First;
        let mut seen_order = false;
        let mut seen_keep = false;
        let mut saw_pos_err = false;

        for arg in args {
            match arg {
                CallArg::Positional(Expr {
                    kind: ExprKind::DotField(m),
                    ..
                }) => {
                    if let Some(c) = in_tt.find_col(&m.name) {
                        if keys.contains(&m.name) {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!("duplicate key column `.{}` in `dedupe_by`", m.name),
                                )
                                .with_span(m.span),
                            );
                        } else {
                            key_tags = key_tags.union(&c.tags);
                            keys.push(m.name.clone());
                        }
                    } else {
                        saw_pos_err = true;
                        self.unknown_column(
                            format!("unknown key column `.{}` in `dedupe_by`", m.name),
                            &m.name,
                            &in_tt.cols,
                            m.span,
                        );
                    }
                }
                CallArg::Positional(e) => {
                    saw_pos_err = true;
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`dedupe_by` positional key arguments must be `.column` references",
                        )
                        .with_span(e.span),
                    );
                }
                CallArg::Named { name, value, .. } if name.name == "order_by" => {
                    if seen_order {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "duplicate `order_by:` argument in `dedupe_by`",
                            )
                            .with_span(name.span),
                        );
                        continue;
                    }
                    seen_order = true;
                    match &value.kind {
                        ExprKind::List(items) => {
                            if items.is_empty() {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "`dedupe_by` `order_by: [...]` cannot be empty",
                                    )
                                    .with_span(value.span),
                                );
                            }
                            for it in items {
                                if let Some((col, dir)) = self.parse_dedupe_order_spec(it, &in_tt) {
                                    if let Some(c) = in_tt.find_col(&col) {
                                        ord_tags = ord_tags.union(&c.tags);
                                    }
                                    order_by.push((col, dir));
                                }
                            }
                        }
                        _ => {
                            if let Some((col, dir)) = self.parse_dedupe_order_spec(value, &in_tt) {
                                if let Some(c) = in_tt.find_col(&col) {
                                    ord_tags = ord_tags.union(&c.tags);
                                }
                                order_by.push((col, dir));
                            }
                        }
                    }
                }
                CallArg::Named { name, value, .. } if name.name == "keep" => {
                    if seen_keep {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "duplicate `keep:` argument in `dedupe_by`",
                            )
                            .with_span(name.span),
                        );
                        continue;
                    }
                    seen_keep = true;
                    match &value.kind {
                        ExprKind::Atom(a) if a == "first" => keep = DedupeKeep::First,
                        ExprKind::Atom(a) if a == "last" => keep = DedupeKeep::Last,
                        _ => {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    "`dedupe_by` `keep:` must be `:first` or `:last`",
                                )
                                .with_span(value.span),
                            );
                        }
                    }
                }
                CallArg::Named { name, .. } => {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("unknown argument `{}:` in `dedupe_by`", name.name),
                        )
                        .with_span(name.span),
                    );
                }
            }
        }

        if keys.is_empty() && !saw_pos_err {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    "`dedupe_by` requires at least one `.key` column argument",
                )
                .with_span(span),
            );
        }

        let mut out_tt = in_tt;
        for c in &mut out_tt.cols {
            c.agg_kind = AggKind::Raw;
        }
        out_tt.row_tags = out_tt
            .row_tags
            .union(&key_tags)
            .union(&ord_tags)
            .union(&out_tt.order_tags);
        out_tt.grouped_by = None;
        out_tt.summarized = false;
        out_tt.distinct_by = None;
        (
            ExecExpr::Rel(Box::new(ExecPlan::DedupeBy {
                input: Box::new(in_plan),
                keys,
                order_by,
                keep,
            })),
            LTy::new(Ty::Table(out_tt), outer_tags),
        )
    }

    fn check_summarize_verb(
        &mut self,
        in_plan: ExecPlan,
        in_tt: TableTy,
        outer_tags: TagSet,
        args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
    ) -> (ExecExpr, LTy) {
        let group_keys = if in_tt.summarized {
            Vec::new()
        } else {
            in_tt.grouped_by.clone().unwrap_or_default()
        };
        let mut out_cols = Vec::new();
        let mut base_ctx = in_tt.row_tags.clone();
        for gk in &group_keys {
            if let Some(c) = in_tt.find_col(gk) {
                base_ctx = base_ctx.union(&c.tags);
                out_cols.push(ColSpec {
                    name: c.name.clone(),
                    ty: c.ty.clone(),
                    tags: c.tags.clone(),
                    bucketed: c.bucketed,
                    agg_kind: AggKind::GroupKey,
                });
            }
        }

        let group_key_cols = out_cols.clone();
        let mut agg_items = Vec::new();
        let mut post_derives: Vec<ExecDeriveItem> = Vec::new();
        let mut post_drops: Vec<Ident> = Vec::new();
        let mut distinct_key: Option<Ident> = None;

        for arg in args {
            let CallArg::Named { name, value, .. } = arg else {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`summarize` expects `name: agg(...)` arguments",
                    )
                    .with_span(arg.span()),
                );
                continue;
            };
            if is_direct_agg_call(value) {
                if let Some((item, spec, dk)) =
                    self.check_agg_call(&name.name, value, &in_tt, &base_ctx, env)
                {
                    if distinct_key.is_none() {
                        distinct_key = dk;
                    }
                    agg_items.push(item);
                    upsert_col(&mut out_cols, spec);
                }
                continue;
            }

            let mut extracted_specs: Vec<ColSpec> = Vec::new();
            let rewritten = self.extract_post_agg_calls(
                value,
                &in_tt,
                &base_ctx,
                env,
                &mut agg_items,
                &mut distinct_key,
                &mut extracted_specs,
                &mut post_drops,
            );
            let mut expr_cols = group_key_cols.clone();
            expr_cols.extend(extracted_specs.iter().cloned());
            let (re, re_ty, re_tags) =
                self.check_row_expr(&rewritten, &expr_cols, env, None, false);
            let scalar_ty = re_ty.to_scalar_ty().unwrap_or_else(|| {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!("summary expression `{}` must have a scalar type", name.name),
                    )
                    .with_span(value.span),
                );
                ScalarTy::Unit
            });
            let mut blending_budget = base_ctx.clone();
            for s in &extracted_specs {
                blending_budget = blending_budget.union(&s.tags);
            }
            let has_non_blending = extracted_specs
                .iter()
                .any(|s| s.agg_kind == AggKind::NonBlending);
            let has_blending = extracted_specs
                .iter()
                .any(|s| s.agg_kind == AggKind::Blending);
            let final_agg_kind = if has_non_blending || !re_tags.is_subset(&blending_budget) {
                AggKind::NonBlending
            } else if has_blending {
                AggKind::Blending
            } else {
                AggKind::Raw
            };
            let final_spec = ColSpec {
                name: name.name.clone(),
                ty: scalar_ty,
                tags: re_tags,
                bucketed: false,
                agg_kind: final_agg_kind,
            };
            post_derives.push(ExecDeriveItem::SummaryCol {
                name: name.name.clone(),
                expr: Box::new(re),
                agg_kind: final_agg_kind,
                spec: final_spec.clone(),
            });
            upsert_col(&mut out_cols, final_spec);
        }

        if agg_items.is_empty() {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    "`summarize` requires at least one aggregate",
                )
                .with_span(span),
            );
        }

        let summarize_in = if !group_keys.is_empty() && !matches!(in_plan, ExecPlan::GroupBy { .. })
        {
            ExecPlan::GroupBy {
                input: Box::new(in_plan),
                keys: group_keys.clone(),
            }
        } else if group_keys.is_empty() && in_tt.summarized {
            ExecPlan::GroupBy {
                input: Box::new(in_plan),
                keys: Vec::new(),
            }
        } else {
            in_plan
        };

        let mut plan = ExecPlan::Summarize {
            input: Box::new(summarize_in),
            aggs: agg_items,
            distinct_key: distinct_key.clone(),
        };
        if !post_derives.is_empty() {
            plan = ExecPlan::Derive {
                input: Box::new(plan),
                items: post_derives,
            };
            plan = ExecPlan::Drop {
                input: Box::new(plan),
                cols: post_drops,
            };
        }

        let dk_tags = distinct_key
            .as_deref()
            .and_then(|dk| in_tt.find_col(dk).map(|c| c.tags.clone()))
            .unwrap_or_default();
        let out_tt = TableTy {
            cols: out_cols,
            row_tags: base_ctx.union(&dk_tags),
            order_tags: TagSet::empty(),
            grouped_by: Some(group_keys),
            summarized: true,
            distinct_by: distinct_key,
        };
        (
            ExecExpr::Rel(Box::new(plan)),
            LTy::new(Ty::Table(out_tt), outer_tags),
        )
    }

    fn check_agg_call(
        &mut self,
        out_name: &str,
        expr: &Expr,
        in_tt: &TableTy,
        base_ctx: &TagSet,
        env: &HashMap<Ident, VarBinding>,
    ) -> Option<(ExecAggItem, ColSpec, Option<Ident>)> {
        let ExprKind::Call { callee, args } = &expr.kind else {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    "`summarize` entries must be aggregate calls (`count`, `sum`, `mean`, ...)",
                )
                .with_span(expr.span),
            );
            return None;
        };
        let ExprKind::Ident(agg_name) = &callee.kind else {
            self.diags.push(
                Diagnostic::error(DiagCode::TypeError, "invalid aggregate name")
                    .with_span(callee.span),
            );
            return None;
        };

        if agg_name == "count" {
            return Some((
                ExecAggItem {
                    name: out_name.to_string(),
                    op: ExecAggOp::Core(AggOp::Count),
                    arg: None,
                },
                ColSpec {
                    name: out_name.to_string(),
                    ty: ScalarTy::Int,
                    tags: base_ctx.remove("untrusted"),
                    bucketed: false,
                    agg_kind: AggKind::Blending,
                },
                None,
            ));
        }

        let Some(CallArg::Positional(arg0)) = args.first() else {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!("`{agg_name}` requires a column/expression argument"),
                )
                .with_span(expr.span),
            );
            return None;
        };
        let (re, re_ty, re_tags) = self.check_row_expr(arg0, &in_tt.cols, env, None, false);
        let s_ty = re_ty.to_scalar_ty().unwrap_or(ScalarTy::Unit);
        let distinct_col = if agg_name == "count_distinct" {
            if let ExecRowExpr::Col(c) = &re {
                Some(c.clone())
            } else {
                None
            }
        } else {
            None
        };

        let mut by_tags = TagSet::empty();
        let (op, out_ty) = match agg_name.as_str() {
            "count_if" => {
                if re_ty != Ty::Bool {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`count_if` expects a `Bool` condition, found `{re_ty:?}`"),
                        )
                        .with_span(arg0.span),
                    );
                }
                (ExecAggOp::CountIf, ScalarTy::Int)
            }
            "count_distinct" => (ExecAggOp::Core(AggOp::CountDistinct), ScalarTy::Int),
            "sum" => {
                let num = numeric_core_of_scalar(&s_ty).unwrap_or(ScalarTy::Int);
                (ExecAggOp::Core(AggOp::Sum), num)
            }
            "mean" | "median" => {
                let op = if agg_name == "mean" {
                    AggOp::Mean
                } else {
                    AggOp::Median
                };
                let out_t = match numeric_core_of_scalar(&s_ty) {
                    Some(ScalarTy::Int) | None => ScalarTy::Option(Box::new(ScalarTy::Float)),
                    Some(num) => ScalarTy::Option(Box::new(num)),
                };
                (ExecAggOp::Core(op), out_t)
            }
            "stddev" | "variance" => {
                let op = if agg_name == "stddev" {
                    AggOp::Stddev
                } else {
                    AggOp::Variance
                };
                (
                    ExecAggOp::Core(op),
                    ScalarTy::Option(Box::new(ScalarTy::Float)),
                )
            }
            "percentile" => {
                let q = match args.get(1) {
                    Some(CallArg::Positional(Expr {
                        kind: ExprKind::Decimal(raw),
                        ..
                    })) => raw.parse::<f64>().unwrap_or(0.5),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`percentile(.col, q)` requires a float quantile `q` in [0.0, 1.0]",
                            )
                            .with_span(expr.span),
                        );
                        0.5
                    }
                };
                (
                    ExecAggOp::Core(AggOp::Percentile(Float64::from_f64(q))),
                    ScalarTy::Option(Box::new(ScalarTy::Float)),
                )
            }
            "arg_min" | "arg_max" => {
                let by_arg = match args.as_slice() {
                    [
                        CallArg::Positional(Expr {
                            kind: ExprKind::DotField(_),
                            ..
                        }),
                        CallArg::Named {
                            name,
                            value:
                                value @ Expr {
                                    kind: ExprKind::DotField(by),
                                    ..
                                },
                            ..
                        },
                    ] if name.name == "by" => Some((value, by)),
                    _ => None,
                };
                let Some((value, by)) = by_arg else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`{agg_name}` expects `.value, by: .column`"),
                        )
                        .with_span(expr.span),
                    );
                    return None;
                };
                let (_, by_ty, tags) = self.check_row_expr(value, &in_tt.cols, env, None, false);
                let by_ty = by_ty.to_scalar_ty().unwrap_or(ScalarTy::Unit);
                if !crate::core::check::is_ordered_scalar_ty(
                    &crate::core::check::base_of_scalar(&by_ty).to_ty(),
                ) {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`{agg_name}` requires an ordered `by:` column"),
                        )
                        .with_span(value.span),
                    );
                    return None;
                }
                by_tags = tags;
                let dir = if agg_name == "arg_min" {
                    SortDir::Asc
                } else {
                    SortDir::Desc
                };
                (
                    ExecAggOp::Core(AggOp::ArgExtremum {
                        by: by.name.clone(),
                        dir,
                    }),
                    ensure_option_scalar(&s_ty),
                )
            }
            "min" => (ExecAggOp::Core(AggOp::Min), ensure_option_scalar(&s_ty)),
            "max" => (ExecAggOp::Core(AggOp::Max), ensure_option_scalar(&s_ty)),
            "string_agg" => {
                let Some(Expr {
                    kind: ExprKind::Text { value: sep, .. },
                    ..
                }) = named_expr_arg(args, "sep")
                else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`string_agg` expects `sep:` with a literal Text separator",
                        )
                        .with_span(expr.span),
                    );
                    return None;
                };
                if args.len() != 2 || crate::core::check::base_of_scalar(&s_ty) != &ScalarTy::Text {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`string_agg` expects a Text or Text? argument and a separator",
                        )
                        .with_span(expr.span),
                    );
                    return None;
                }
                (
                    ExecAggOp::Core(AggOp::StringAgg(sep.clone())),
                    ScalarTy::Option(Box::new(ScalarTy::Text)),
                )
            }
            "first" => (ExecAggOp::Core(AggOp::First), ensure_option_scalar(&s_ty)),
            "last" => (ExecAggOp::Core(AggOp::Last), ensure_option_scalar(&s_ty)),
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!("unknown aggregate `{agg_name}`"),
                    )
                    .with_span(callee.span),
                );
                return None;
            }
        };

        let agg_kind = if op.is_blending() {
            AggKind::Blending
        } else {
            AggKind::NonBlending
        };
        let extra_order = if op.is_order_sensitive() {
            &in_tt.order_tags
        } else {
            &TagSet::empty()
        };
        let col_tags = re_tags.union(base_ctx).union(extra_order).union(&by_tags);
        let col_tags = match &op {
            ExecAggOp::Core(op) if op.validates_untrusted(&out_ty) => col_tags.remove("untrusted"),
            _ => col_tags,
        };
        Some((
            ExecAggItem {
                name: out_name.to_string(),
                op,
                arg: Some(re),
            },
            ColSpec {
                name: out_name.to_string(),
                ty: out_ty,
                tags: col_tags,
                bucketed: false,
                agg_kind,
            },
            distinct_col,
        ))
    }

    fn check_suppress_verb(
        &mut self,
        in_plan: ExecPlan,
        in_tt: TableTy,
        outer_tags: TagSet,
        args: &[CallArg],
        span: Span,
        pc: &TagSet,
    ) -> (ExecExpr, LTy) {
        if !in_tt.summarized {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::PrivacyError,
                    "`suppress_small_groups` requires a summarized table (after `summarize(...)`)",
                )
                .with_span(span),
            );
        }
        let mut min_k: u64 = 5;
        let mut distinct_by: Option<Ident> = None;
        let mut mode = SuppressMode::Drop;
        let mut seen_min = false;
        let mut seen_distinct_by = false;
        let mut seen_mode = false;
        for arg in args {
            match arg {
                CallArg::Named { name, value, .. } => {
                    let seen = match name.name.as_str() {
                        "min" => &mut seen_min,
                        "distinct_by" => &mut seen_distinct_by,
                        "mode" => &mut seen_mode,
                        other => {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!(
                                        "unknown argument `{other}:` in `suppress_small_groups`"
                                    ),
                                )
                                .with_span(name.span),
                            );
                            continue;
                        }
                    };
                    if *seen {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!(
                                    "duplicate `{}:` argument in `suppress_small_groups`",
                                    name.name
                                ),
                            )
                            .with_span(name.span),
                        );
                        continue;
                    }
                    *seen = true;
                    match name.name.as_str() {
                        "min" => {
                            if let ExprKind::Int(raw) = &value.kind {
                                min_k = raw.replace('_', "").parse().unwrap_or(0);
                            } else {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::PrivacyError,
                                        "`min:` must be a constant integer",
                                    )
                                    .with_span(value.span),
                                );
                            }
                        }
                        "distinct_by" => {
                            if let ExprKind::DotField(m) = &value.kind {
                                distinct_by = Some(m.name.clone());
                            } else {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "`suppress_small_groups(distinct_by: ...)` expects a `.column` reference",
                                    )
                                    .with_span(value.span),
                                );
                            }
                        }
                        "mode" => {
                            if let ExprKind::Atom(a) = &value.kind {
                                match a.as_str() {
                                    "drop" => mode = SuppressMode::Drop,
                                    "mask" => mode = SuppressMode::MaskComplementary,
                                    other => self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::PrivacyError,
                                            format!("unknown `suppress_small_groups` mode `:{other}` (expected `:drop` or `:mask`)"),
                                        )
                                        .with_span(value.span),
                                    ),
                                }
                            } else {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "`suppress_small_groups(mode: ...)` expects `:drop` or `:mask`",
                                    )
                                    .with_span(value.span),
                                );
                            }
                        }
                        _ => {}
                    }
                }
                CallArg::Positional(e) => {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`suppress_small_groups` expects only named arguments",
                        )
                        .with_span(e.span),
                    );
                }
            }
        }
        let policy_floor = self
            .resolved
            .policy
            .as_ref()
            .and_then(|p| p.min_group_size.to_u64())
            .unwrap_or(5)
            .max(5);
        if min_k < policy_floor {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::PrivacyError,
                    format!(
                        "`suppress_small_groups(min: {min_k})` is below the required minimum group floor ({policy_floor})"
                    ),
                )
                .with_span(span),
            );
        }
        if let Some(ref req_dk) = distinct_by
            && in_tt.distinct_by.as_ref() != Some(req_dk)
        {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::PrivacyError,
                    format!(
                        "`suppress_small_groups(distinct_by: .{req_dk})` requires a matching `count_distinct(.{req_dk})` in `summarize`"
                    ),
                )
                .with_span(span),
            );
        }

        // Apply exact declassification semantics matching `src/core/check.rs` and `privacy.md`:
        // Clears `order_tags`, `Blending` aggregates, and `bucketed` `GroupKey`s.
        // Keeps non-bucketed `GroupKey` tags (in both column and `row_tags`) and `NonBlending`
        // (`median`, `percentile`, `min`, `max`, `first`, `last`) tagged, resetting `agg_kind` to `Raw`.
        let raw_key_tags = TagSet::union_list(
            in_tt
                .cols
                .iter()
                .filter(|c| c.agg_kind == AggKind::GroupKey && !c.bucketed)
                .map(|c| &c.tags),
        );
        let mut out_cols = Vec::with_capacity(in_tt.cols.len());
        for c in &in_tt.cols {
            let new_tags = match c.agg_kind {
                AggKind::Blending => pc.clone(),
                AggKind::GroupKey if c.bucketed => pc.clone(),
                AggKind::GroupKey | AggKind::NonBlending | AggKind::Raw => c.tags.clone(),
            };
            let (new_ty, new_bucketed) = match (mode, c.agg_kind) {
                (SuppressMode::MaskComplementary, AggKind::Blending | AggKind::NonBlending) => {
                    (ensure_option_scalar(&c.ty), false)
                }
                _ => (c.ty.clone(), c.bucketed),
            };
            out_cols.push(ColSpec {
                name: c.name.clone(),
                ty: new_ty,
                tags: new_tags,
                bucketed: new_bucketed,
                agg_kind: AggKind::Raw,
            });
        }
        let out_tt = TableTy {
            cols: out_cols,
            row_tags: raw_key_tags.union(pc),
            order_tags: TagSet::empty(),
            grouped_by: None,
            summarized: false,
            distinct_by: None,
        };
        (
            ExecExpr::Rel(Box::new(ExecPlan::SuppressSmallGroups {
                input: Box::new(in_plan),
                min_k: BigInt::from(min_k),
                distinct_by,
                mode,
            })),
            LTy::new(Ty::Table(out_tt), outer_tags),
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "shuffle checks seed expression in caller scope while clearing order_tags"
    )]
    fn check_shuffle_verb(
        &mut self,
        in_plan: ExecPlan,
        in_tt: TableTy,
        outer_tags: TagSet,
        args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        let mut seed_arg: Option<&Expr> = None;
        for arg in args {
            match arg {
                CallArg::Named { name, value, .. } if name.name == "seed" => {
                    if seed_arg.is_some() {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "duplicate `seed:` argument in `shuffle`",
                            )
                            .with_span(name.span),
                        );
                    } else {
                        seed_arg = Some(value);
                    }
                }
                other => {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`shuffle` expects a single named argument `seed: Int`",
                        )
                        .with_span(other.span()),
                    );
                }
            }
        }
        let seed_ex = if let Some(se) = seed_arg {
            let (ex, lty) = self.check_expr(se, env, Some(&Ty::Int), pc, scope, ret_ctx);
            if lty.ty != Ty::Int {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!("`shuffle(seed: ...)` requires `Int`, found `{:?}`", lty.ty),
                    )
                    .with_span(se.span),
                );
            }
            let mut out_tt = in_tt;
            for c in &mut out_tt.cols {
                c.agg_kind = AggKind::Raw;
            }
            out_tt.order_tags = lty.effective_tags();
            out_tt.grouped_by = None;
            out_tt.summarized = false;
            out_tt.distinct_by = None;
            return (
                ExecExpr::Rel(Box::new(ExecPlan::Shuffle {
                    input: Box::new(in_plan),
                    seed: Box::new(ex),
                })),
                LTy::new(Ty::Table(out_tt), outer_tags),
            );
        } else {
            self.diags.push(
                Diagnostic::error(DiagCode::TypeError, "`shuffle` requires `seed: Int`")
                    .with_span(span),
            );
            ExecExpr::Lit(Literal::int(0i64))
        };
        let mut out_tt = in_tt;
        for c in &mut out_tt.cols {
            c.agg_kind = AggKind::Raw;
        }
        out_tt.order_tags = TagSet::empty();
        out_tt.grouped_by = None;
        out_tt.summarized = false;
        out_tt.distinct_by = None;
        (
            ExecExpr::Rel(Box::new(ExecPlan::Shuffle {
                input: Box::new(in_plan),
                seed: Box::new(seed_ex),
            })),
            LTy::new(Ty::Table(out_tt), outer_tags),
        )
    }

    fn check_suppress_cells_verb(
        &mut self,
        in_plan: ExecPlan,
        in_tt: TableTy,
        outer_tags: TagSet,
        args: &[CallArg],
        span: Span,
        pc: &TagSet,
    ) -> (ExecExpr, LTy) {
        let mut by_cols: Vec<Ident> = Vec::new();
        let mut saw_by = false;
        let mut min_k_opt: Option<u64> = None;
        let mut distinct_by: Option<Ident> = None;

        for arg in args {
            match arg {
                CallArg::Named { name, value, .. } => match name.name.as_str() {
                    "by" => {
                        if saw_by {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    "duplicate `by:` argument in `suppress_small_cells`",
                                )
                                .with_span(name.span),
                            );
                            continue;
                        }
                        saw_by = true;
                        match &value.kind {
                            ExprKind::List(items) => {
                                for it in items {
                                    if let ExprKind::DotField(m) = &it.kind {
                                        match in_tt.find_col(&m.name) {
                                            None => {
                                                self.unknown_column(
                                                    format!(
                                                        "unknown column `.{}` in `suppress_small_cells(by: ...)`",
                                                        m.name
                                                    ),
                                                    &m.name,
                                                    &in_tt.cols,
                                                    m.span,
                                                );
                                            }
                                            Some(col)
                                                if !crate::core::check::is_equatable_ty(
                                                    &col.ty.to_ty(),
                                                ) =>
                                            {
                                                self.diags.push(
                                                    Diagnostic::error(
                                                        DiagCode::TypeError,
                                                        format!(
                                                            "`suppress_small_cells(by: ...)` column `.{}` must have an equatable type",
                                                            m.name
                                                        ),
                                                    )
                                                    .with_span(m.span),
                                                );
                                            }
                                            Some(_) => {
                                                if !by_cols.contains(&m.name) {
                                                    by_cols.push(m.name.clone());
                                                }
                                            }
                                        }
                                    } else {
                                        self.diags.push(
                                            Diagnostic::error(
                                                DiagCode::TypeError,
                                                "`suppress_small_cells(by: [...])` entries must be `.column` references",
                                            )
                                            .with_span(it.span),
                                        );
                                    }
                                }
                            }
                            _ => {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "`suppress_small_cells` expects `by: [.col1, ...]`",
                                    )
                                    .with_span(value.span),
                                );
                            }
                        }
                    }
                    "min" => {
                        if let ExprKind::Int(raw) = &value.kind {
                            match raw.replace('_', "").parse::<u64>() {
                                Ok(n) => min_k_opt = Some(n),
                                Err(_) => {
                                    self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::PrivacyError,
                                            "`min:` in `suppress_small_cells` must be a non-negative integer literal",
                                        )
                                        .with_span(value.span),
                                    );
                                }
                            }
                        } else {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::PrivacyError,
                                    "`min:` in `suppress_small_cells` must be a constant integer literal",
                                )
                                .with_span(value.span),
                            );
                        }
                    }
                    "distinct_by" => {
                        if let ExprKind::DotField(m) = &value.kind {
                            match in_tt.find_col(&m.name) {
                                None => {
                                    self.unknown_column(
                                        format!(
                                            "unknown column `.{}` in `suppress_small_cells(distinct_by: ...)`",
                                            m.name
                                        ),
                                        &m.name,
                                        &in_tt.cols,
                                        m.span,
                                    );
                                }
                                Some(col)
                                    if !crate::core::check::is_equatable_ty(&col.ty.to_ty()) =>
                                {
                                    self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::TypeError,
                                            format!(
                                                "`suppress_small_cells(distinct_by: ...)` column `.{}` must have an equatable type",
                                                m.name
                                            ),
                                        )
                                        .with_span(m.span),
                                    );
                                }
                                Some(_) => {}
                            }
                            distinct_by = Some(m.name.clone());
                        } else {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    "`suppress_small_cells(distinct_by: ...)` expects a `.column` reference",
                                )
                                .with_span(value.span),
                            );
                        }
                    }
                    other => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!("unknown argument `{other}:` in `suppress_small_cells`"),
                            )
                            .with_span(name.span),
                        );
                    }
                },
                CallArg::Positional(e) => {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`suppress_small_cells` expects named arguments `by: [...], min: k`",
                        )
                        .with_span(e.span),
                    );
                }
            }
        }

        if !saw_by || by_cols.is_empty() {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    "`suppress_small_cells` requires a non-empty `by: [.col1, ...]` quasi-identifier list",
                )
                .with_span(span),
            );
        }

        let min_k = match min_k_opt {
            Some(n) => n,
            None => {
                if !args
                    .iter()
                    .any(|a| matches!(a, CallArg::Named { name, .. } if name.name == "min"))
                {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::PrivacyError,
                            "`suppress_small_cells` requires a constant integer `min: k`",
                        )
                        .with_span(span),
                    );
                }
                0
            }
        };

        let policy_floor = self
            .resolved
            .policy
            .as_ref()
            .and_then(|p| p.min_group_size.to_u64())
            .unwrap_or(2)
            .max(2);
        if min_k < policy_floor {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::PrivacyError,
                    format!(
                        "`suppress_small_cells(min: {min_k})` is below the required minimum cell floor ({policy_floor})"
                    ),
                )
                .with_span(span),
            );
        }

        if in_tt.row_tags.contains("pii") || in_tt.row_tags.contains("secret") {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::PrivacyError,
                    "`suppress_small_cells` cannot run while row-level `[pii]` or `[secret]` tags remain",
                )
                .with_span(span)
                .with_hint(
                    "drop, select away, redact, or pseudonymize `[pii]`/`[secret]` columns before calling `suppress_small_cells`",
                ),
            );
        }
        for c in &in_tt.cols {
            if c.tags.contains("pii") || c.tags.contains("secret") {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::PrivacyError,
                        format!(
                            "`suppress_small_cells` cannot run while column `.{}` still carries `[pii]` or `[secret]`",
                            c.name
                        ),
                    )
                    .with_span(span)
                    .with_hint(
                        "drop, select away, redact, or pseudonymize `[pii]`/`[secret]` columns before calling `suppress_small_cells`",
                    ),
                );
            }
        }

        let filter_kept = |tags: &TagSet| {
            TagSet::of_list(
                tags.elems()
                    .iter()
                    .filter(|t| t.as_str() == "pii" || t.as_str() == "secret")
                    .cloned()
                    .collect(),
            )
            .union(pc)
        };
        let out_cols = in_tt
            .cols
            .iter()
            .map(|c| {
                let clear_declassified = by_cols.contains(&c.name) || c.bucketed;
                ColSpec {
                    name: c.name.clone(),
                    ty: c.ty.clone(),
                    tags: if clear_declassified {
                        filter_kept(&c.tags)
                    } else {
                        c.tags.clone()
                    },
                    bucketed: c.bucketed,
                    agg_kind: AggKind::Raw,
                }
            })
            .collect();
        let out_tt = TableTy {
            cols: out_cols,
            row_tags: filter_kept(&in_tt.row_tags),
            order_tags: in_tt.order_tags,
            grouped_by: None,
            summarized: false,
            distinct_by: None,
        };
        (
            ExecExpr::Rel(Box::new(ExecPlan::SuppressSmallCells {
                input: Box::new(in_plan),
                by_cols,
                min_k: BigInt::from(min_k),
                distinct_by,
            })),
            LTy::new(Ty::Table(out_tt), outer_tags),
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "format_csv helper shares validation across method, pipe, and free-call syntax"
    )]
    fn check_format_csv_call(
        &mut self,
        tbl_ex: ExecExpr,
        tbl_tt: &TableTy,
        tbl_tags: &TagSet,
        rest_args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        let mut san_arg: Option<&Expr> = None;
        for arg in rest_args {
            match arg {
                CallArg::Named { name, value, .. } if name.name == "sanitize_formulas" => {
                    if san_arg.is_some() {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "duplicate `sanitize_formulas:` argument in `format_csv`",
                            )
                            .with_span(name.span),
                        );
                    } else {
                        san_arg = Some(value);
                    }
                }
                other => {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`format_csv` only accepts optional `sanitize_formulas: Bool`",
                        )
                        .with_span(other.span()),
                    );
                }
            }
        }
        let mut out_tags = tbl_tt.total_tags().union(tbl_tags);
        let san_ex = if let Some(se) = san_arg {
            let (ex, lty) = self.check_expr(se, env, Some(&Ty::Bool), pc, scope, ret_ctx);
            if lty.ty != Ty::Bool {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!(
                            "`sanitize_formulas:` in `format_csv` must be `Bool`, found `{:?}`",
                            lty.ty
                        ),
                    )
                    .with_span(se.span),
                );
            }
            out_tags = out_tags.union(&lty.effective_tags());
            ex
        } else {
            ExecExpr::Lit(Literal::Bool(false))
        };
        self.reject_untrusted_csv(
            tbl_tt,
            tbl_tags,
            matches!(san_ex, ExecExpr::Lit(Literal::Bool(true))),
            span,
        );
        (
            ExecExpr::Prim {
                op: ExecPrimOp::FormatCsv,
                args: vec![tbl_ex, san_ex],
            },
            LTy::new(Ty::Text, out_tags),
        )
    }

    fn check_window_verb(
        &mut self,
        in_plan: ExecPlan,
        in_tt: TableTy,
        outer_tags: TagSet,
        args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
    ) -> (ExecExpr, LTy) {
        let mut over = Vec::new();
        let mut order = Vec::new();
        let mut win_named: Vec<(&ast::SpannedName, &Expr)> = Vec::new();

        for arg in args {
            let CallArg::Named { name, value, .. } = arg else {
                continue;
            };
            match name.name.as_str() {
                "over" => {
                    if let ExprKind::List(items) = &value.kind {
                        for it in items {
                            if let ExprKind::DotField(m) = &it.kind {
                                over.push(m.name.clone());
                            }
                        }
                    } else if let ExprKind::DotField(m) = &value.kind {
                        over.push(m.name.clone());
                    }
                }
                "order" => {
                    if let ExprKind::DotField(m) = &value.kind {
                        order.push((m.name.clone(), SortDir::Asc));
                    } else if let ExprKind::List(items) = &value.kind {
                        for it in items {
                            if let ExprKind::DotField(m) = &it.kind {
                                order.push((m.name.clone(), SortDir::Asc));
                            }
                        }
                    }
                }
                _ => win_named.push((name, value)),
            }
        }

        let mut ctx_tags = in_tt.row_tags.union(&in_tt.order_tags);
        for c in &over {
            if let Some(cs) = in_tt.find_col(c) {
                ctx_tags = ctx_tags.union(&cs.tags);
            }
        }
        for (c, _) in &order {
            if let Some(cs) = in_tt.find_col(c) {
                ctx_tags = ctx_tags.union(&cs.tags);
            }
        }

        let mut out_tt = in_tt;
        clear_table_grouping(&mut out_tt);
        let mut win_items = Vec::new();
        let mut post_derives = Vec::new();
        let mut post_drops = Vec::new();

        for (name, val_expr) in win_named {
            // Direct window function call (`rolling_mean(...)`, `lag(...)`, `row_number()`, ...)
            if let Some((wfn, wty, wtags)) =
                self.try_parse_window_call(val_expr, &out_tt, &ctx_tags)
            {
                win_items.push(WindowItem {
                    name: name.name.clone(),
                    win_fn: wfn,
                    over: over.clone(),
                    order: order.clone(),
                });
                upsert_col(
                    &mut out_tt.cols,
                    ColSpec {
                        name: name.name.clone(),
                        ty: wty,
                        tags: wtags,
                        bucketed: false,
                        agg_kind: AggKind::Raw,
                    },
                );
                continue;
            }
            // Compound expression around a window call (e.g. `.students - lag(.students, 1)`)!
            if let ExprKind::Binary {
                op: BinOp::Sub,
                lhs,
                rhs,
            } = &val_expr.kind
                && let Some((wfn, wty, wtags)) = self.try_parse_window_call(rhs, &out_tt, &ctx_tags)
            {
                let tmp = self.fresh("win");
                win_items.push(WindowItem {
                    name: tmp.clone(),
                    win_fn: wfn,
                    over: over.clone(),
                    order: order.clone(),
                });
                let mut aug_cols = out_tt.cols.clone();
                aug_cols.push(ColSpec {
                    name: tmp.clone(),
                    ty: wty.clone(),
                    tags: wtags.clone(),
                    bucketed: false,
                    agg_kind: AggKind::Raw,
                });
                let (lre, lty, ltags) = self.check_row_expr(lhs, &aug_cols, env, None, false);
                let (opt_op, res_ty) = match lty {
                    Ty::Int => (
                        ExecPrimOp::OptSubInt,
                        ScalarTy::Option(Box::new(ScalarTy::Int)),
                    ),
                    Ty::Decimal => (
                        ExecPrimOp::OptSubDec,
                        ScalarTy::Option(Box::new(ScalarTy::Decimal)),
                    ),
                    _ => (
                        ExecPrimOp::OptSubFloat,
                        ScalarTy::Option(Box::new(ScalarTy::Float)),
                    ),
                };
                let spec = ColSpec {
                    name: name.name.clone(),
                    ty: res_ty,
                    tags: ltags.union(&wtags),
                    bucketed: false,
                    agg_kind: AggKind::Raw,
                };
                post_derives.push(ExecDeriveItem::ColExpr {
                    name: name.name.clone(),
                    expr: Box::new(ExecRowExpr::Prim {
                        op: opt_op,
                        args: vec![lre, ExecRowExpr::Col(tmp.clone())],
                    }),
                    spec: spec.clone(),
                });
                post_drops.push(tmp);
                upsert_col(&mut out_tt.cols, spec);
                continue;
            }

            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!("unsupported window expression for `{}`", name.name),
                )
                .with_span(span),
            );
        }

        let mut plan = ExecPlan::Window {
            input: Box::new(in_plan),
            items: win_items,
        };
        if !post_derives.is_empty() {
            plan = ExecPlan::Derive {
                input: Box::new(plan),
                items: post_derives,
            };
            plan = ExecPlan::Drop {
                input: Box::new(plan),
                cols: post_drops,
            };
        }
        (
            ExecExpr::Rel(Box::new(plan)),
            LTy::new(Ty::Table(out_tt), outer_tags),
        )
    }

    fn try_parse_window_call(
        &self,
        expr: &Expr,
        in_tt: &TableTy,
        ctx_tags: &TagSet,
    ) -> Option<(WindowFn, ScalarTy, TagSet)> {
        let ExprKind::Call { callee, args } = &expr.kind else {
            return None;
        };
        let ExprKind::Ident(wname) = &callee.kind else {
            return None;
        };
        match wname.as_str() {
            "row_number" => Some((WindowFn::RowNumber, ScalarTy::Int, ctx_tags.clone())),
            "lag" | "lead" => {
                let col = match args.first()? {
                    CallArg::Positional(Expr {
                        kind: ExprKind::DotField(m),
                        ..
                    }) => m.name.clone(),
                    _ => return None,
                };
                let offset = match args.get(1) {
                    Some(CallArg::Positional(Expr {
                        kind: ExprKind::Int(raw),
                        ..
                    })) => raw.replace('_', "").parse::<u64>().unwrap_or(1),
                    _ => 1,
                };
                let c = in_tt.find_col(&col)?;
                let wfn = if wname == "lag" {
                    WindowFn::Lag {
                        col,
                        offset: BigInt::from(offset),
                    }
                } else {
                    WindowFn::Lead {
                        col,
                        offset: BigInt::from(offset),
                    }
                };
                Some((wfn, ensure_option_scalar(&c.ty), c.tags.union(ctx_tags)))
            }
            "rank" => {
                let col = match args.first()? {
                    CallArg::Positional(Expr {
                        kind: ExprKind::DotField(m),
                        ..
                    }) => m.name.clone(),
                    _ => return None,
                };
                let c = in_tt.find_col(&col)?;
                Some((
                    WindowFn::Rank { col },
                    ScalarTy::Int,
                    c.tags.union(ctx_tags),
                ))
            }
            "running_sum" => {
                let col = match args.first()? {
                    CallArg::Positional(Expr {
                        kind: ExprKind::DotField(m),
                        ..
                    }) => m.name.clone(),
                    _ => return None,
                };
                let c = in_tt.find_col(&col)?;
                let num = numeric_core_of_scalar(&c.ty)?;
                Some((WindowFn::RunningSum { col }, num, c.tags.union(ctx_tags)))
            }
            "rolling_mean" => {
                let col = match args.first()? {
                    CallArg::Positional(Expr {
                        kind: ExprKind::DotField(m),
                        ..
                    }) => m.name.clone(),
                    _ => return None,
                };
                let window_size = match args.get(1) {
                    Some(
                        CallArg::Positional(Expr {
                            kind: ExprKind::Int(raw),
                            ..
                        })
                        | CallArg::Named {
                            value:
                                Expr {
                                    kind: ExprKind::Int(raw),
                                    ..
                                },
                            ..
                        },
                    ) => raw.replace('_', "").parse::<u64>().unwrap_or(1),
                    _ => 1,
                };
                let c = in_tt.find_col(&col)?;
                numeric_core_of_scalar(&c.ty)?;
                Some((
                    WindowFn::RollingMean {
                        col,
                        window_size: BigInt::from(window_size),
                    },
                    ScalarTy::Option(Box::new(ScalarTy::Float)),
                    c.tags.union(ctx_tags),
                ))
            }
            _ => None,
        }
    }

    fn check_fill_gaps_verb(
        &mut self,
        in_plan: ExecPlan,
        in_tt: TableTy,
        outer_tags: TagSet,
        args: &[CallArg],
        span: Span,
    ) -> (ExecExpr, LTy) {
        let col = match args.first() {
            Some(CallArg::Positional(Expr {
                kind: ExprKind::DotField(m),
                ..
            })) => m.name.clone(),
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`fill_gaps` expects `.time_col, every: duration, ...`",
                    )
                    .with_span(span),
                );
                String::new()
            }
        };
        let time_col = in_tt.find_col(&col);
        let mut step_micros = if time_col.is_some_and(|c| c.ty == ScalarTy::Date) {
            MICROS_PER_DAY
        } else {
            MICROS_PER_MINUTE
        };
        let mut over = Vec::new();
        let mut fill = Vec::new();

        for arg in args {
            let CallArg::Named { name, value, .. } = arg else {
                continue;
            };
            match name.name.as_str() {
                "every" => {
                    if let Some(us) = eval_const_duration_micros(value) {
                        step_micros = us;
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`fill_gaps` expects a constant duration for `every:`",
                            )
                            .with_span(value.span),
                        );
                    }
                }
                "over" => {
                    if let ExprKind::List(items) = &value.kind {
                        for it in items {
                            if let ExprKind::DotField(m) = &it.kind {
                                if m.name != col
                                    && !over.contains(&m.name)
                                    && in_tt.find_col(&m.name).is_some()
                                {
                                    over.push(m.name.clone());
                                } else {
                                    self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::TypeError,
                                            "`fill_gaps` partition keys must exist, be distinct, and exclude the time column",
                                        )
                                        .with_span(it.span),
                                    );
                                }
                            }
                        }
                    }
                }
                "fill" => {
                    if let ExprKind::Map(entries) = &value.kind {
                        for (k, v) in entries {
                            let cname = match &k.kind {
                                ExprKind::Ident(s) => s.clone(),
                                ExprKind::Text { value: s, .. } => s.clone(),
                                _ => continue,
                            };
                            let target_ty = in_tt.find_col(&cname).map(|c| match &c.ty {
                                ScalarTy::Option(inner) => inner.to_ty(),
                                other => other.to_ty(),
                            });
                            let (ve, lty) = self.check_expr(
                                v,
                                &HashMap::new(),
                                target_ty.as_ref(),
                                &TagSet::empty(),
                                LocalScopeKind::Normal,
                                None,
                            );
                            if let (Some(target), Some(lit)) = (&target_ty, ve.into_lit())
                                && (lty.ty == *target
                                    || in_tt
                                        .find_col(&cname)
                                        .is_some_and(|c| c.ty.to_ty() == lty.ty))
                            {
                                fill.push((cname, lit));
                            } else {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        format!("`fill_gaps` needs a type-matching literal for `.{cname}`"),
                                    )
                                    .with_span(v.span),
                                );
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        // Unfilled non-key columns become nullable. The executable operator
        // visits groups in input order and picks the first row in each bucket.
        if !col.is_empty()
            && !time_col.is_some_and(|c| matches!(c.ty, ScalarTy::Date | ScalarTy::Timestamp))
        {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    "`fill_gaps` requires an existing `Date` or `Timestamp` column",
                )
                .with_span(span),
            );
        }
        if step_micros <= 0
            || (time_col.is_some_and(|c| c.ty == ScalarTy::Date)
                && step_micros % MICROS_PER_DAY != 0)
        {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    "`fill_gaps` needs a positive step (whole days for a `Date` column)",
                )
                .with_span(span),
            );
        }
        let time_tags = time_col.map_or_else(TagSet::empty, |c| c.tags.clone());
        let over_tags = TagSet::union_list(
            over.iter()
                .filter_map(|k| in_tt.find_col(k).map(|c| &c.tags)),
        );
        let new_row_tags = in_tt.row_tags.union(&time_tags).union(&over_tags);
        let prev_order_tags = in_tt.order_tags.clone();
        let mut out_tt = in_tt;
        clear_table_grouping(&mut out_tt);
        out_tt.row_tags = new_row_tags.clone();
        out_tt.order_tags = TagSet::empty();
        out_tt.cols = fill_gaps_output_cols(&out_tt.cols, &col, &over, &fill);
        for c in &mut out_tt.cols {
            if c.name != col && !over.contains(&c.name) {
                c.tags = c.tags.union(&new_row_tags).union(&prev_order_tags);
            }
        }
        (
            ExecExpr::Rel(Box::new(ExecPlan::FillGaps {
                input: Box::new(in_plan),
                col,
                step_micros: BigInt::from(step_micros),
                over,
                fill,
            })),
            LTy::new(Ty::Table(out_tt), outer_tags),
        )
    }

    fn check_pivot_wider_verb(
        &mut self,
        in_plan: ExecPlan,
        in_tt: TableTy,
        outer_tags: TagSet,
        args: &[CallArg],
        span: Span,
    ) -> (ExecExpr, LTy) {
        let mut names_from = String::new();
        let mut values_from = String::new();
        let mut static_cols = Vec::new();
        let mut fill_expr: Option<&Expr> = None;

        for arg in args {
            let CallArg::Named { name, value, .. } = arg else {
                continue;
            };
            match name.name.as_str() {
                "names_from" => {
                    if let ExprKind::DotField(m) = &value.kind {
                        names_from = m.name.clone();
                    }
                }
                "values_from" => {
                    if let ExprKind::DotField(m) = &value.kind {
                        values_from = m.name.clone();
                    }
                }
                "columns" => {
                    if let ExprKind::List(items) = &value.kind {
                        for it in items {
                            if let ExprKind::Text { value: s, .. } = &it.kind {
                                static_cols.push(s.clone());
                            }
                        }
                    }
                }
                "fill" => fill_expr = Some(value),
                _ => {}
            }
        }

        let val_col = in_tt.find_col(&values_from).cloned();
        let names_col = in_tt.find_col(&names_from).cloned();
        let (val_ty, val_tags) = match (&val_col, &names_col) {
            (Some(vc), Some(nc)) => (vc.ty.clone(), vc.tags.union(&nc.tags)),
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`pivot_wider` requires valid `names_from:` and `values_from:` columns",
                    )
                    .with_span(span),
                );
                (ScalarTy::Decimal, TagSet::empty())
            }
        };
        let fill_lit = if let Some(fe) = fill_expr {
            let t = val_ty.to_ty();
            let (e, _) = self.check_expr(
                fe,
                &HashMap::new(),
                Some(&t),
                &TagSet::empty(),
                LocalScopeKind::Normal,
                None,
            );
            e.into_lit().unwrap_or(Literal::Unit)
        } else {
            Literal::NoneLit(val_ty.to_ty())
        };

        let mut out_cols: Vec<ColSpec> = in_tt
            .cols
            .iter()
            .filter(|c| c.name != names_from && c.name != values_from)
            .map(|c| ColSpec {
                agg_kind: AggKind::Raw,
                ..c.clone()
            })
            .collect();
        let id_tags = TagSet::union_list(out_cols.iter().map(|c| &c.tags));
        let names_tags = names_col
            .as_ref()
            .map_or_else(TagSet::empty, |c| c.tags.clone());
        let new_row_tags = in_tt.row_tags.union(&names_tags).union(&id_tags);
        let cell_tags = val_tags.union(&new_row_tags).union(&in_tt.order_tags);
        for sc in &static_cols {
            out_cols.push(ColSpec {
                name: sc.clone(),
                ty: val_ty.clone(),
                tags: cell_tags.clone(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            });
        }
        let out_tt = TableTy {
            cols: out_cols,
            row_tags: new_row_tags,
            order_tags: TagSet::empty(),
            grouped_by: None,
            summarized: false,
            distinct_by: None,
        };
        (
            ExecExpr::Rel(Box::new(ExecPlan::PivotWider {
                input: Box::new(in_plan),
                names_from,
                values_from,
                static_cols,
                fill: fill_lit,
            })),
            LTy::new(Ty::Table(out_tt), outer_tags),
        )
    }

    fn check_pivot_longer_verb(
        &mut self,
        in_plan: ExecPlan,
        in_tt: TableTy,
        outer_tags: TagSet,
        args: &[CallArg],
        span: Span,
    ) -> (ExecExpr, LTy) {
        let mut melt_cols: Vec<Ident> = Vec::new();
        let mut names_to = String::new();
        let mut values_to = String::new();

        for arg in args {
            let CallArg::Named { name, value, .. } = arg else {
                continue;
            };
            match name.name.as_str() {
                "cols" => {
                    if let ExprKind::List(items) = &value.kind {
                        for it in items {
                            if let ExprKind::DotField(m) = &it.kind {
                                if melt_cols.contains(&m.name) {
                                    self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::TypeError,
                                            format!(
                                                "duplicate column `.{}` in `pivot_longer` `cols:`",
                                                m.name
                                            ),
                                        )
                                        .with_span(m.span),
                                    );
                                } else {
                                    melt_cols.push(m.name.clone());
                                }
                            } else {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "`pivot_longer` `cols:` items must be `.column` references",
                                    )
                                    .with_span(it.span),
                                );
                            }
                        }
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`pivot_longer` `cols:` must be a list of `.column` references",
                            )
                            .with_span(value.span),
                        );
                    }
                }
                "names_to" => {
                    if let ExprKind::Text { value: s, .. } = &value.kind {
                        names_to = s.clone();
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`pivot_longer` `names_to:` must be a string literal",
                            )
                            .with_span(value.span),
                        );
                    }
                }
                "values_to" => {
                    if let ExprKind::Text { value: s, .. } = &value.kind {
                        values_to = s.clone();
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`pivot_longer` `values_to:` must be a string literal",
                            )
                            .with_span(value.span),
                        );
                    }
                }
                _ => {}
            }
        }

        if melt_cols.is_empty() {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    "`pivot_longer` requires a non-empty `cols: [.a, .b, ...]` list",
                )
                .with_span(span),
            );
        }
        if names_to.is_empty() || values_to.is_empty() {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    "`pivot_longer` requires non-empty `names_to:` and `values_to:` string literals",
                )
                .with_span(span),
            );
        }
        if !names_to.is_empty() && names_to == values_to {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!(
                        "`pivot_longer` `names_to` and `values_to` cannot share name `{names_to}`"
                    ),
                )
                .with_span(span),
            );
        }

        let mut unified_ty: Option<ScalarTy> = None;
        let mut val_tags = TagSet::empty();
        for cname in &melt_cols {
            let Some(cs) = in_tt.find_col(cname) else {
                self.unknown_column(
                    format!("unknown column `.{cname}` in `pivot_longer`"),
                    cname,
                    &in_tt.cols,
                    span,
                );
                continue;
            };
            val_tags = val_tags.union(&cs.tags);
            unified_ty = match unified_ty {
                None => Some(cs.ty.clone()),
                Some(prev) => match unify_pivot_scalar(&prev, &cs.ty) {
                    Some(u) => Some(u),
                    None => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!(
                                    "`pivot_longer` cannot unify column `.{cname}` of type `{:?}` with `{:?}`",
                                    cs.ty, prev
                                ),
                            )
                            .with_span(span),
                        );
                        Some(prev)
                    }
                },
            };
        }

        let value_ty = unified_ty.unwrap_or(ScalarTy::Float);
        let mut out_cols: Vec<ColSpec> = in_tt
            .cols
            .iter()
            .filter(|c| !melt_cols.contains(&c.name))
            .map(|c| ColSpec {
                agg_kind: AggKind::Raw,
                ..c.clone()
            })
            .collect();

        for kept in &out_cols {
            if kept.name == names_to || kept.name == values_to {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!(
                            "`pivot_longer` output column `{}` collides with retained ID column",
                            kept.name
                        ),
                    )
                    .with_span(span),
                );
            }
        }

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
            tags: val_tags.clone(),
            bucketed: false,
            agg_kind: AggKind::Raw,
        });

        let out_tt = TableTy {
            cols: out_cols,
            row_tags: in_tt.row_tags,
            order_tags: in_tt.order_tags,
            grouped_by: None,
            summarized: false,
            distinct_by: None,
        };
        (
            ExecExpr::Rel(Box::new(ExecPlan::PivotLonger {
                input: Box::new(in_plan),
                cols: melt_cols,
                names_to,
                values_to,
                value_ty,
                value_tags: val_tags,
            })),
            LTy::new(Ty::Table(out_tt), outer_tags),
        )
    }

    fn check_crosstab_verb(
        &mut self,
        in_plan: ExecPlan,
        in_tt: TableTy,
        outer_tags: TagSet,
        args: &[CallArg],
        _span: Span,
    ) -> (ExecExpr, LTy) {
        let mut rows_col = String::new();
        let mut cols_col = String::new();
        let mut values_col = String::new();
        let mut fill = Literal::int(0i64);
        for arg in args {
            let CallArg::Named { name, value, .. } = arg else {
                continue;
            };
            match name.name.as_str() {
                "rows" => {
                    if let ExprKind::DotField(m) = &value.kind {
                        rows_col = m.name.clone();
                    }
                }
                "cols" => {
                    if let ExprKind::DotField(m) = &value.kind {
                        cols_col = m.name.clone();
                    }
                }
                "values" => {
                    if let ExprKind::DotField(m) = &value.kind {
                        values_col = m.name.clone();
                    }
                }
                "fill" => {
                    let (e, _) = self.check_expr(
                        value,
                        &HashMap::new(),
                        None,
                        &TagSet::empty(),
                        LocalScopeKind::Normal,
                        None,
                    );
                    if let Some(l) = e.into_lit() {
                        fill = l;
                    }
                }
                _ => {}
            }
        }
        let tags = in_tt.total_tags().union(&outer_tags);
        (
            ExecExpr::Rel(Box::new(ExecPlan::Crosstab {
                input: Box::new(in_plan),
                rows_col,
                cols_col,
                values_col,
                fill,
            })),
            LTy::new(Ty::DynamicTable(tags), TagSet::empty()),
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "asof_join checks both tables and the named arguments in the caller context"
    )]
    fn check_asof_join(
        &mut self,
        left: ExecPlan,
        mut left_tt: TableTy,
        outer_tags: TagSet,
        args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        let mut build = || -> Result<_, String> {
            let Some(CallArg::Positional(right_expr)) = args.first() else {
                return Err("asof_join requires a right-hand table argument".into());
            };
            let (right, right_lty) = self.check_expr(right_expr, env, None, pc, scope, ret_ctx);
            let Some(mut right_tt) = right_lty.ty.into_table() else {
                return Err("asof_join right-hand operand must be a Table".into());
            };
            let mut time = None;
            let mut by = Vec::new();
            let mut direction = AsofDirection::default();
            let mut seen = HashSet::new();
            for arg in &args[1..] {
                let CallArg::Named { name, value, .. } = arg else {
                    return Err("asof_join takes exactly one positional argument".into());
                };
                if !seen.insert(name.name.as_str()) {
                    return Err(format!("duplicate asof_join argument `{}:`", name.name));
                }
                match (name.name.as_str(), &value.kind) {
                    ("on", ExprKind::DotField(col)) => time = Some(col.name.clone()),
                    ("by", ExprKind::List(items)) => {
                        for item in items {
                            let ExprKind::DotField(col) = &item.kind else {
                                return Err(
                                    "asof_join `by:` requires a list of .column selectors".into()
                                );
                            };
                            by.push(col.name.clone());
                        }
                    }
                    ("direction", ExprKind::Atom(dir)) if dir == "backward" => {
                        direction = AsofDirection::Backward;
                    }
                    ("direction", ExprKind::Atom(dir)) if dir == "forward" => {
                        direction = AsofDirection::Forward;
                    }
                    ("on", _) => return Err("asof_join `on:` requires one .column selector".into()),
                    ("by", _) => {
                        return Err("asof_join `by:` requires a list of .column selectors".into());
                    }
                    ("direction", _) => {
                        return Err("asof_join `direction:` requires :backward or :forward".into());
                    }
                    _ => return Err(format!("unknown asof_join argument `{}:`", name.name)),
                }
            }
            let time = time.ok_or("asof_join requires `on: .column`")?;
            let key_cols = |name: &str| {
                left_tt
                    .find_col(name)
                    .zip(right_tt.find_col(name))
                    .ok_or_else(|| format!("asof_join column `.{name}` must exist in both tables"))
            };
            let (left_time, right_time) = key_cols(&time)?;
            let time_ty = crate::core::check::base_of_scalar(&left_time.ty);
            if time_ty != crate::core::check::base_of_scalar(&right_time.ty)
                || !matches!(
                    time_ty,
                    ScalarTy::Int | ScalarTy::Date | ScalarTy::Timestamp
                )
            {
                return Err(
                    "asof_join time columns must have the same Int, Date, or Timestamp type".into(),
                );
            }
            let mut keys = HashSet::from([&time]);
            for key in &by {
                if !keys.insert(key) {
                    return Err(format!("duplicate asof_join key `.{key}`"));
                }
                let (lc, rc) = key_cols(key)?;
                if lc.ty != rc.ty || !crate::core::check::is_equatable_ty(&lc.ty.to_ty()) {
                    return Err(format!(
                        "asof_join key `.{key}` requires matching equatable types"
                    ));
                }
            }
            let left_extra = outer_tags.union(pc);
            let right_extra = right_lty.tags.union(pc);
            left_tt.row_tags = left_tt.row_tags.union(&left_extra);
            left_tt.order_tags = left_tt.order_tags.union(&left_extra);
            right_tt.row_tags = right_tt.row_tags.union(&right_extra);
            right_tt.order_tags = right_tt.order_tags.union(&right_extra);
            let spec = AsofJoin {
                time,
                by,
                direction,
            };
            let out = spec
                .output_type(&left_tt, &right_tt, |col| {
                    self.whole_value_tags(&LTy::new(col.ty.to_ty(), col.tags.clone()))
                })
                .map_err(
                    |_| "overlapping non-key join columns in asof_join; rename or drop them first",
                )?;
            Ok((
                expr_to_plan(right),
                spec,
                out,
                outer_tags.union(&right_lty.tags),
            ))
        };
        match build() {
            Ok((right, spec, out, tags)) => (
                ExecExpr::Rel(Box::new(ExecPlan::AsofJoin {
                    left: Box::new(left),
                    right: Box::new(right),
                    spec,
                })),
                LTy::new(Ty::Table(out), tags),
            ),
            Err(message) => {
                self.diags
                    .push(Diagnostic::error(DiagCode::TypeError, message).with_span(span));
                (
                    ExecExpr::Rel(Box::new(left)),
                    LTy::new(Ty::Table(left_tt), outer_tags),
                )
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "join verb validates keys, column collisions, suffixes, and tag propagation"
    )]
    fn check_join_verb(
        &mut self,
        kind: JoinKind,
        full: bool,
        left_plan: ExecPlan,
        left_tt: TableTy,
        outer_tags: TagSet,
        args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        let Some(CallArg::Positional(right_e)) = args.first() else {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    "join requires a right-hand table argument",
                )
                .with_span(span),
            );
            return (
                ExecExpr::Rel(Box::new(left_plan)),
                LTy::new(Ty::Table(left_tt), outer_tags),
            );
        };
        let (rex, rlty) = self.check_expr(right_e, env, None, pc, scope, ret_ctx);
        let right_tt = match &rlty.ty {
            Ty::Table(tt) => tt.clone(),
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "join right-hand operand must be a `Table`",
                    )
                    .with_span(right_e.span),
                );
                return (
                    ExecExpr::Rel(Box::new(left_plan)),
                    LTy::new(Ty::Table(left_tt), outer_tags),
                );
            }
        };

        let mut join_on = JoinOn::SameKeys(Vec::new());
        let mut suffixes: Suffixes = None;
        for arg in &args[1..] {
            let CallArg::Named { name, value, .. } = arg else {
                continue;
            };
            match name.name.as_str() {
                "on" => {
                    join_on = self.parse_join_on(value);
                }
                "suffixes" => {
                    if let ExprKind::Tuple(ts) = &value.kind
                        && ts.len() == 2
                        && let (ExprKind::Text { value: s1, .. }, ExprKind::Text { value: s2, .. }) =
                            (&ts[0].kind, &ts[1].kind)
                    {
                        suffixes = Some((s1.clone(), s2.clone()));
                    } else {
                        self.diags.push(
                            Diagnostic::error(DiagCode::TypeError, "`suffixes:` must be a tuple of 2 strings, e.g. `(\"_left\", \"_right\")`")
                                .with_span(value.span),
                        );
                    }
                }
                _ => {}
            }
        }

        let key_pairs: Vec<(Ident, Ident)> = match &join_on {
            JoinOn::SameKeys(ks) => ks.iter().map(|k| (k.clone(), k.clone())).collect(),
            JoinOn::Pairs(ps) => ps.clone(),
        };
        let mut key_tags = TagSet::empty();
        for (lk, rk) in &key_pairs {
            match (left_tt.find_col(lk), right_tt.find_col(rk)) {
                (Some(lc), Some(rc)) => {
                    if lc.ty != rc.ty {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!("join key type mismatch between `.{lk}` and `.{rk}`"),
                            )
                            .with_span(span),
                        );
                    }
                    key_tags = key_tags.union(&lc.tags).union(&rc.tags);
                }
                (None, _) => self.unknown_column(
                    format!("unknown left join key `.{lk}`"),
                    lk,
                    &left_tt.cols,
                    span,
                ),
                (_, None) => self.unknown_column(
                    format!("unknown right join key `.{rk}`"),
                    rk,
                    &right_tt.cols,
                    span,
                ),
            }
        }

        let out_row_tags = left_tt.row_tags.union(&right_tt.row_tags).union(&key_tags);

        if !matches!(kind, JoinKind::Semi | JoinKind::Anti) && suffixes.is_none() {
            let right_skip: HashSet<&str> = match &join_on {
                JoinOn::SameKeys(ks) => ks.iter().map(String::as_str).collect(),
                JoinOn::Pairs(_) => HashSet::new(),
            };
            let left_names: HashSet<&str> = left_tt.cols.iter().map(|c| c.name.as_str()).collect();
            let mut collisions = Vec::new();
            for rc in &right_tt.cols {
                if !right_skip.contains(rc.name.as_str()) && left_names.contains(rc.name.as_str()) {
                    collisions.push(rc.name.clone());
                }
            }
            collisions.sort();
            collisions.dedup();
            if let Some((key, _)) = key_pairs
                .iter()
                .find(|(lk, rk)| lk == rk && collisions.contains(lk))
            {
                collisions.retain(|n| n != key);
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!(
                            "join key `.{key}` is on both sides: `left.{key} == right.{key}` keeps both `{key}` columns, which collide"
                        ),
                    )
                    .with_span(span)
                    .with_hint(format!(
                        "write `on: .{key}` to keep one `{key}` column, or pass `suffixes: (\"_left\", \"_right\")` to keep both"
                    )),
                );
            }
            if !collisions.is_empty() {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!(
                            "overlapping non-key join column(s): {}; pass `suffixes: (\"_left\", \"_right\")` or `select`/`drop` first",
                            collisions.join(", ")
                        ),
                    )
                    .with_span(span),
                );
            }
        }

        let out_cols = match crate::core::check::build_joined_cols(
            kind,
            &left_tt.cols,
            &right_tt.cols,
            &join_on,
            &suffixes,
        ) {
            Ok(cols) => cols,
            Err(error) => {
                if suffixes.is_some() {
                    self.diags.push(
                        Diagnostic::error(DiagCode::TypeError, error.to_string()).with_span(span),
                    );
                }
                // Recovery layout after a join column collision diagnostic.
                match kind {
                    JoinKind::Semi | JoinKind::Anti => left_tt.cols.clone(),
                    _ => {
                        let is_left = matches!(
                            kind,
                            JoinKind::LeftOne | JoinKind::LeftManyToOne | JoinKind::LeftMany
                        );
                        let right_skip: HashSet<&str> = match &join_on {
                            JoinOn::SameKeys(ks) => ks.iter().map(String::as_str).collect(),
                            JoinOn::Pairs(_) => HashSet::new(),
                        };
                        let mut cols = left_tt.cols.clone();
                        for rc in &right_tt.cols {
                            if right_skip.contains(rc.name.as_str()) {
                                continue;
                            }
                            let mut c = rc.clone();
                            if is_left {
                                c.ty = ensure_option_scalar(&c.ty);
                            }
                            cols.push(c);
                        }
                        cols
                    }
                }
            }
        };

        let out_order_tags = match kind {
            JoinKind::Semi | JoinKind::Anti => left_tt.order_tags.clone(),
            _ => left_tt.order_tags.union(&right_tt.order_tags),
        };
        let out_tt = TableTy {
            cols: out_cols,
            row_tags: out_row_tags,
            order_tags: out_order_tags,
            grouped_by: None,
            summarized: false,
            distinct_by: None,
        };
        if full {
            let left = self.fresh("full_join_left");
            let right = self.fresh("full_join_right");
            let left_lty = LTy::new(Ty::Table(left_tt.clone()), outer_tags.clone());
            let (plan, columns) = crate::runtime::lower_core::full_join_plan(
                &left,
                &right,
                &left_tt,
                &right_tt,
                &out_tt.cols,
                join_on,
                suffixes,
            );
            let out_tt = TableTy {
                cols: columns,
                ..out_tt
            };
            return (
                ExecExpr::LetE {
                    name: left,
                    lty: left_lty,
                    bound: Box::new(ExecExpr::Rel(Box::new(left_plan))),
                    body: Box::new(ExecExpr::LetE {
                        name: right,
                        lty: rlty.clone(),
                        bound: Box::new(rex),
                        body: Box::new(ExecExpr::Rel(Box::new(plan))),
                    }),
                },
                LTy::new(Ty::Table(out_tt), outer_tags.union(&rlty.tags)),
            );
        }
        let right_plan = expr_to_plan(rex);
        (
            ExecExpr::Rel(Box::new(ExecPlan::Join {
                kind,
                left: Box::new(left_plan),
                right: Box::new(right_plan),
                on: join_on,
                suffixes,
            })),
            LTy::new(Ty::Table(out_tt), outer_tags.union(&rlty.tags)),
        )
    }

    fn parse_join_on(&mut self, expr: &Expr) -> JoinOn {
        match &expr.kind {
            ExprKind::DotField(m) => JoinOn::SameKeys(vec![m.name.clone()]),
            ExprKind::List(items) => {
                let mut ks = Vec::new();
                for it in items {
                    if let ExprKind::DotField(m) = &it.kind {
                        ks.push(m.name.clone());
                    }
                }
                JoinOn::SameKeys(ks)
            }
            ExprKind::Binary {
                op: BinOp::Eq,
                lhs,
                rhs,
            } => {
                if let (
                    ExprKind::Field {
                        receiver: lr,
                        member: lm,
                    },
                    ExprKind::Field {
                        receiver: rr,
                        member: rm,
                    },
                ) = (&lhs.kind, &rhs.kind)
                    && matches!(&lr.kind, ExprKind::Ident(s) if s == "left")
                    && matches!(&rr.kind, ExprKind::Ident(s) if s == "right")
                {
                    return JoinOn::Pairs(vec![(lm.name.clone(), rm.name.clone())]);
                }
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "explicit join key must have form `left.a == right.b`",
                    )
                    .with_span(expr.span),
                );
                JoinOn::SameKeys(Vec::new())
            }
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`on:` expects `.key`, `[.a, .b]`, or `left.a == right.b`",
                    )
                    .with_span(expr.span),
                );
                JoinOn::SameKeys(Vec::new())
            }
        }
    }

    // -----------------------------------------------------------------------
    // Field Access & Calls (Methods, Capabilities, Stdlib, User Functions)
    // -----------------------------------------------------------------------

    /// Iteratively check arbitrarily deep left-leaning postfix chains (`xs.append(1).append(1)...`,
    /// `f()()()...`, `m[1][1]...`, `a.b.c...`) in O(1) call stack.
    fn check_postfix_chain(
        &mut self,
        expr: &Expr,
        env: &HashMap<Ident, VarBinding>,
        expected: Option<&Ty>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        enum PostfixStep<'b> {
            Field(&'b ast::SpannedName, Span),
            MethodCall(&'b ast::SpannedName, &'b [CallArg], Span),
            App(&'b [CallArg], Span),
            Index(&'b Expr, Span),
        }

        let mut steps: Vec<PostfixStep<'_>> = Vec::new();
        let mut cur = expr;
        loop {
            match &cur.kind {
                ExprKind::Field { receiver, member } => {
                    steps.push(PostfixStep::Field(member, cur.span));
                    cur = receiver.as_ref();
                }
                ExprKind::Index { target, index } => {
                    steps.push(PostfixStep::Index(index.as_ref(), cur.span));
                    cur = target.as_ref();
                }
                ExprKind::Call { callee, args } => match &callee.kind {
                    // Static namespace calls (`Stats.corr(...)`, `Report.new(...)`,
                    // `Math.Extra.triple(...)`), constructors (`Ok(...)`), and direct
                    // free-function calls (`foo(...)`) terminate the spine.
                    ExprKind::Field { receiver, .. } if extract_cap_path(receiver).is_some() => {
                        break;
                    }
                    ExprKind::CapName(_) | ExprKind::Ident(_) => break,
                    ExprKind::Field { receiver, member } => {
                        steps.push(PostfixStep::MethodCall(member, args.as_slice(), cur.span));
                        cur = receiver.as_ref();
                    }
                    _ => {
                        steps.push(PostfixStep::App(args.as_slice(), cur.span));
                        cur = callee.as_ref();
                    }
                },
                _ => break,
            }
        }

        let base_exp = if steps.is_empty() { expected } else { None };
        let (mut cur_ex, mut cur_lty) = match &cur.kind {
            ExprKind::Call { callee, args } => {
                self.check_call(callee, args, cur.span, env, base_exp, pc, scope, ret_ctx)
            }
            _ => self.check_expr(cur, env, base_exp, pc, scope, ret_ctx),
        };

        while let Some(step) = steps.pop() {
            let (next_ex, next_lty) = match step {
                PostfixStep::Field(member, sp) => {
                    if let ExecExpr::Lit(Literal::Text(ns)) = &cur_ex
                        && let Some(full) = self.scoped_namespace(ns)
                        && let Some(&target_idx) = self.resolved.module_index.get(&full)
                    {
                        let target = &self.resolved.modules[target_idx];
                        let key = self.lowered_symbol_name(target_idx, &member.name);
                        if let Some(c) = self.consts.get(&key).cloned() {
                            if target_idx == self.current_mod_idx
                                || crate::check::resolve::is_value_exposed(target, &member.name)
                            {
                                (ExecExpr::ConstRef(key), c.lty.clone())
                            } else {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::ResolveError,
                                        format!(
                                            "const `{}` is not exposed by module `{}`",
                                            member.name, target.full_name
                                        ),
                                    )
                                    .with_span(member.span),
                                );
                                (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit))
                            }
                        } else if let Some((enum_name, _)) = self
                            .ctor_to_enum
                            .get(&self.type_key(target_idx, &member.name))
                            .cloned()
                        {
                            let short = enum_name
                                .rsplit_once('$')
                                .map_or(enum_name.as_str(), |(_, short)| short);
                            if target_idx == self.current_mod_idx
                                || crate::check::resolve::is_type_ctors_exposed(target, short)
                            {
                                (
                                    ExecExpr::Ctor {
                                        type_name: enum_name.clone(),
                                        ctor_name: member.name.clone(),
                                        args: Vec::new(),
                                    },
                                    LTy::new(Ty::Data(enum_name), pc.clone()),
                                )
                            } else {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::ResolveError,
                                        format!(
                                            "constructor `{}` is not exposed by module `{}`",
                                            member.name, target.full_name
                                        ),
                                    )
                                    .with_span(member.span),
                                );
                                (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit))
                            }
                        } else {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::ResolveError,
                                    format!(
                                        "module `{}` has no exposed const or constructor `{}`",
                                        target.full_name, member.name
                                    ),
                                )
                                .with_span(member.span),
                            );
                            (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit))
                        }
                    } else {
                        self.check_field_access_on_val(cur_ex, cur_lty, member, sp, scope)
                    }
                }
                PostfixStep::MethodCall(member, args, sp) => self.check_method_call_on_val(
                    cur_ex, cur_lty, member, args, sp, env, pc, scope, ret_ctx,
                ),
                PostfixStep::App(args, sp) => {
                    self.check_hof_app(cur_ex, cur_lty, None, args, sp, env, pc, scope, ret_ctx)
                }
                PostfixStep::Index(index, sp) => {
                    let key_hint = match &cur_lty.ty {
                        Ty::Map { key, .. } => Some(key.ty.clone()),
                        Ty::List(_) => Some(Ty::Int),
                        _ => None,
                    };
                    let (iex, ilty) =
                        self.check_expr(index, env, key_hint.as_ref(), pc, scope, ret_ctx);
                    match &cur_lty.ty {
                        Ty::Map { key, val } => {
                            let iex = if !self.types_compat_no_diag(&ilty.ty, &key.ty) {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        format!(
                                            "`Map` index expects key of type `{:?}`, found `{:?}`",
                                            key.ty, ilty.ty
                                        ),
                                    )
                                    .with_span(index.span),
                                );
                                iex
                            } else if ilty.ty != key.ty {
                                surface_type_coerce(iex)
                            } else {
                                iex
                            };
                            (
                                ExecExpr::Prim {
                                    op: ExecPrimOp::Core(PrimOp::MapGet),
                                    args: vec![cur_ex, iex],
                                },
                                LTy::new(
                                    Ty::Option(Box::new(val.ty.clone())),
                                    cur_lty
                                        .tags
                                        .union(&self.whole_value_tags(&ilty))
                                        .union(&self.whole_value_tags(key))
                                        .union(&val.tags)
                                        .union(pc),
                                ),
                            )
                        }
                        Ty::List(elem) => {
                            if ilty.ty != Ty::Int {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "list index must be Int",
                                    )
                                    .with_span(index.span),
                                );
                            }
                            let result = LTy::new(
                                list_lookup_type(&elem.ty),
                                cur_lty.tags.union(&elem.tags).union(&ilty.tags).union(pc),
                            );
                            (
                                self.lower_list_lookup(cur_ex, cur_lty, Some((iex, ilty))),
                                result,
                            )
                        }
                        _ => {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    "indexing requires a List or Map",
                                )
                                .with_span(sp),
                            );
                            (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit))
                        }
                    }
                }
            };
            cur_ex = next_ex;
            cur_lty = next_lty;
        }
        (cur_ex, cur_lty)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "list callbacks share expression, control-flow and return checking"
    )]
    fn check_list_transform(
        &mut self,
        list: ExecExpr,
        list_lty: LTy,
        verb: &str,
        args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        let (initial, callback) = match (verb, args) {
            ("fold", [CallArg::Positional(initial), CallArg::Positional(callback)]) => (
                Some(self.check_expr(initial, env, None, pc, scope, ret_ctx)),
                callback,
            ),
            (method, [CallArg::Positional(callback)]) if method != "fold" => (None, callback),
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!("invalid arguments to `List.{verb}`"),
                    )
                    .with_span(span),
                );
                return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
            }
        };
        let Ty::List(elem) = &list_lty.ty else {
            unreachable!("list transform receiver is already checked");
        };
        let loop_pc = pc.union(&list_lty.tags);
        let item_lty = elem.add_tags(&loop_pc);
        let mut params = Vec::with_capacity(if initial.is_some() { 2 } else { 1 });
        if let Some((_, lty)) = &initial {
            params.push(lty.add_tags(&item_lty.tags));
        }
        params.push(item_lty.clone());
        let expected_ret = match &initial {
            Some((_, lty)) => lty.ty.clone(),
            None if verb == "map" => Ty::Unit,
            None => Ty::Bool,
        };
        let hint = Ty::Fn {
            params: params.clone(),
            pc: loop_pc.clone(),
            ret: Box::new(LTy::public(expected_ret.clone())),
        };
        let (callback_expr, callback_lty) =
            self.check_expr(callback, env, Some(&hint), pc, scope, ret_ctx);
        let Ty::Fn {
            params: callback_params,
            pc: callback_pc,
            ret,
        } = &callback_lty.ty
        else {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!("`List.{verb}` requires a function"),
                )
                .with_span(callback.span),
            );
            return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
        };
        let call_pc = loop_pc.union(&callback_lty.tags);
        if !call_pc.is_subset(callback_pc) {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::PrivacyError,
                    format!("`List.{verb}` callback cannot run under the list's sensitivity tags"),
                )
                .with_span(callback.span),
            );
        }
        if callback_params.len() != params.len() {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!(
                        "`List.{verb}` callback expects {} parameter(s)",
                        params.len()
                    ),
                )
                .with_span(callback.span),
            );
            return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
        }
        if verb != "map" && !self.types_compat_no_diag(&ret.ty, &expected_ret) {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!("`List.{verb}` callback must return {expected_ret:?}"),
                )
                .with_span(callback.span),
            );
        }
        let callback_name = self.fresh("list_callback");
        let list_name = self.fresh("list_input");
        let item = self.fresh("list_item");
        let state = self.fresh("list_state");
        let state_ref = ExecExpr::Var(state.clone());
        let item_ref = ExecExpr::Var(item.clone());
        let mut sources = Vec::with_capacity(params.len());
        if initial.is_some() {
            sources.push(state_ref.clone());
        }
        sources.push(item_ref.clone());
        let applied_lty = ret.add_tags(&call_pc);
        let result_tags = loop_pc.union(&applied_lty.tags);
        if initial.is_some() {
            params[0].tags = params[0].tags.union(&result_tags);
        }
        let applied = ExecExpr::App {
            fn_expr: Box::new(ExecExpr::Var(callback_name.clone())),
            args: sources
                .into_iter()
                .zip(params.iter().zip(callback_params))
                .map(|(arg, (src, dst))| {
                    self.coerce_expr(arg, src, dst, callback.span, "list callback argument")
                })
                .collect(),
        };
        let (seed, lty, next) = match verb {
            "fold" => {
                let Some((seed, seed_lty)) = initial else {
                    unreachable!("fold arguments are already checked");
                };
                let lty = seed_lty.add_tags(&result_tags);
                (
                    seed,
                    lty.clone(),
                    self.coerce_expr(applied, &applied_lty, &lty, span, "fold accumulator"),
                )
            }
            "any?" | "all?" => {
                let all = verb == "all?";
                if !result_tags.is_subset(callback_pc) {
                    self.diags.push(Diagnostic::error(
                        DiagCode::PrivacyError,
                        format!("`List.{verb}` callback must accept the sensitivity tags of its accumulated result"),
                    ).with_span(callback.span));
                }
                let done = ExecExpr::Lit(Literal::Bool(!all));
                let next = if all {
                    ExecExpr::IfE {
                        cond: Box::new(state_ref.clone()),
                        then_br: Box::new(applied),
                        else_br: Box::new(done),
                    }
                } else {
                    ExecExpr::IfE {
                        cond: Box::new(state_ref.clone()),
                        then_br: Box::new(done),
                        else_br: Box::new(applied),
                    }
                };
                (
                    ExecExpr::Lit(Literal::Bool(all)),
                    LTy::new(Ty::Bool, result_tags),
                    next,
                )
            }
            "map" | "filter" => {
                let filtered = verb == "filter";
                let out_elem = if filtered {
                    item_lty.add_tags(&applied_lty.tags)
                } else {
                    applied_lty
                };
                let append = ExecExpr::Prim {
                    op: ExecPrimOp::Core(PrimOp::ListAppend),
                    args: vec![
                        state_ref.clone(),
                        if filtered { item_ref } else { applied.clone() },
                    ],
                };
                let next = if filtered {
                    ExecExpr::IfE {
                        cond: Box::new(applied),
                        then_br: Box::new(append),
                        else_br: Box::new(state_ref.clone()),
                    }
                } else {
                    append
                };
                (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::ListLit(out_elem.clone())),
                        args: Vec::new(),
                    },
                    LTy::new(Ty::List(Box::new(out_elem)), result_tags),
                    next,
                )
            }
            _ => unreachable!(),
        };
        let iter = ExecExpr::ForLoop {
            item_var: item,
            iter_expr: Box::new(ExecExpr::Var(list_name.clone())),
            state_vars: vec![(state.clone(), lty.clone())],
            body: Box::new(ExecExpr::Tuple(vec![next])),
            after: Box::new(state_ref),
        };
        (
            ExecExpr::LetE {
                name: list_name,
                lty: list_lty,
                bound: Box::new(list),
                body: Box::new(ExecExpr::LetE {
                    name: state,
                    lty: lty.clone(),
                    bound: Box::new(seed),
                    body: Box::new(ExecExpr::LetE {
                        name: callback_name,
                        lty: callback_lty,
                        bound: Box::new(callback_expr),
                        body: Box::new(iter),
                    }),
                }),
            },
            lty,
        )
    }

    fn lower_list_lookup(
        &mut self,
        list: ExecExpr,
        list_lty: LTy,
        index: Option<(ExecExpr, LTy)>,
    ) -> ExecExpr {
        let Ty::List(elem) = &list_lty.ty else {
            unreachable!("list lookup receiver is already checked");
        };
        let list_var = self.fresh("indexed_list");
        let list_ref = ExecExpr::Var(list_var.clone());
        let len = ExecExpr::Prim {
            op: ExecPrimOp::Core(PrimOp::ListLen),
            args: vec![list_ref.clone()],
        };
        let (index, index_lty) = index.unwrap_or_else(|| {
            (
                ExecExpr::Prim {
                    op: ExecPrimOp::Core(PrimOp::SubInt),
                    args: vec![len.clone(), ExecExpr::Lit(Literal::int(1i64))],
                },
                LTy::new(Ty::Int, list_lty.tags.clone()),
            )
        });
        let index_var = self.fresh("list_index");
        let index_ref = ExecExpr::Var(index_var.clone());
        let nth = ExecExpr::Prim {
            op: ExecPrimOp::Core(PrimOp::ListNth),
            args: vec![list_ref, index_ref.clone()],
        };
        let (some, inner) = if let Ty::Option(inner) = &elem.ty {
            (nth, inner.as_ref().clone())
        } else {
            (
                ExecExpr::Prim {
                    op: ExecPrimOp::Core(PrimOp::SomeVal(elem.ty.clone())),
                    args: vec![nth],
                },
                elem.ty.clone(),
            )
        };
        let nonnegative = ExecExpr::Prim {
            op: ExecPrimOp::Core(PrimOp::Ge),
            args: vec![index_ref.clone(), ExecExpr::Lit(Literal::int(0i64))],
        };
        let below_end = ExecExpr::Prim {
            op: ExecPrimOp::Core(PrimOp::Lt),
            args: vec![index_ref, len],
        };
        ExecExpr::LetE {
            name: list_var,
            lty: list_lty,
            bound: Box::new(list),
            body: Box::new(ExecExpr::LetE {
                name: index_var,
                lty: index_lty,
                bound: Box::new(index),
                body: Box::new(ExecExpr::IfE {
                    cond: Box::new(ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::AndBool),
                        args: vec![nonnegative, below_end],
                    }),
                    then_br: Box::new(some),
                    else_br: Box::new(ExecExpr::Lit(Literal::NoneLit(inner))),
                }),
            }),
        }
    }

    fn check_field_access_on_val(
        &mut self,
        rex: ExecExpr,
        rlty: LTy,
        member: &ast::SpannedName,
        span: Span,
        scope: LocalScopeKind,
    ) -> (ExecExpr, LTy) {
        if let Some((op, 0)) = collection_method(&rlty.ty, &member.name) {
            return self.collection_prim(op, vec![rex], &[rlty], &TagSet::empty(), span);
        }
        if rlty.ty == Ty::Int {
            let mult = match member.name.as_str() {
                "seconds" => Some(MICROS_PER_SECOND),
                "minutes" => Some(MICROS_PER_MINUTE),
                "hours" => Some(MICROS_PER_HOUR),
                "days" => Some(MICROS_PER_DAY),
                _ => None,
            };
            if let Some(m) = mult {
                if let ExecExpr::Lit(Literal::Int(n)) = &rex
                    && let Some(v) = n.to_i64()
                    && let Some(us) = v.checked_mul(m)
                {
                    return (
                        ExecExpr::Lit(Literal::duration(us)),
                        LTy::new(Ty::Duration, rlty.tags),
                    );
                }
                return (
                    ExecExpr::Prim {
                        op: ExecPrimOp::MakeDuration,
                        args: vec![rex, ExecExpr::Lit(Literal::int(m))],
                    },
                    LTy::new(Ty::Duration, rlty.tags),
                );
            }
        }
        if let Some((op, out_ty)) = numeric_prop_op(&rlty.ty, member.name.as_str()) {
            return (
                ExecExpr::Prim {
                    op,
                    args: vec![rex],
                },
                LTy::new(out_ty, rlty.tags),
            );
        }
        match (&rlty.ty, member.name.as_str()) {
            (Ty::Text, prop) if text_prop_op(prop).is_some() => {
                if let Some((op, out_ty)) = text_prop_op(prop) {
                    return (
                        ExecExpr::Prim {
                            op,
                            args: vec![rex],
                        },
                        LTy::new(out_ty, text_prop_tags(prop, rlty.tags)),
                    );
                }
            }
            (Ty::Date | Ty::Timestamp, prop) if temporal_prop_op(&rlty.ty, prop).is_some() => {
                if let Some((op, out_ty)) = temporal_prop_op(&rlty.ty, prop) {
                    return (
                        ExecExpr::Prim {
                            op,
                            args: vec![rex],
                        },
                        LTy::new(out_ty, rlty.tags),
                    );
                }
            }
            (Ty::Option(_), "some?") => {
                return (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::IsSome),
                        args: vec![rex],
                    },
                    LTy::new(Ty::Bool, rlty.tags),
                );
            }
            (Ty::Option(_), "none?") => {
                return (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::IsNone),
                        args: vec![rex],
                    },
                    LTy::new(Ty::Bool, rlty.tags),
                );
            }
            (Ty::List(_), "size" | "len") => {
                return (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::ListLen),
                        args: vec![rex],
                    },
                    LTy::new(Ty::Int, rlty.tags.remove("untrusted")),
                );
            }
            (Ty::List(_), "empty?") => {
                return (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::ListEmpty),
                        args: vec![rex],
                    },
                    LTy::new(Ty::Bool, rlty.tags.remove("untrusted")),
                );
            }
            (Ty::List(elem), "first" | "last") => {
                let ty = LTy::new(list_lookup_type(&elem.ty), rlty.tags.union(&elem.tags));
                let index = (member.name == "first")
                    .then(|| (ExecExpr::Lit(Literal::int(0i64)), LTy::public(Ty::Int)));
                return (self.lower_list_lookup(rex, rlty, index), ty);
            }
            (Ty::List(el), "first!") => {
                return (
                    ExecExpr::Prim {
                        op: ExecPrimOp::ListFirstBang,
                        args: vec![rex],
                    },
                    LTy::new(el.ty.clone(), rlty.tags.union(&el.tags)),
                );
            }
            (Ty::Table(tt), "empty?") => {
                return (
                    ExecExpr::Prim {
                        op: ExecPrimOp::TableEmpty,
                        args: vec![rex],
                    },
                    LTy::new(Ty::Bool, tt.row_tags.union(&rlty.tags).remove("untrusted")),
                );
            }
            (Ty::Table(tt), "first!") => {
                let row_ty_name = self.register_table_row_type(tt);
                return (
                    ExecExpr::Prim {
                        op: ExecPrimOp::TableFirstBang(row_ty_name.clone()),
                        args: vec![rex],
                    },
                    LTy::new(
                        Ty::Data(row_ty_name),
                        tt.row_tags.union(&tt.order_tags).union(&rlty.tags),
                    ),
                );
            }
            (Ty::Args, "list") => {
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::Core(HostOp::ArgsGet),
                        args: vec![rex],
                    },
                    LTy::public(Ty::List(Box::new(LTy::public(Ty::Text)))),
                );
            }
            (Ty::Args, "first") => {
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::ArgsFirst,
                        args: vec![rex],
                    },
                    LTy::public(Ty::Option(Box::new(Ty::Text))),
                );
            }
            (Ty::Console(_), "printed_lines") => {
                self.require_spec_scope(scope, span, "`console.printed_lines`");
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeConsoleLines,
                        args: vec![rex],
                    },
                    LTy::public(Ty::List(Box::new(LTy::public(Ty::Text)))),
                );
            }
            (Ty::Console(_), "printed_errors") => {
                self.require_spec_scope(scope, span, "`console.printed_errors`");
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeConsoleErrors,
                        args: vec![rex],
                    },
                    LTy::public(Ty::List(Box::new(LTy::public(Ty::Text)))),
                );
            }
            (Ty::Console(_), "printed_tables") => {
                self.require_spec_scope(scope, span, "`console.printed_tables`");
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeConsoleTables,
                        args: vec![rex],
                    },
                    LTy::public(Ty::List(Box::new(LTy::public(Ty::DynamicTable(
                        TagSet::empty(),
                    ))))),
                );
            }
            (Ty::HttpsAllow { .. }, "requests") => {
                self.require_spec_scope(scope, span, "`https.requests`");
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeHttpsRequests,
                        args: vec![rex],
                    },
                    LTy::public(Ty::List(Box::new(LTy::public(Ty::Text)))),
                );
            }
            (Ty::HttpsAllow { .. }, "request_bodies") => {
                self.require_spec_scope(scope, span, "`https.request_bodies`");
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeHttpsBodies,
                        args: vec![rex],
                    },
                    LTy::public(Ty::List(Box::new(LTy::public(Ty::Text)))),
                );
            }
            (Ty::LocalHttpAllow { .. }, "requests") => {
                self.require_spec_scope(scope, span, "`local_http.requests`");
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeLocalHttpRequests,
                        args: vec![rex],
                    },
                    LTy::public(Ty::List(Box::new(LTy::public(Ty::Text)))),
                );
            }
            (Ty::LocalHttpAllow { .. }, "request_bodies") => {
                self.require_spec_scope(scope, span, "`local_http.request_bodies`");
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeLocalHttpBodies,
                        args: vec![rex],
                    },
                    LTy::public(Ty::List(Box::new(LTy::public(Ty::Text)))),
                );
            }
            (Ty::LocalSocketAllow { .. }, "requests") => {
                self.require_spec_scope(scope, span, "`local_socket.requests`");
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeLocalSocketRequests,
                        args: vec![rex],
                    },
                    LTy::public(Ty::List(Box::new(LTy::public(Ty::Text)))),
                );
            }
            (Ty::LocalSocketAllow { .. }, "request_bodies") => {
                self.require_spec_scope(scope, span, "`local_socket.request_bodies`");
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeLocalSocketBodies,
                        args: vec![rex],
                    },
                    LTy::public(Ty::List(Box::new(LTy::public(Ty::Text)))),
                );
            }
            (Ty::WriteFiles { .. }, "written_files") => {
                self.require_spec_scope(scope, span, "`WriteFiles.written_files`");
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeWriteFilesMap,
                        args: vec![rex],
                    },
                    LTy::public(Ty::Map {
                        key: Box::new(LTy::public(Ty::Text)),
                        val: Box::new(LTy::public(Ty::Text)),
                    }),
                );
            }
            (Ty::WriteFiles { .. }, "written_paths") => {
                self.require_spec_scope(scope, span, "`WriteFiles.written_paths`");
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeWriteFilesPaths,
                        args: vec![rex],
                    },
                    LTy::public(Ty::List(Box::new(LTy::public(Ty::Text)))),
                );
            }
            (Ty::WriteTable { .. }, "upsert_count") => {
                self.require_spec_scope(scope, span, "`WriteTable.upsert_count`");
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeWriteTableUpsertCount,
                        args: vec![rex],
                    },
                    LTy::public(Ty::Int),
                );
            }
            (Ty::WriteTable { .. }, "row_count") => {
                self.require_spec_scope(scope, span, "`WriteTable.row_count`");
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeWriteTableRowCount,
                        args: vec![rex],
                    },
                    LTy::public(Ty::Int),
                );
            }
            (Ty::LinearModel, "slope" | "intercept" | "r_squared") => {
                let idx = match member.name.as_str() {
                    "slope" => 0,
                    "intercept" => 1,
                    _ => 2,
                };
                return (
                    ExecExpr::Prim {
                        op: ExecPrimOp::RecordField {
                            type_name: "LinearModel".to_string(),
                            field_name: member.name.clone(),
                            field_idx: idx,
                        },
                        args: vec![rex],
                    },
                    LTy::new(Ty::Float, rlty.tags),
                );
            }
            (Ty::StatTest, "t_stat" | "stat" | "statistic" | "chi2" | "p_value" | "df") => {
                let idx = match member.name.as_str() {
                    "t_stat" | "stat" | "statistic" | "chi2" => 0,
                    "p_value" => 1,
                    _ => 2,
                };
                return (
                    ExecExpr::Prim {
                        op: ExecPrimOp::RecordField {
                            type_name: "StatTest".to_string(),
                            field_name: member.name.clone(),
                            field_idx: idx,
                        },
                        args: vec![rex],
                    },
                    LTy::new(Ty::Float, rlty.tags),
                );
            }
            (Ty::Data(dname), "read_only") if dname == TY_IN_MEMORY_FILES => {
                return (rex, LTy::public(Ty::ReadFiles));
            }
            (Ty::Data(dname), fname) => {
                // TableRow column projection (`bad.line`, `out.first!.department`, ...).
                if let Some(tt) = self.table_row_schemas.get(dname).cloned() {
                    if let Some((idx, cs)) =
                        tt.cols.iter().enumerate().find(|(_, c)| c.name == fname)
                    {
                        return (
                            ExecExpr::Prim {
                                op: ExecPrimOp::RecordField {
                                    type_name: dname.clone(),
                                    field_name: fname.to_string(),
                                    field_idx: idx,
                                },
                                args: vec![rex],
                            },
                            LTy::new(cs.ty.to_ty(), cs.tags.union(&tt.row_tags).union(&rlty.tags)),
                        );
                    }
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("table row has no column `{fname}`"),
                        )
                        .with_span(member.span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                }
                // User struct or UpsertStats field projection.
                if let Some(layout) = self.structs.get(dname).cloned()
                    && let Some(idx) = layout.field_names.iter().position(|f| f == fname)
                {
                    let flty = layout.field_ltys[idx].clone();
                    return (
                        ExecExpr::Prim {
                            op: ExecPrimOp::RecordField {
                                type_name: dname.clone(),
                                field_name: fname.to_string(),
                                field_idx: idx,
                            },
                            args: vec![rex],
                        },
                        LTy::new(flty.ty, flty.tags.union(&rlty.tags)),
                    );
                }
            }
            _ => {}
        }

        self.diags.push(
            Diagnostic::error(
                DiagCode::TypeError,
                format!("unknown field or property `.{}`", member.name),
            )
            .with_span(span),
        );
        (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit))
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "call checker dispatches static namespaces, methods, constructors, and functions"
    )]
    fn check_call(
        &mut self,
        callee: &Expr,
        args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        expected: Option<&Ty>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        // 1. Namespace/module static calls: `Stats.corr(...)`, `Report.new(...)`, `Files.in_memory(...)`,
        //    and imported local/vendored module calls (`Helpers.double(...)`, `Acme.Helpers.double(...)`).
        if let ExprKind::Field { receiver, member } = &callee.kind
            && let Some(ns) = extract_cap_path(receiver)
        {
            return self.check_namespace_call(
                &ns,
                &member.name,
                args,
                span,
                env,
                pc,
                scope,
                ret_ctx,
            );
        }

        // 2. Method calls on a receiver value: `files.read_csv(...)`, `console.print(...)`, `x.round(3)`, etc.
        if let ExprKind::Field { receiver, member } = &callee.kind {
            let (rex, rlty) = self.check_expr(receiver, env, None, pc, scope, ret_ctx);
            return self
                .check_method_call_on_val(rex, rlty, member, args, span, env, pc, scope, ret_ctx);
        }

        // 3. Constructors (`Ok(...)`, `Error(...)`, `Some(...)`, user `Struct(...)`, user `EnumVariant(...)`).
        if let ExprKind::CapName(cname) = &callee.kind {
            return self.check_ctor_call(cname, args, span, env, expected, pc, scope, ret_ctx);
        }

        // 4. Built-in free functions (`date_trunc`, `months_between`, `format_csv`) & user functions.
        if let ExprKind::Ident(fname) = &callee.kind {
            if fname == "format_csv" {
                let Some(CallArg::Positional(tbl_e)) = args.first() else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`format_csv` expects `(table, [sanitize_formulas: Bool])`",
                        )
                        .with_span(span),
                    );
                    return (
                        ExecExpr::Lit(Literal::Text(String::new())),
                        LTy::public(Ty::Text),
                    );
                };
                let (tbl_ex, tbl_lty) = self.check_expr(tbl_e, env, None, pc, scope, ret_ctx);
                let Ty::Table(tt) = &tbl_lty.ty else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!(
                                "`format_csv` requires a `Table` first argument, found `{:?}`",
                                tbl_lty.ty
                            ),
                        )
                        .with_span(tbl_e.span),
                    );
                    return (
                        ExecExpr::Lit(Literal::Text(String::new())),
                        LTy::new(Ty::Text, tbl_lty.tags),
                    );
                };
                return self.check_format_csv_call(
                    tbl_ex,
                    tt,
                    &tbl_lty.tags,
                    &args[1..],
                    span,
                    env,
                    pc,
                    scope,
                    ret_ctx,
                );
            }
            if fname == "date_trunc" {
                return self.check_date_trunc_expr(args, span, env, pc, scope, ret_ctx);
            }
            if (fname == "months_between" || fname == "days_between")
                && let [CallArg::Positional(a), CallArg::Positional(b)] = args
            {
                let (ea, la) = self.check_expr(a, env, Some(&Ty::Date), pc, scope, ret_ctx);
                if la.ty != Ty::Date {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`{fname}` expects `Date` as first argument"),
                        )
                        .with_span(a.span),
                    );
                }
                let (eb, lb) = self.check_expr(b, env, Some(&Ty::Date), pc, scope, ret_ctx);
                if lb.ty != Ty::Date {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`{fname}` expects `Date` as second argument"),
                        )
                        .with_span(b.span),
                    );
                }
                let op = if fname == "months_between" {
                    ExecPrimOp::MonthsBetween
                } else {
                    ExecPrimOp::DaysBetween
                };
                return (
                    ExecExpr::Prim {
                        op,
                        args: vec![ea, eb],
                    },
                    LTy::new(Ty::Int, la.tags.union(&lb.tags)),
                );
            }
            if fname == "add_days"
                && let (Some(CallArg::Positional(d)), Some(days_e)) = (
                    args.first(),
                    extract_one_arg(&args[1.min(args.len())..], "days"),
                )
            {
                let (ed, ld) = self.check_expr(d, env, Some(&Ty::Date), pc, scope, ret_ctx);
                return self
                    .check_date_add_days_expr(ed, ld, d.span, days_e, env, pc, scope, ret_ctx);
            }
            if fname == "at_midnight_in_tz"
                && let (Some(CallArg::Positional(d)), Some(tz_e)) = (
                    args.first(),
                    extract_one_arg(&args[1.min(args.len())..], "tz"),
                )
            {
                let (ed, ld) = self.check_expr(d, env, Some(&Ty::Date), pc, scope, ret_ctx);
                return self
                    .check_date_midnight_tz_expr(ed, ld, d.span, tz_e, env, pc, scope, ret_ctx);
            }
            if (fname == "in_tz" || fname == "date_in_tz")
                && let [CallArg::Positional(a), CallArg::Positional(z)] = args
            {
                let (ea, la) = self.check_expr(a, env, Some(&Ty::Timestamp), pc, scope, ret_ctx);
                if la.ty != Ty::Timestamp {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`{fname}` expects `Timestamp` as first argument"),
                        )
                        .with_span(a.span),
                    );
                }
                let (ez, lz) = self.check_expr(z, env, Some(&Ty::Text), pc, scope, ret_ctx);
                if lz.ty != Ty::Text {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`{fname}` expects a `Text` IANA timezone name"),
                        )
                        .with_span(z.span),
                    );
                }
                let (op, out_ty) = if fname == "in_tz" {
                    (ExecPrimOp::InTz, Ty::Text)
                } else {
                    (ExecPrimOp::DateInTz, Ty::Date)
                };
                return (
                    ExecExpr::Prim {
                        op,
                        args: vec![ea, ez],
                    },
                    LTy::new(out_ty, la.tags.union(&lz.tags)),
                );
            }
            if let Some(resolved_fname) = self.resolve_scoped_fn_name(fname)
                && let Some(sig) = self.fn_sigs.get(&resolved_fname).cloned()
            {
                return self.check_named_call(sig, None, args, span, env, pc, scope, ret_ctx);
            }
        }

        // 5. Higher-order function value call (`f(x)`).
        let (fex, flty) = self.check_expr(callee, env, None, pc, scope, ret_ctx);
        self.check_hof_app(fex, flty, None, args, span, env, pc, scope, ret_ctx)
    }

    /// Check higher-order function / closure application enforcing `pc`, arity, per-argument
    /// sensitivity subtyping (`arg_i.tags ⊆ param_i.tags`), and return-tag propagation.
    #[expect(
        clippy::too_many_arguments,
        reason = "closure application checker validates pc ceiling, arity, and argument sensitivity"
    )]
    fn check_hof_app(
        &mut self,
        fex: ExecExpr,
        flty: LTy,
        first_pre_arg: Option<(ExecExpr, LTy, Span)>,
        rest_args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        let total_args = usize::from(first_pre_arg.is_some()) + rest_args.len();
        let (param_ltys, fn_pc, ret_lty) = match &flty.ty {
            Ty::Fn {
                params,
                pc: fpc,
                ret,
            } => (params.clone(), fpc.clone(), ret.as_ref().clone()),
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "attempted to call a non-function value",
                    )
                    .with_span(span),
                );
                let mut lowered = Vec::with_capacity(total_args);
                if let Some((a0, _, _)) = first_pre_arg {
                    lowered.push(a0);
                }
                for arg in rest_args {
                    let e = match arg {
                        CallArg::Positional(e) | CallArg::Named { value: e, .. } => e,
                    };
                    let (ae, _) = self.check_expr(e, env, None, pc, scope, ret_ctx);
                    lowered.push(ae);
                }
                return (
                    ExecExpr::App {
                        fn_expr: Box::new(fex),
                        args: lowered,
                    },
                    LTy::public(Ty::Unit),
                );
            }
        };

        let call_pc = pc.union(&flty.tags);
        if !call_pc.is_subset(&fn_pc) {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::PrivacyError,
                    format!(
                        "cannot call closure under sensitive control flow {:?} exceeding closure bound {:?}",
                        call_pc.elems(),
                        fn_pc.elems()
                    ),
                )
                .with_span(span),
            );
        }
        if total_args != param_ltys.len() {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!(
                        "closure expects {} argument(s), got {total_args}",
                        param_ltys.len()
                    ),
                )
                .with_span(span),
            );
        }

        let mut lowered = Vec::with_capacity(total_args);
        let mut arg_tags = TagSet::empty();
        let mut arg_idx = 0usize;
        if let Some((mut a0, a0_lty, a0_span)) = first_pre_arg {
            if let Some(plty) = param_ltys.first() {
                a0 = self.coerce_expr(a0, &a0_lty, plty, a0_span, "closure call argument 1");
            }
            arg_tags = arg_tags.union(&a0_lty.tags);
            lowered.push(a0);
            arg_idx = 1;
        }
        for arg in rest_args {
            let e = match arg {
                CallArg::Positional(e) | CallArg::Named { value: e, .. } => e,
            };
            let plty = param_ltys.get(arg_idx);
            let (mut aex, alty) = self.check_expr(e, env, plty.map(|l| &l.ty), pc, scope, ret_ctx);
            if let Some(p) = plty {
                aex = self.coerce_expr(
                    aex,
                    &alty,
                    p,
                    e.span,
                    &format!("closure call argument {}", arg_idx + 1),
                );
            }
            arg_tags = arg_tags.union(&alty.tags);
            lowered.push(aex);
            arg_idx += 1;
        }
        let out_ret = taint_return_with_pc(ret_lty, &arg_tags, &call_pc);
        (
            ExecExpr::App {
                fn_expr: Box::new(fex),
                args: lowered,
            },
            out_ret,
        )
    }

    fn check_scalar_stdlib_arg_type(&mut self, actual: &Ty, expected: &Ty, span: Span) {
        if actual != expected {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!("expected {expected:?}, found {actual:?}"),
                )
                .with_span(span),
            );
        }
    }

    fn scalar_stdlib_args<'arg>(
        &mut self,
        op: ScalarStdlibOp,
        method: &str,
        args: &'arg [CallArg],
        inputs: &[Ty],
        span: Span,
    ) -> Option<Vec<Option<&'arg Expr>>> {
        use ScalarStdlibOp::*;

        let named = match op {
            JsonInt | JsonBool | JsonDecimal | JsonFloat => "path",
            DateFormat | TimestampFormat => "fmt",
            _ => "",
        };
        let padded = matches!(op, TextPadLeft | TextPadRight) && args.len() + 1 == inputs.len();
        let parsed = if args.len() == inputs.len() || padded {
            args.iter()
                .map(|arg| match arg {
                    CallArg::Positional(expr) => Some(Some(expr)),
                    CallArg::Named { name, value, .. } if args.len() == 1 && name.name == named => {
                        Some(Some(value))
                    }
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()
        } else {
            None
        };
        if let Some(mut parsed) = parsed {
            if padded {
                parsed.push(None);
            }
            return Some(parsed);
        }
        self.diags.push(
            Diagnostic::error(
                DiagCode::TypeError,
                format!("`{method}` expects arguments of types {inputs:?}"),
            )
            .with_span(span),
        );
        None
    }

    #[expect(clippy::too_many_arguments, reason = "threads scalar checking context")]
    fn check_scalar_stdlib_call(
        &mut self,
        op: ScalarStdlibOp,
        receiver: Option<(ExecExpr, LTy)>,
        method: &str,
        args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        let (inputs, output) = op.signature();
        let inputs = &inputs[usize::from(receiver.is_some())..];
        let Some(parsed) = self.scalar_stdlib_args(op, method, args, inputs, span) else {
            return (ExecExpr::Lit(Literal::Unit), LTy::public(output));
        };
        let mut tags = pc.clone();
        let mut args = Vec::new();
        if let Some((receiver, lty)) = receiver {
            tags = tags.union(&lty.tags);
            args.push(receiver);
        }
        for (arg, expected) in parsed.into_iter().zip(inputs) {
            if let Some(expr) = arg {
                let (expr_out, lty) =
                    self.check_expr(expr, env, Some(expected), pc, scope, ret_ctx);
                self.check_scalar_stdlib_arg_type(&lty.ty, expected, expr.span);
                tags = tags.union(&lty.tags);
                args.push(expr_out);
            } else {
                args.push(ExecExpr::Lit(Literal::Text(" ".to_string())));
            }
        }
        if op.validates_untrusted() {
            tags = tags.remove("untrusted").union(pc);
        }
        (
            ExecExpr::Prim {
                op: scalar_stdlib_prim(op),
                args,
            },
            LTy::new(output, tags),
        )
    }

    fn check_row_math(
        &mut self,
        method: &str,
        args: &[CallArg],
        span: Span,
        cols: &[ColSpec],
        outer_env: &HashMap<Ident, VarBinding>,
        allow_dot_self: bool,
    ) -> Option<(ExecRowExpr, Ty, TagSet)> {
        let float_op = math_float_op(method);
        let arity = match &float_op {
            Some((_, arity)) => *arity,
            None if matches!(method, "min" | "max") => 2,
            None => return None,
        };
        let mut tags = TagSet::empty();
        let mut ty = float_op.as_ref().map(|_| Ty::Float);
        let mut values = Vec::with_capacity(arity);
        for arg in args {
            let CallArg::Positional(arg) = arg else { break };
            let (value, actual, arg_tags) =
                self.check_row_expr(arg, cols, outer_env, ty.as_ref(), allow_dot_self);
            let expected = ty.get_or_insert_with(|| actual.clone());
            self.check_scalar_stdlib_arg_type(&actual, expected, arg.span);
            tags = tags.union(&arg_tags);
            values.push(value);
        }
        if args.len() != arity || values.len() != arity {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!("Math.{method} expects {arity} positional argument(s)"),
                )
                .with_span(span),
            );
            return Some((ExecRowExpr::Lit(Literal::Unit), Ty::Unit, tags));
        }
        if let Some((op, _)) = float_op {
            return Some((
                ExecRowExpr::Prim {
                    op: ExecPrimOp::Core(PrimOp::Ext(Box::new(op))),
                    args: values,
                },
                Ty::Float,
                tags,
            ));
        }
        let ty = ty?;
        if !matches!(ty, Ty::Int | Ty::Decimal | Ty::Float) {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!("Math.{method} requires numeric arguments"),
                )
                .with_span(span),
            );
        }
        // Bind both operands once, including when either contains another extremum.
        let fn_name = self.fresh("row_math");
        let lty = LTy::new(ty.clone(), tags.clone());
        let helper = ExecFun {
            name: fn_name.clone(),
            kind: FunKind::Function,
            is_pure: true,
            params: vec![("left".into(), lty.clone()), ("right".into(), lty.clone())],
            pc: TagSet::empty(),
            ret: lty,
            body: math_extremum(method, "left", "right"),
        };
        self.checked_funs.insert(fn_name.clone(), helper);
        Some((
            ExecRowExpr::CallPure {
                fn_name,
                args: values,
            },
            ty,
            tags,
        ))
    }

    #[expect(clippy::too_many_arguments, reason = "threads row checking context")]
    fn check_row_scalar_stdlib_call(
        &mut self,
        op: ScalarStdlibOp,
        receiver: Option<(ExecRowExpr, TagSet)>,
        method: &str,
        args: &[CallArg],
        span: Span,
        cols: &[ColSpec],
        outer_env: &HashMap<Ident, VarBinding>,
        allow_dot_self: bool,
    ) -> (ExecRowExpr, Ty, TagSet) {
        let (inputs, output) = op.signature();
        let inputs = &inputs[usize::from(receiver.is_some())..];
        let Some(parsed) = self.scalar_stdlib_args(op, method, args, inputs, span) else {
            return (ExecRowExpr::Lit(Literal::Unit), output, TagSet::empty());
        };
        let mut tags = TagSet::empty();
        let mut args = Vec::new();
        if let Some((receiver, receiver_tags)) = receiver {
            tags = receiver_tags;
            args.push(receiver);
        }
        for (arg, expected) in parsed.into_iter().zip(inputs) {
            if let Some(expr) = arg {
                let (expr_out, ty, expr_tags) =
                    self.check_row_expr(expr, cols, outer_env, Some(expected), allow_dot_self);
                self.check_scalar_stdlib_arg_type(&ty, expected, expr.span);
                tags = tags.union(&expr_tags);
                args.push(expr_out);
            } else {
                args.push(ExecRowExpr::Lit(Literal::Text(" ".to_string())));
            }
        }
        if op.validates_untrusted() {
            tags = tags.remove("untrusted");
        }
        (
            ExecRowExpr::Prim {
                op: scalar_stdlib_prim(op),
                args,
            },
            output,
            tags,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "namespace call handles stdlib modules and spec-only fake constructors"
    )]
    fn check_namespace_call(
        &mut self,
        ns: &str,
        method: &str,
        args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        let Some(namespace) = self.scoped_namespace(ns) else {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::ResolveError,
                    format!("namespace `{ns}` requires an explicit `use`"),
                )
                .with_span(span),
            );
            return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
        };
        let ns = namespace.as_str();
        if let Some((op, arity)) = collection_op(ns, method)
            && let Some(CallArg::Positional(receiver)) = args.first()
        {
            let (rex, rlty) = self.check_expr(receiver, env, None, pc, scope, ret_ctx);
            return self.check_collection_method(
                op,
                arity,
                rex,
                rlty,
                &args[1..],
                span,
                env,
                pc,
                scope,
                ret_ctx,
            );
        }
        if let Some(op) = scalar_stdlib_namespace(ns, method) {
            return self
                .check_scalar_stdlib_call(op, None, method, args, span, env, pc, scope, ret_ctx);
        }
        if ns == "Math"
            && let Some((op, arity)) = math_float_op(method)
        {
            let mut lowered = Vec::with_capacity(arity);
            let mut tags = pc.clone();
            for arg in args {
                let CallArg::Positional(expr) = arg else {
                    break;
                };
                let (value, lty) = self.check_expr(expr, env, Some(&Ty::Float), pc, scope, ret_ctx);
                if lty.ty != Ty::Float {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`Math.{method}` expects Float arguments"),
                        )
                        .with_span(expr.span),
                    );
                }
                tags = tags.union(&lty.tags);
                lowered.push(value);
            }
            if lowered.len() != arity || args.len() != arity {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!("`Math.{method}` expects {arity} positional argument(s)"),
                    )
                    .with_span(span),
                );
            }
            return (
                ExecExpr::Prim {
                    op: ExecPrimOp::Core(PrimOp::Ext(Box::new(op))),
                    args: lowered,
                },
                LTy::new(Ty::Float, tags),
            );
        }
        match (ns, method) {
            ("List", "first" | "last" | "concat" | "map" | "filter" | "fold" | "any?" | "all?") => {
                let [CallArg::Positional(list), rest @ ..] = args else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`List.{method}` expects a list as its first argument"),
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let (list, lty) = self.check_expr(list, env, None, pc, scope, ret_ctx);
                let member = ast::SpannedName {
                    name: method.to_string(),
                    span,
                };
                if matches!(method, "first" | "last") && rest.is_empty() {
                    self.check_field_access_on_val(list, lty, &member, span, scope)
                } else {
                    self.check_method_call_on_val(
                        list, lty, &member, rest, span, env, pc, scope, ret_ctx,
                    )
                }
            }
            ("Math", "min" | "max") => {
                let [CallArg::Positional(left), CallArg::Positional(right)] = args else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`Math.{method}` expects two positional arguments"),
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let (left_expr, left_lty) = self.check_expr(left, env, None, pc, scope, ret_ctx);
                let (right_expr, right_lty) =
                    self.check_expr(right, env, Some(&left_lty.ty), pc, scope, ret_ctx);
                if left_lty.ty != right_lty.ty
                    || !matches!(left_lty.ty, Ty::Int | Ty::Decimal | Ty::Float)
                {
                    self.diags.push(Diagnostic::error(
                        DiagCode::TypeError, format!("`Math.{method}` requires two Int, Decimal, or Float values of the same type"),
                    ).with_span(span));
                }
                let result = left_lty.add_tags(&right_lty.tags.union(pc));
                let left = self.fresh("math_left");
                let right = self.fresh("math_right");
                let choose = math_extremum(method, &left, &right);
                (
                    ExecExpr::LetE {
                        name: left,
                        lty: left_lty,
                        bound: Box::new(left_expr),
                        body: Box::new(ExecExpr::LetE {
                            name: right,
                            lty: right_lty,
                            bound: Box::new(right_expr),
                            body: Box::new(choose),
                        }),
                    },
                    result,
                )
            }
            ("Clock", "fixed") => {
                if !matches!(scope, LocalScopeKind::Spec) {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::CapabilityError,
                            "`Clock.fixed` is only available in tests and examples",
                        )
                        .with_span(span),
                    );
                }
                let timestamp =
                    extract_one_arg(args, "iso_text").and_then(|expr| match &expr.kind {
                        ExprKind::Text { value, .. } => {
                            crate::formats::time::parse_iso_timestamp(value).ok()
                        }
                        _ => None,
                    });
                let Some(timestamp) = timestamp else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`Clock.fixed` expects an ISO 8601 timestamp string literal",
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                (
                    ExecExpr::Host {
                        op: ExecHostOp::Core(HostOp::Ext(Box::new(ExtHostOp::FakeClock))),
                        args: vec![ExecExpr::Lit(Literal::timestamp(timestamp))],
                    },
                    LTy::new(Ty::Clock, pc.clone()),
                )
            }
            ("Json", "encode") => {
                if args.len() != 1 {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`Json.encode` requires exactly 1 positional argument",
                        )
                        .with_span(span),
                    );
                    return (
                        ExecExpr::Lit(Literal::Text(String::new())),
                        LTy::public(Ty::Text),
                    );
                }
                let Some(CallArg::Positional(arg_e)) = args.first() else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`Json.encode` requires a positional argument",
                        )
                        .with_span(span),
                    );
                    return (
                        ExecExpr::Lit(Literal::Text(String::new())),
                        LTy::public(Ty::Text),
                    );
                };
                let (vex, vlty) = self.check_expr(arg_e, env, None, pc, scope, ret_ctx);
                let (tags, row_fields) =
                    match self.collect_json_encodable_tags(&vlty, arg_e.span, "`Json.encode`", 0) {
                        Ok(res) => res,
                        Err(()) => (TagSet::empty(), None),
                    };
                (
                    ExecExpr::Prim {
                        op: ExecPrimOp::JsonEncode { row_fields },
                        args: vec![vex],
                    },
                    LTy::new(Ty::Text, tags.union(pc)),
                )
            }
            ("Report", "new") => {
                let (tex, tlty) = match args.first() {
                    Some(CallArg::Positional(e)) => {
                        self.check_expr(e, env, Some(&Ty::Text), pc, scope, ret_ctx)
                    }
                    _ => (
                        ExecExpr::Lit(Literal::Text(String::new())),
                        LTy::public(Ty::Text),
                    ),
                };
                (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::ReportNew),
                        args: vec![tex],
                    },
                    LTy::new(Ty::Report(tlty.effective_tags()), TagSet::empty()),
                )
            }
            ("Table", "concat") => {
                let Some(CallArg::Positional(e)) = args.first() else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`Table.concat` expects a `List(Table(...))`",
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let (lex, llty) = self.check_expr(e, env, None, pc, scope, ret_ctx);
                let tt = match &llty.ty {
                    Ty::List(el) => match &el.ty {
                        Ty::Table(t) => t.clone(),
                        _ => TableTy::default(),
                    },
                    _ => TableTy::default(),
                };
                (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::TableConcat(tt.clone())),
                        args: vec![lex],
                    },
                    LTy::new(Ty::Table(tt), llty.tags),
                )
            }
            ("Args", "of") => {
                self.require_spec_scope(scope, span, "`Args.of(...)`");
                let (lex, _) = match args.first() {
                    Some(CallArg::Positional(e)) => self.check_expr(
                        e,
                        env,
                        Some(&Ty::List(Box::new(LTy::public(Ty::Text)))),
                        pc,
                        scope,
                        ret_ctx,
                    ),
                    _ => (
                        ExecExpr::Prim {
                            op: ExecPrimOp::Core(PrimOp::ListLit(LTy::public(Ty::Text))),
                            args: Vec::new(),
                        },
                        LTy::public(Ty::List(Box::new(LTy::public(Ty::Text)))),
                    ),
                };
                (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeArgsOf,
                        args: vec![lex],
                    },
                    LTy::public(Ty::Args),
                )
            }
            ("Files", "in_memory") => {
                self.require_spec_scope(scope, span, "`Files.in_memory(...)`");
                let (mex, _) = match args.first() {
                    Some(CallArg::Positional(e)) => {
                        self.check_expr(e, env, None, pc, scope, ret_ctx)
                    }
                    _ => (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit)),
                };
                (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeFilesInMemory,
                        args: vec![mex],
                    },
                    LTy::public(Ty::Data(TY_IN_MEMORY_FILES.to_string())),
                )
            }
            ("Files", "fake_writer") => {
                self.require_spec_scope(scope, span, "`Files.fake_writer(...)`");
                let root = match args.first() {
                    Some(CallArg::Positional(Expr {
                        kind: ExprKind::Text { value, .. },
                        ..
                    })) => value.clone(),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::CapabilityError,
                                "`Files.fake_writer` requires a directory prefix string literal",
                            )
                            .with_span(span),
                        );
                        String::new()
                    }
                };
                let allows = self.extract_fake_allows_list(args);
                (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeWriteFiles {
                            root: root.clone(),
                            allows: allows.clone(),
                        },
                        args: Vec::new(),
                    },
                    LTy::public(Ty::WriteFiles { root, allows }),
                )
            }
            ("Console", "fake") => {
                self.require_spec_scope(scope, span, "`Console.fake()`");
                (
                    ExecExpr::Host {
                        op: ExecHostOp::Core(HostOp::FakeConsole(TagSet::empty())),
                        args: Vec::new(),
                    },
                    LTy::public(Ty::Console(TagSet::empty())),
                )
            }
            ("Secret", "fake") => {
                self.require_spec_scope(scope, span, "`Secret.fake(...)`");
                let (sex, _) = match args.first() {
                    Some(CallArg::Positional(e)) => {
                        self.check_expr(e, env, Some(&Ty::Text), pc, scope, ret_ctx)
                    }
                    _ => (
                        ExecExpr::Lit(Literal::Text("fake-secret".to_string())),
                        LTy::public(Ty::Text),
                    ),
                };
                (
                    ExecExpr::Host {
                        op: ExecHostOp::Core(HostOp::FakeSecret(String::new())),
                        args: vec![sex],
                    },
                    LTy::public(Ty::FakeSecret),
                )
            }
            ("Https", "fake") => {
                self.require_spec_scope(scope, span, "`Https.fake(...)`");
                let host = match args.first() {
                    Some(CallArg::Positional(Expr {
                        kind: ExprKind::Text { value, .. },
                        ..
                    })) => value.clone(),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::CapabilityError,
                                "`Https.fake` requires a hostname string literal as its first argument",
                            )
                            .with_span(span),
                        );
                        String::new()
                    }
                };
                let (resp_ex, allows) = self.extract_fake_net_args(args, env, pc, scope, ret_ctx);
                (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeHttps {
                            host: host.clone(),
                            allows: allows.clone(),
                        },
                        args: vec![resp_ex],
                    },
                    LTy::public(Ty::HttpsAllow { host, allows }),
                )
            }
            ("LocalHttp", "fake") => {
                self.require_spec_scope(scope, span, "`LocalHttp.fake(...)`");
                let target = match args.first() {
                    Some(CallArg::Positional(Expr {
                        kind: ExprKind::Text { value, .. },
                        span: arg_span,
                    })) => match crate::net::parse_loopback_authority(value) {
                        Ok(parsed) => LocalHttpTarget::Pinned(parsed.canonical_authority()),
                        Err(err) => {
                            self.diags.push(
                                Diagnostic::error(DiagCode::CapabilityError, err.message)
                                    .with_span(*arg_span),
                            );
                            LocalHttpTarget::Pinned(String::new())
                        }
                    },
                    Some(CallArg::Positional(Expr {
                        kind: ExprKind::CapName(name),
                        ..
                    })) => LocalHttpTarget::Named(name.clone()),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::CapabilityError,
                                "`LocalHttp.fake` requires a `\"host:port\"` literal or service name as its first argument",
                            )
                            .with_span(span),
                        );
                        LocalHttpTarget::Pinned(String::new())
                    }
                };
                let (resp_ex, allows) = self.extract_fake_net_args(args, env, pc, scope, ret_ctx);
                (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeLocalHttp {
                            target: target.clone(),
                            allows: allows.clone(),
                        },
                        args: vec![resp_ex],
                    },
                    LTy::public(Ty::LocalHttpAllow { target, allows }),
                )
            }
            ("S3", "fake") => {
                self.require_spec_scope(scope, span, "S3.fake");
                let literal = match args.first() {
                    Some(CallArg::Positional(Expr {
                        kind: ExprKind::Text { value, .. },
                        ..
                    })) => Some(value.as_str()),
                    _ => None,
                };
                let target = self.s3_target(literal, span);
                let allows = self.extract_fake_allows_list(args);
                let map_ty = Ty::Map {
                    key: Box::new(LTy::public(Ty::Text)),
                    val: Box::new(LTy::public(Ty::Text)),
                };
                let (objects, object_ty) = named_expr_arg(args, "objects").map_or_else(
                    || (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit)),
                    |e| self.check_expr(e, env, Some(&map_ty), pc, scope, ret_ctx),
                );
                let tags = self.whole_value_tags(&object_ty).union(pc);
                (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeS3 {
                            target: target.clone(),
                            allows: allows.clone(),
                        },
                        args: vec![objects],
                    },
                    LTy::new(Ty::S3Allow { target, allows }, tags),
                )
            }
            ("LocalSocket", "fake") => {
                self.require_spec_scope(scope, span, "`LocalSocket.fake(...)`");
                let target = match args.first() {
                    Some(CallArg::Positional(Expr {
                        kind: ExprKind::Text { value, .. },
                        span: arg_span,
                    })) => match crate::net::validate_local_socket_path(value) {
                        Ok(valid) => LocalSocketTarget::Pinned(valid),
                        Err(err) => {
                            self.diags.push(
                                Diagnostic::error(DiagCode::CapabilityError, err.message)
                                    .with_span(*arg_span),
                            );
                            LocalSocketTarget::Pinned(String::new())
                        }
                    },
                    Some(CallArg::Positional(Expr {
                        kind: ExprKind::CapName(name),
                        ..
                    })) => LocalSocketTarget::Named(name.clone()),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::CapabilityError,
                                "`LocalSocket.fake` requires a socket path literal or service name as its first argument",
                            )
                            .with_span(span),
                        );
                        LocalSocketTarget::Pinned(String::new())
                    }
                };
                let (resp_ex, allows) = self.extract_fake_net_args(args, env, pc, scope, ret_ctx);
                (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeLocalSocket {
                            target: target.clone(),
                            allows: allows.clone(),
                        },
                        args: vec![resp_ex],
                    },
                    LTy::public(Ty::LocalSocketAllow { target, allows }),
                )
            }
            ("DB", "in_memory") => {
                self.require_spec_scope(scope, span, "`DB.in_memory(...)`");
                let db = match args.first() {
                    Some(CallArg::Positional(Expr {
                        kind: ExprKind::CapName(s),
                        ..
                    })) => s.clone(),
                    _ => "InMemory".to_string(),
                };
                let mut table_names = Vec::new();
                let mut tbl_args = Vec::new();
                if let Some(CallArg::Positional(Expr {
                    kind: ExprKind::Map(entries),
                    ..
                })) = args.get(1)
                {
                    for (k, v) in entries {
                        let sname = match &k.kind {
                            ExprKind::CapName(s) | ExprKind::Ident(s) => s.clone(),
                            ExprKind::Text { value: s, .. } => s.clone(),
                            _ => continue,
                        };
                        let expected_tbl = self
                            .schemas
                            .get(&sname)
                            .map(|cs| Ty::Table(cs.decl.schema.clone()));
                        let (mut vex, vlty) =
                            self.check_expr(v, env, expected_tbl.as_ref(), pc, scope, ret_ctx);
                        if let Some(Ty::Table(dst_tt)) = &expected_tbl {
                            vex = self.coerce_expr(
                                vex,
                                &vlty,
                                &LTy::public(Ty::Table(dst_tt.clone())),
                                v.span,
                                &format!("DB.in_memory table `{sname}`"),
                            );
                        }
                        table_names.push(sname);
                        tbl_args.push(vex);
                    }
                }
                (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeDbInMemory {
                            db: db.clone(),
                            table_names,
                        },
                        args: tbl_args,
                    },
                    LTy::public(Ty::ReadDB(db)),
                )
            }
            ("DB", "fake_write_table") => {
                self.require_spec_scope(scope, span, "`DB.fake_write_table(...)`");
                let db = match args.first() {
                    Some(CallArg::Positional(Expr {
                        kind: ExprKind::CapName(s),
                        ..
                    })) => s.clone(),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::CapabilityError,
                                "`DB.fake_write_table` requires a capitalized database name as first argument",
                            )
                            .with_span(span),
                        );
                        "InMemory".to_string()
                    }
                };
                let table_name = match args.get(1) {
                    Some(CallArg::Positional(Expr {
                        kind: ExprKind::Text { value, .. },
                        ..
                    })) => value.clone(),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::CapabilityError,
                                "`DB.fake_write_table` requires a table name string literal as second argument",
                            )
                            .with_span(span),
                        );
                        String::new()
                    }
                };
                let allows = self.extract_fake_allows_list(args);
                let mut op_args = Vec::new();
                if let Some(init_e) = named_expr_arg(args, "initial") {
                    let (iex, ilty) = self.check_expr(init_e, env, None, pc, scope, ret_ctx);
                    if !matches!(ilty.ty, Ty::Table(_)) {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`DB.fake_write_table(initial: ...)` expects a `Table`",
                            )
                            .with_span(init_e.span),
                        );
                    }
                    op_args.push(iex);
                }
                let mut resolved_table = table_name;
                let mut dest_cols = Vec::new();
                if let Some(locked_db) = self.schema_lock.and_then(|l| l.find_db(&db))
                    && let Ok(tbl) = locked_db.resolve_table(&resolved_table)
                {
                    resolved_table = tbl.name.clone();
                    dest_cols = tbl.cols.iter().map(LockedCol::to_col_spec).collect();
                }
                (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeWriteTable {
                            db: db.clone(),
                            table: resolved_table.clone(),
                            dest_cols: dest_cols.clone(),
                            dest_row_tags: TagSet::empty(),
                            allows: allows.clone(),
                        },
                        args: op_args,
                    },
                    LTy::public(Ty::WriteTable {
                        db,
                        table_name: resolved_table,
                        dest_cols,
                        dest_row_tags: TagSet::empty(),
                        allows,
                    }),
                )
            }
            ("Stats", "corr") => {
                let Some(CallArg::Positional(tbl_e)) = args.first() else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`Stats.corr` requires a table argument",
                        )
                        .with_span(span),
                    );
                    return (
                        ExecExpr::Lit(Literal::Float(Float64::ZERO)),
                        LTy::public(Ty::Float),
                    );
                };
                let (tex, tlty) = self.check_expr(tbl_e, env, None, pc, scope, ret_ctx);
                let col_x = named_dot_col(args, "x").unwrap_or_default();
                let col_y = named_dot_col(args, "y").unwrap_or_default();
                if let Ty::Table(ref tt) = tlty.ty {
                    for cname in [&col_x, &col_y] {
                        match tt.find_col(cname) {
                            None => self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!("unknown column `.{cname}` in `Stats.corr`"),
                                )
                                .with_span(span),
                            ),
                            Some(cs) if numeric_core_of_scalar(&cs.ty).is_none() => {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        format!("`Stats.corr` requires numeric column `.{cname}`"),
                                    )
                                    .with_span(span),
                                );
                            }
                            Some(_) => {}
                        }
                    }
                }
                let is_spearman = match named_expr_arg(args, "method") {
                    None => false,
                    Some(Expr {
                        kind: ExprKind::Atom(m),
                        ..
                    }) if m == "pearson" => false,
                    Some(Expr {
                        kind: ExprKind::Atom(m),
                        ..
                    }) if m == "spearman" => true,
                    Some(other) => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`Stats.corr` `method:` must be `:pearson` or `:spearman`",
                            )
                            .with_span(other.span),
                        );
                        false
                    }
                };
                let tags = stats_col_tags(&tlty, &[&col_x, &col_y]);
                let op = if is_spearman {
                    ExecPrimOp::StatsCorrSpearman { col_x, col_y }
                } else {
                    ExecPrimOp::Core(PrimOp::StatsCorr { col_x, col_y })
                };
                (
                    ExecExpr::Prim {
                        op,
                        args: vec![tex],
                    },
                    LTy::new(Ty::Float, tags),
                )
            }
            ("Stats", "linear_regression") => {
                let Some(CallArg::Positional(tbl_e)) = args.first() else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`Stats.linear_regression` requires a table argument",
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::LinearModel));
                };
                let (tex, tlty) = self.check_expr(tbl_e, env, None, pc, scope, ret_ctx);
                let col_x = named_dot_col(args, "x").unwrap_or_default();
                let col_y = named_dot_col(args, "y").unwrap_or_default();
                if let Ty::Table(ref tt) = tlty.ty {
                    for cname in [&col_x, &col_y] {
                        match tt.find_col(cname) {
                            None => self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!(
                                        "unknown column `.{cname}` in `Stats.linear_regression`"
                                    ),
                                )
                                .with_span(span),
                            ),
                            Some(cs) if numeric_core_of_scalar(&cs.ty).is_none() => {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        format!(
                                            "`Stats.linear_regression` requires numeric column `.{cname}`"
                                        ),
                                    )
                                    .with_span(span),
                                );
                            }
                            Some(_) => {}
                        }
                    }
                }
                let tags = stats_col_tags(&tlty, &[&col_x, &col_y]);
                (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::StatsLinReg { col_x, col_y }),
                        args: vec![tex],
                    },
                    LTy::new(Ty::LinearModel, tags),
                )
            }
            ("Stats", "t_test") => {
                if let (Some(CallArg::Positional(a_e)), Some(CallArg::Positional(b_e))) =
                    (args.first(), args.get(1))
                {
                    let (ea, la) = self.check_expr(a_e, env, None, pc, scope, ret_ctx);
                    let (eb, lb) = self.check_expr(b_e, env, None, pc, scope, ret_ctx);
                    let col = named_dot_col(args, "column").unwrap_or_default();
                    let tags = stats_col_tags(&la, &[&col]).union(&stats_col_tags(&lb, &[&col]));
                    return (
                        ExecExpr::Prim {
                            op: ExecPrimOp::StatsWelchTTest { col },
                            args: vec![ea, eb],
                        },
                        LTy::new(Ty::StatTest, tags),
                    );
                }
                (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::StatTest))
            }
            ("Stats", "chi_square") => {
                let Some(CallArg::Positional(tbl_e)) = args.first() else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`Stats.chi_square` requires a table argument",
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::StatTest));
                };
                let (tex, tlty) = self.check_expr(tbl_e, env, None, pc, scope, ret_ctx);
                let xy = (named_dot_col(args, "x"), named_dot_col(args, "y"));
                let oe = (
                    named_dot_col(args, "observed"),
                    named_dot_col(args, "expected"),
                );
                match (xy, oe) {
                    ((Some(col_x), Some(col_y)), (None, None)) => {
                        if let Ty::Table(ref tt) = tlty.ty {
                            for cname in [&col_x, &col_y] {
                                if tt.find_col(cname).is_none() {
                                    self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::TypeError,
                                            format!(
                                                "unknown column `.{cname}` in `Stats.chi_square`"
                                            ),
                                        )
                                        .with_span(span),
                                    );
                                }
                            }
                        }
                        let tags = stats_col_tags(&tlty, &[&col_x, &col_y]);
                        (
                            ExecExpr::Prim {
                                op: ExecPrimOp::StatsChiSquareIndependence { col_x, col_y },
                                args: vec![tex],
                            },
                            LTy::new(Ty::StatTest, tags),
                        )
                    }
                    ((None, None), (Some(observed), Some(expected))) => {
                        if let Ty::Table(ref tt) = tlty.ty {
                            for cname in [&observed, &expected] {
                                match tt.find_col(cname) {
                                    None => self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::TypeError,
                                            format!(
                                                "unknown column `.{cname}` in `Stats.chi_square`"
                                            ),
                                        )
                                        .with_span(span),
                                    ),
                                    Some(cs) if numeric_core_of_scalar(&cs.ty).is_none() => {
                                        self.diags.push(
                                            Diagnostic::error(
                                                DiagCode::TypeError,
                                                format!(
                                                    "`Stats.chi_square` goodness-of-fit requires numeric column `.{cname}`"
                                                ),
                                            )
                                            .with_span(span),
                                        );
                                    }
                                    Some(_) => {}
                                }
                            }
                        }
                        let tags = stats_col_tags(&tlty, &[&observed, &expected]);
                        (
                            ExecExpr::Prim {
                                op: ExecPrimOp::StatsChiSquareGof { observed, expected },
                                args: vec![tex],
                            },
                            LTy::new(Ty::StatTest, tags),
                        )
                    }
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`Stats.chi_square` requires either `(tbl, x: .a, y: .b)` or `(tbl, observed: .obs, expected: .exp)`",
                            )
                            .with_span(span),
                        );
                        (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::StatTest))
                    }
                }
            }
            ("Stats", "outliers") => {
                let Some(CallArg::Positional(tbl_e)) = args.first() else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`Stats.outliers` requires a table argument",
                        )
                        .with_span(span),
                    );
                    return (
                        ExecExpr::Lit(Literal::Unit),
                        LTy::public(Ty::Table(TableTy::default())),
                    );
                };
                let (tex, tlty) = self.check_expr(tbl_e, env, None, pc, scope, ret_ctx);
                let col = named_dot_col(args, "column").unwrap_or_default();
                let method = match named_expr_arg(args, "method") {
                    None => crate::stats::OutlierMethod::ZScore,
                    Some(Expr {
                        kind: ExprKind::Atom(m),
                        ..
                    }) if m == "zscore" => crate::stats::OutlierMethod::ZScore,
                    Some(Expr {
                        kind: ExprKind::Atom(m),
                        ..
                    }) if m == "iqr" => crate::stats::OutlierMethod::Iqr,
                    Some(other) => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`Stats.outliers` `method:` must be `:zscore` or `:iqr`",
                            )
                            .with_span(other.span),
                        );
                        crate::stats::OutlierMethod::ZScore
                    }
                };
                let default_thresh = match method {
                    crate::stats::OutlierMethod::ZScore => 3.0_f64,
                    crate::stats::OutlierMethod::Iqr => 1.5_f64,
                };
                let (thresh_ex, thresh_tags) = match named_expr_arg(args, "threshold") {
                    Some(te) => {
                        let (ex, lty) =
                            self.check_expr(te, env, Some(&Ty::Float), pc, scope, ret_ctx);
                        if !matches!(lty.ty, Ty::Float | Ty::Int | Ty::Decimal) {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    "`Stats.outliers` `threshold:` must be numeric (`Float`, `Decimal`, or `Int`)",
                                )
                                .with_span(te.span),
                            );
                        }
                        (ex, lty.effective_tags())
                    }
                    None => (
                        ExecExpr::Lit(Literal::Float(Float64::from_f64(default_thresh))),
                        TagSet::empty(),
                    ),
                };
                let flag_col = match named_expr_arg(args, "flag") {
                    None => "outlier?".to_string(),
                    Some(Expr {
                        kind: ExprKind::Text { value: s, .. },
                        ..
                    }) if !s.is_empty() => s.clone(),
                    Some(other) => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`Stats.outliers` `flag:` must be a non-empty string literal",
                            )
                            .with_span(other.span),
                        );
                        "outlier?".to_string()
                    }
                };
                let Ty::Table(ref in_tt) = tlty.ty else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`Stats.outliers` first argument must be a `Table`",
                        )
                        .with_span(tbl_e.span),
                    );
                    return (
                        ExecExpr::Lit(Literal::Unit),
                        LTy::public(Ty::Table(TableTy::default())),
                    );
                };
                let col_tags = match in_tt.find_col(&col) {
                    Some(cs) => {
                        if numeric_core_of_scalar(&cs.ty).is_none() {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!("`Stats.outliers` requires numeric column `.{col}`"),
                                )
                                .with_span(span),
                            );
                        }
                        cs.tags.clone()
                    }
                    None => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!("unknown column `.{col}` in `Stats.outliers`"),
                            )
                            .with_span(span),
                        );
                        TagSet::empty()
                    }
                };
                if in_tt.find_col(&flag_col).is_some() {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!(
                                "`Stats.outliers` flag column `{flag_col}` already exists in table"
                            ),
                        )
                        .with_span(span),
                    );
                }
                let flag_tags = col_tags
                    .union(&in_tt.row_tags)
                    .union(&in_tt.order_tags)
                    .union(&thresh_tags);
                let mut out_cols = in_tt.cols.clone();
                out_cols.push(ColSpec {
                    name: flag_col.clone(),
                    ty: ScalarTy::Bool,
                    tags: flag_tags.clone(),
                    bucketed: false,
                    agg_kind: AggKind::Raw,
                });
                let out_tt = TableTy {
                    cols: out_cols,
                    row_tags: in_tt.row_tags.clone(),
                    order_tags: in_tt.order_tags.clone(),
                    grouped_by: None,
                    summarized: false,
                    distinct_by: None,
                };
                (
                    ExecExpr::Prim {
                        op: ExecPrimOp::StatsOutliers {
                            col,
                            method,
                            flag_col,
                            flag_tags,
                        },
                        args: vec![tex, thresh_ex],
                    },
                    LTy::new(Ty::Table(out_tt), tlty.tags),
                )
            }
            _ => {
                if let Some(&mod_idx) = self.resolved.module_index.get(ns) {
                    let rm = &self.resolved.modules[mod_idx];
                    let type_key = self.type_key(mod_idx, method);
                    if self.structs.contains_key(&type_key)
                        && (mod_idx == self.current_mod_idx
                            || crate::check::resolve::is_type_exposed(rm, method))
                    {
                        return self
                            .check_struct_call(&type_key, method, args, env, pc, scope, ret_ctx);
                    }
                    if let Some((enum_name, vidx)) = self.ctor_to_enum.get(&type_key).cloned() {
                        let enum_short = enum_name
                            .rsplit_once('$')
                            .map_or(enum_name.as_str(), |(_, short)| short);
                        if mod_idx == self.current_mod_idx
                            || crate::check::resolve::is_type_ctors_exposed(rm, enum_short)
                        {
                            return self.check_enum_ctor(
                                (enum_name, vidx),
                                args,
                                env,
                                pc,
                                scope,
                                ret_ctx,
                            );
                        }
                    }
                    if mod_idx != self.current_mod_idx
                        && !crate::check::resolve::is_value_exposed(rm, method)
                    {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::ResolveError,
                                format!(
                                    "function `{method}` is not exposed by module `{}`",
                                    rm.full_name
                                ),
                            )
                            .with_span(span),
                        );
                        return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                    }
                    if let Some(sig) = self.namespace_function(mod_idx, method) {
                        return self
                            .check_named_call(sig, None, args, span, env, pc, scope, ret_ctx);
                    }
                }
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::ResolveError,
                        format!("unknown static call `{ns}.{method}`"),
                    )
                    .with_span(span),
                );
                (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit))
            }
        }
    }

    fn collection_prim(
        &mut self,
        op: ExtPrimOp,
        args: Vec<ExecExpr>,
        ltys: &[LTy],
        pc: &TagSet,
        span: Span,
    ) -> (ExecExpr, LTy) {
        match check_ext_prim_op_map_list(pc, &op, ltys, |lty| self.whole_value_tags(lty)) {
            Ok(out) => (
                ExecExpr::Prim {
                    op: ExecPrimOp::Core(PrimOp::Ext(Box::new(op))),
                    args,
                },
                out,
            ),
            Err(_) => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!("invalid argument types for {op:?}"),
                    )
                    .with_span(span),
                );
                (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit))
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "collection methods share the expression checker context"
    )]
    fn check_collection_method(
        &mut self,
        op: ExtPrimOp,
        arity: usize,
        mut rex: ExecExpr,
        mut rlty: LTy,
        args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        if args.len() != arity || args.iter().any(|a| !matches!(a, CallArg::Positional(_))) {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!("{op:?} expects {arity} positional arguments after the receiver"),
                )
                .with_span(span),
            );
            return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
        }
        let mut lowered = Vec::with_capacity(arity + 1);
        let mut ltys = Vec::with_capacity(arity + 1);
        let empty_map = matches!(&rlty.ty, Ty::Map { val, .. } if is_unresolved_empty(&val.ty));
        for (idx, arg) in args.iter().enumerate() {
            let CallArg::Positional(expr) = arg else {
                unreachable!("checked positional arguments")
            };
            let hint = match (&op, &rlty.ty, idx) {
                (ExtPrimOp::ListSlice, _, _) => Some(&Ty::Int),
                (
                    ExtPrimOp::MapHas | ExtPrimOp::MapInsert | ExtPrimOp::MapRemove,
                    Ty::Map { key, .. },
                    0,
                ) if !empty_map || op != ExtPrimOp::MapInsert => Some(&key.ty),
                (ExtPrimOp::MapInsert, Ty::Map { val, .. }, 1) if !empty_map => Some(&val.ty),
                (ExtPrimOp::MapMerge, Ty::Map { .. }, 0) if !empty_map => Some(&rlty.ty),
                _ => None,
            };
            let (arg_ex, arg_lty) = self.check_expr(expr, env, hint, pc, scope, ret_ctx);
            lowered.push(arg_ex);
            ltys.push(arg_lty);
        }
        if empty_map
            && let ExecExpr::Prim {
                op: ExecPrimOp::Core(PrimOp::MapLit { key_lty, val_lty }),
                args,
            } = &mut rex
            && args.is_empty()
        {
            match (op.clone(), ltys.as_slice()) {
                (ExtPrimOp::MapInsert, [key, val]) => {
                    *key_lty = key.clone();
                    *val_lty = val.clone();
                }
                (
                    ExtPrimOp::MapMerge,
                    [
                        LTy {
                            ty: Ty::Map { key, val },
                            ..
                        },
                    ],
                ) if !is_unresolved_empty(&val.ty) => {
                    *key_lty = key.as_ref().clone();
                    *val_lty = val.as_ref().clone();
                }
                _ => {}
            }
            rlty.ty = Ty::Map {
                key: Box::new(key_lty.clone()),
                val: Box::new(val_lty.clone()),
            };
        }
        lowered.insert(0, rex);
        ltys.insert(0, rlty);
        self.collection_prim(op, lowered, &ltys, pc, span)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "method call handles capabilities, tables, scalars, lists, and privacy sink checks"
    )]
    fn check_method_call_on_val(
        &mut self,
        rex: ExecExpr,
        rlty: LTy,
        member: &ast::SpannedName,
        args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        if rlty.ty == Ty::Clock {
            let now = ExecExpr::Host {
                op: ExecHostOp::Core(HostOp::ClockNow),
                args: vec![rex],
            };
            let tags = rlty.tags.union(pc);
            match member.name.as_str() {
                "now" if args.is_empty() => return (now, LTy::new(Ty::Timestamp, tags)),
                "today" => {
                    let (tz, tz_lty) = if args.is_empty() {
                        (
                            ExecExpr::Lit(Literal::Text("UTC".to_string())),
                            LTy::public(Ty::Text),
                        )
                    } else if let Some(tz) = extract_one_arg(args, "tz") {
                        let (expr, ty) =
                            self.check_expr(tz, env, Some(&Ty::Text), pc, scope, ret_ctx);
                        if ty.ty != Ty::Text {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    "`clock.today` expects a Text timezone",
                                )
                                .with_span(tz.span),
                            );
                        }
                        (expr, ty)
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`clock.today` accepts one `tz:` argument",
                            )
                            .with_span(span),
                        );
                        return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                    };
                    return (
                        ExecExpr::Prim {
                            op: ExecPrimOp::DateInTz,
                            args: vec![now, tz],
                        },
                        LTy::new(Ty::Date, tags.union(&tz_lty.tags)),
                    );
                }
                _ => {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "Clock supports `now()` and `today(tz:)`",
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                }
            }
        }
        if let Some((op, arity)) = collection_method(&rlty.ty, &member.name) {
            return self.check_collection_method(
                op, arity, rex, rlty, args, span, env, pc, scope, ret_ctx,
            );
        }
        if let Some(op) = scalar_stdlib_method(&rlty.ty, &member.name) {
            return self.check_scalar_stdlib_call(
                op,
                Some((rex, rlty)),
                &member.name,
                args,
                span,
                env,
                pc,
                scope,
                ret_ctx,
            );
        }
        // Capability methods: Console, ReadFiles, WriteFiles, ReadDB, WriteTable, HttpsAllow.
        match (&rlty.ty, member.name.as_str()) {
            (Ty::Declassify(allows), "approve") => {
                let mut value_expr: Option<&Expr> = None;
                let mut reason_expr: Option<&Expr> = None;
                for arg in args {
                    match arg {
                        CallArg::Positional(e) => {
                            if value_expr.is_some() {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "`declassify.approve` accepts exactly one positional value argument",
                                    )
                                    .with_span(e.span),
                                );
                            } else {
                                value_expr = Some(e);
                            }
                        }
                        CallArg::Named { name, value, .. } if name.name == "reason" => {
                            if reason_expr.is_some() {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "duplicate `reason:` argument in `declassify.approve`",
                                    )
                                    .with_span(name.span),
                                );
                            } else {
                                reason_expr = Some(value);
                            }
                        }
                        CallArg::Named { name, .. } => {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!(
                                        "unknown argument `{}:` in `declassify.approve` (expected `reason:`)",
                                        name.name
                                    ),
                                )
                                .with_span(name.span),
                            );
                        }
                    }
                }
                let Some(value_e) = value_expr else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`declassify.approve` requires a positional value argument",
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let Some(reason_e) = reason_expr else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`declassify.approve` requires a `reason:` text argument",
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let (val_ex, val_lty) = self.check_expr(value_e, env, None, pc, scope, ret_ctx);
                let (reason_ex, reason_lty) =
                    self.check_expr(reason_e, env, Some(&Ty::Text), pc, scope, ret_ctx);
                if reason_lty.ty != Ty::Text {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!(
                                "`declassify.approve(reason: ...)` requires `Text`, found `{:?}`",
                                reason_lty.ty
                            ),
                        )
                        .with_span(reason_e.span),
                    );
                }
                if let ExprKind::Text { value, .. } = &reason_e.kind
                    && value.trim().is_empty()
                {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`declassify.approve` requires a non-empty reason string",
                        )
                        .with_span(reason_e.span),
                    );
                }
                if !reason_lty.effective_tags().is_empty() {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::PrivacyError,
                            "`declassify.approve` audit reason must be public",
                        )
                        .with_span(reason_e.span),
                    );
                }

                let out_lty = LTy::new(
                    strip_tags_from_ty(&val_lty.ty, allows),
                    val_lty.tags.diff(allows),
                );
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::Core(HostOp::DeclassifyApprove(allows.clone())),
                        args: vec![rex, val_ex, reason_ex],
                    },
                    out_lty,
                );
            }
            (
                Ty::Console(allows),
                "print" | "error" | "print_table" | "print_chart" | "print_profile",
            ) => {
                let Some(CallArg::Positional(arg0)) = args.first() else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`console.{}` requires 1 argument", member.name),
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let (aex, alty) = self.check_expr(arg0, env, None, pc, scope, ret_ctx);
                let eff_tags = self.whole_value_tags(&alty).union(pc);
                if !eff_tags.is_subset(allows) {
                    if member.name == "print_table"
                        && let Ty::Table(table) = &alty.ty
                        && table.summarized
                        && let Some(tooling) = self.tooling.as_mut()
                        && tooling.collect_plans
                        && tooling.file == arg0.span.file
                    {
                        let floor = self
                            .resolved
                            .policy
                            .as_ref()
                            .and_then(|policy| policy.min_group_size.to_u64())
                            .unwrap_or(5)
                            .max(5);
                        tooling.suppression_fixes.insert(arg0.span, floor);
                    }
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::PrivacyError,
                            format!(
                                "cannot output sensitive value tagged {:?} to `Console` (allows {:?})",
                                eff_tags.elems(),
                                allows.elems()
                            ),
                        )
                        .with_primary(arg0.span, "sensitive data flows into unauthorized `Console` sink")
                        .with_hint("use `redact`, `pseudonymize`, or `suppress_small_groups` before printing"),
                    );
                }
                if member.name == "print_table"
                    && !matches!(alty.ty, Ty::Table(_) | Ty::DynamicTable(_))
                {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`console.print_table` requires a table argument",
                        )
                        .with_span(arg0.span),
                    );
                }
                let hop = match member.name.as_str() {
                    "print" => ExecHostOp::Core(HostOp::ConsolePrint),
                    "error" => ExecHostOp::Core(HostOp::ConsoleError),
                    "print_table" if matches!(alty.ty, Ty::DynamicTable(_)) => {
                        ExecHostOp::ConsolePrintDynamicTable
                    }
                    "print_table" => ExecHostOp::Core(HostOp::ConsolePrintTable),
                    "print_chart" => ExecHostOp::ConsolePrintChart,
                    _ => ExecHostOp::ConsolePrintProfile,
                };
                return (
                    ExecExpr::Host {
                        op: hop,
                        args: vec![rex, aex],
                    },
                    LTy::public(Ty::Unit),
                );
            }
            (Ty::ReadFiles, "open_sqlite") => {
                if self
                    .schema_lock
                    .is_some_and(SchemaLockFile::has_sensitive_columns)
                {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::PrivacyError,
                            "`files.open_sqlite` cannot identify a database in a sensitive `schema.lock`; use a named `ReadDB` binding",
                        )
                        .with_span(span),
                    );
                }
                let Some(CallArg::Positional(path_e)) = args.first() else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`files.open_sqlite` requires a file path argument",
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let (pex, plty) = self.check_expr(path_e, env, Some(&Ty::Text), pc, scope, ret_ctx);
                self.reject_untrusted_input(
                    &plty.effective_tags().union(pc),
                    "file paths",
                    path_e.span,
                );
                if plty.ty != Ty::Text {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!(
                                "`files.open_sqlite` path must be `Text`, found `{:?}`",
                                plty.ty
                            ),
                        )
                        .with_span(path_e.span),
                    );
                }
                let path_tags = plty.tags.union(pc);
                if !path_tags.is_empty() {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::PrivacyError,
                            format!(
                                "`files.open_sqlite` path cannot depend on sensitive tags [{}]",
                                path_tags.elems().join(", ")
                            ),
                        )
                        .with_span(path_e.span),
                    );
                }
                if let Expr {
                    kind: ExprKind::Text { value, .. },
                    ..
                } = path_e
                    && !crate::core::check::is_plain_sqlite_path(value)
                {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::CapabilityError,
                            format!(
                                "`files.open_sqlite` path `{value}` must be a plain workspace-relative path without URI schemes or `..` traversal"
                            ),
                        )
                        .with_span(path_e.span),
                    );
                }
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::OpenSqlite,
                        args: vec![rex, pex],
                    },
                    LTy::public(Ty::ReadDB("SqliteFile".to_string())),
                );
            }
            (Ty::ReadFiles, "read_csv" | "read_jsonl" | "read_xlsx") => {
                let Some(CallArg::Positional(path_e)) = args.first() else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`files.{}` requires a path argument", member.name),
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let (pex, plty) = self.check_expr(path_e, env, Some(&Ty::Text), pc, scope, ret_ctx);
                self.reject_untrusted_input(
                    &plty.effective_tags().union(pc),
                    "file paths",
                    path_e.span,
                );
                let Some(schema_name) = named_cap_arg(args, "as") else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::SchemaError,
                            format!("`files.{}` requires `as: SchemaName`", member.name),
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let Some(cs) = self.visible_schema(&schema_name, span) else {
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let schema_name = cs.decl.name.clone();
                let mut error_on_bad_rows = false;
                let mut coerce_integral_floats = false;
                let mut seen_as = false;
                let mut seen_bad_mode = false;
                let mut seen_coerce = false;
                let mut seen_sheet = false;
                let mut seen_verified = false;
                let mut require_verified = false;
                for arg in args.iter().skip(1) {
                    match arg {
                        CallArg::Positional(e) => {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!(
                                        "unexpected positional argument in `files.{}`",
                                        member.name
                                    ),
                                )
                                .with_span(e.span),
                            );
                        }
                        CallArg::Named { name, .. } if name.name == "as" => {
                            if seen_as {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        format!(
                                            "duplicate `as:` argument in `files.{}`",
                                            member.name
                                        ),
                                    )
                                    .with_span(name.span),
                                );
                            }
                            seen_as = true;
                        }
                        CallArg::Named { name, .. }
                            if member.name == "read_xlsx" && name.name == "sheet" =>
                        {
                            if seen_sheet {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "duplicate `sheet:` argument in `files.read_xlsx`",
                                    )
                                    .with_span(name.span),
                                );
                            }
                            seen_sheet = true;
                        }
                        CallArg::Named { name, value, .. }
                            if member.name == "read_csv" && name.name == "on_bad_rows" =>
                        {
                            if seen_bad_mode {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "duplicate `on_bad_rows:` argument in `files.read_csv`",
                                    )
                                    .with_span(name.span),
                                );
                            }
                            seen_bad_mode = true;
                            match &value.kind {
                                ExprKind::Atom(a) if a == "quarantine" => error_on_bad_rows = false,
                                ExprKind::Atom(a) if a == "error" => error_on_bad_rows = true,
                                _ => {
                                    self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::TypeError,
                                            "`files.read_csv` `on_bad_rows:` must be `:quarantine` or `:error`",
                                        )
                                        .with_span(value.span),
                                    );
                                }
                            }
                        }
                        CallArg::Named { name, value, .. }
                            if member.name == "read_csv" && name.name == "require_verified" =>
                        {
                            if seen_verified {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "duplicate `require_verified:` argument",
                                    )
                                    .with_span(name.span),
                                );
                            }
                            seen_verified = true;
                            if let ExprKind::Bool(b) = value.kind {
                                require_verified = b;
                            } else {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "`require_verified:` must be a boolean literal (`true` or `false`)",
                                    )
                                    .with_span(value.span),
                                );
                            }
                        }
                        CallArg::Named { name, value, .. }
                            if member.name == "read_csv"
                                && name.name == "coerce_integral_floats" =>
                        {
                            if seen_coerce {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "duplicate `coerce_integral_floats:` argument in `files.read_csv`",
                                    )
                                    .with_span(name.span),
                                );
                            }
                            seen_coerce = true;
                            if let ExprKind::Bool(b) = &value.kind {
                                coerce_integral_floats = *b;
                            } else {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "`files.read_csv` `coerce_integral_floats:` must be a `Bool` literal (`true` or `false`)",
                                    )
                                    .with_span(value.span),
                                );
                            }
                        }
                        CallArg::Named { name, .. }
                            if name.name == "on_bad_rows"
                                || name.name == "coerce_integral_floats" =>
                        {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!(
                                        "`files.{}` does not support `{}:`",
                                        member.name, name.name
                                    ),
                                )
                                .with_span(name.span),
                            );
                        }
                        CallArg::Named { name, .. } => {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!(
                                        "unknown argument `{}:` in `files.{}`",
                                        name.name, member.name
                                    ),
                                )
                                .with_span(name.span),
                            );
                        }
                    }
                }
                let ok_ty = if error_on_bad_rows {
                    Ty::Table(cs.decl.schema)
                } else {
                    let bad_tt = quarantine_bad_row_table_ty(&cs.decl.schema);
                    Ty::Tuple(vec![
                        LTy::public(Ty::Table(cs.decl.schema)),
                        LTy::public(Ty::Table(bad_tt)),
                    ])
                };
                let res_ty = Ty::Result {
                    ok_ty: Box::new(ok_ty),
                    err_ty: Box::new(Ty::Text),
                };
                let mut call_args = vec![rex, pex];
                let mut out_tags = plty.tags;
                let hop = match member.name.as_str() {
                    "read_csv" => {
                        if !error_on_bad_rows && !coerce_integral_floats && !require_verified {
                            ExecHostOp::Core(HostOp::ReadCsv(schema_name))
                        } else {
                            ExecHostOp::ReadCsvEx {
                                schema: schema_name,
                                error_on_bad_rows,
                                coerce_integral_floats,
                                require_verified,
                            }
                        }
                    }
                    "read_jsonl" => ExecHostOp::ReadJsonl(schema_name),
                    _ => {
                        let sheet = match named_expr_arg(args, "sheet") {
                            Some(Expr {
                                kind: ExprKind::Text { value, .. },
                                ..
                            }) => Some(value.clone()),
                            Some(sheet_e) => {
                                let (sex, slty) = self.check_expr(
                                    sheet_e,
                                    env,
                                    Some(&Ty::Text),
                                    pc,
                                    scope,
                                    ret_ctx,
                                );
                                self.reject_untrusted_input(
                                    &slty.effective_tags().union(pc),
                                    "sheet names",
                                    sheet_e.span,
                                );
                                out_tags = out_tags.union(&slty.tags);
                                call_args.push(sex);
                                None
                            }
                            None => None,
                        };
                        ExecHostOp::ReadXlsx {
                            schema: schema_name,
                            sheet,
                        }
                    }
                };
                return (
                    ExecExpr::Host {
                        op: hop,
                        args: call_args,
                    },
                    LTy::new(res_ty, out_tags),
                );
            }
            (Ty::ReadFiles, "read_parquet" | "read_arrow") => {
                let Some(CallArg::Positional(path_e)) = args.first() else {
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let (pex, plty) = self.check_expr(path_e, env, Some(&Ty::Text), pc, scope, ret_ctx);
                self.reject_untrusted_input(
                    &plty.effective_tags().union(pc),
                    "file paths",
                    path_e.span,
                );
                let Some(schema_name) = named_cap_arg(args, "as") else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::SchemaError,
                            format!("`{}` requires `as: SchemaName`", member.name),
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let Some(cs) = self.visible_schema(&schema_name, span) else {
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let schema_name = cs.decl.name.clone();
                let mut require_verified = false;
                for extra in args.iter().skip(1) {
                    if let CallArg::Named { name, value, .. } = extra
                        && name.name == "require_verified"
                    {
                        if let ExprKind::Bool(b) = value.kind {
                            require_verified = b;
                        } else {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    "`require_verified:` must be a boolean literal (`true` or `false`)",
                                )
                                .with_span(value.span),
                            );
                        }
                    }
                }
                let res_ty = Ty::Result {
                    ok_ty: Box::new(Ty::Table(cs.decl.schema.clone())),
                    err_ty: Box::new(Ty::Text),
                };
                let hop = if member.name == "read_arrow" {
                    if require_verified {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`read_arrow` does not accept `require_verified: true`",
                            )
                            .with_span(span),
                        );
                    }
                    ExecHostOp::ReadArrow {
                        schema: schema_name,
                        table: cs.decl.schema,
                    }
                } else if require_verified {
                    ExecHostOp::ReadParquetVerified(schema_name)
                } else {
                    ExecHostOp::ReadParquet {
                        schema: schema_name,
                        table: cs.decl.schema,
                    }
                };
                return (
                    ExecExpr::Host {
                        op: hop,
                        args: vec![rex, pex],
                    },
                    LTy::new(res_ty, plty.tags),
                );
            }
            (
                Ty::WriteFiles { root, allows },
                "write_html" | "write_markdown" | "write_svg" | "write_parquet" | "write_arrow"
                | "write_private" | "write_xlsx" | "write_csv" | "write_jsonl" | "write_text"
                | "write_file",
            ) => {
                let Some(CallArg::Positional(path_e)) = args.first() else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`out.{}` requires a relative path", member.name),
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                if let ExprKind::Text { value: p, .. } = &path_e.kind
                    && !crate::core::check::is_safe_relative_path(p)
                {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::CapabilityError,
                            format!("unsafe export path `{p}` escapes `WriteFiles(\"{root}\")` confinement"),
                        )
                        .with_span(path_e.span),
                    );
                }
                let (pex, plty) = self.check_expr(path_e, env, Some(&Ty::Text), pc, scope, ret_ctx);
                self.reject_untrusted_input(
                    &plty.effective_tags().union(pc),
                    "file paths",
                    path_e.span,
                );

                let mut payload_expr: Option<&Expr> = None;
                let mut is_xlsx_sheets_arg = false;
                let mut arrow_format = false;
                let mut private_expr: Option<&Expr> = None;
                let mut sanitize_expr: Option<&Expr> = None;
                for extra in args.iter().skip(1) {
                    match extra {
                        CallArg::Positional(e) => {
                            if payload_expr.is_none() {
                                payload_expr = Some(e);
                            } else {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        format!(
                                            "unexpected extra positional argument in `out.{}`",
                                            member.name
                                        ),
                                    )
                                    .with_span(e.span),
                                );
                            }
                        }
                        CallArg::Named { name, value, .. } => match name.name.as_str() {
                            "format" if member.name == "write_private" => {
                                if !arrow_format
                                    && matches!(&value.kind, ExprKind::Atom(name) if name == "arrow")
                                {
                                    arrow_format = true;
                                } else {
                                    self.diags.push(Diagnostic::error(
                                        DiagCode::TypeError,
                                        "`out.write_private` requires one `format: :arrow` argument",
                                    ).with_span(value.span));
                                }
                            }
                            "private" if member.name == "write_private" => {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "`out.write_private` always writes a private file",
                                    )
                                    .with_span(value.span),
                                );
                            }
                            "sheets" if member.name == "write_xlsx" => {
                                if payload_expr.is_some() {
                                    self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::TypeError,
                                            "duplicate payload/`sheets:` argument in `out.write_xlsx`",
                                        )
                                        .with_span(name.span),
                                    );
                                } else {
                                    payload_expr = Some(value);
                                    is_xlsx_sheets_arg = true;
                                }
                            }
                            "private" => {
                                if private_expr.is_some() {
                                    self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::TypeError,
                                            format!(
                                                "duplicate `private:` argument in `out.{}`",
                                                member.name
                                            ),
                                        )
                                        .with_span(name.span),
                                    );
                                } else {
                                    private_expr = Some(value);
                                }
                            }
                            "sanitize_formulas" if member.name == "write_csv" => {
                                if sanitize_expr.is_some() {
                                    self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::TypeError,
                                            "duplicate `sanitize_formulas:` argument in `out.write_csv`",
                                        )
                                        .with_span(name.span),
                                    );
                                } else {
                                    sanitize_expr = Some(value);
                                }
                            }
                            "sanitize_formulas" => {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        format!("`sanitize_formulas:` is only valid on `out.write_csv`, not `out.{}`", member.name),
                                    )
                                    .with_span(name.span),
                                );
                            }
                            other => {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        format!(
                                            "unknown argument `{other}:` in `out.{}`",
                                            member.name
                                        ),
                                    )
                                    .with_span(name.span),
                                );
                            }
                        },
                    }
                }

                let is_arrow = matches!(member.name.as_str(), "write_arrow" | "write_private");
                if member.name == "write_private" && !arrow_format {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`out.write_private` requires `format: :arrow`",
                        )
                        .with_span(span),
                    );
                }
                let (pay_ex, pay_tags) = if let Some(pe) = payload_expr {
                    if is_xlsx_sheets_arg && let ExprKind::Map(entries) = &pe.kind {
                        if entries.is_empty() {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    "`out.write_xlsx` `sheets:` map cannot be empty",
                                )
                                .with_span(pe.span),
                            );
                        }
                        let mut kv_args = Vec::with_capacity(entries.len() * 2);
                        let mut sheet_tags = TagSet::empty();
                        for (k, v) in entries {
                            let (kex, klty) = match &k.kind {
                                ExprKind::Ident(s) | ExprKind::CapName(s) => (
                                    ExecExpr::Lit(Literal::Text(s.clone())),
                                    LTy::public(Ty::Text),
                                ),
                                _ => self.check_expr(k, env, Some(&Ty::Text), pc, scope, ret_ctx),
                            };
                            if klty.ty != Ty::Text {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        format!(
                                            "`out.write_xlsx` sheet names must be `Text`, found `{:?}`",
                                            klty.ty
                                        ),
                                    )
                                    .with_span(k.span),
                                );
                            }
                            self.reject_untrusted_input(
                                &klty.effective_tags().union(pc),
                                "sheet names",
                                k.span,
                            );
                            sheet_tags = sheet_tags.union(&self.whole_value_tags(&klty));
                            let (mut vex, vlty) = self.check_expr(v, env, None, pc, scope, ret_ctx);
                            if let Ty::Table(ref tt) = vlty.ty {
                                vex = ExecExpr::Prim {
                                    op: ExecPrimOp::TableCoerce(tt.clone()),
                                    args: vec![vex],
                                };
                            } else {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        format!(
                                            "`out.write_xlsx` `sheets:` values must be `Table`s, found `{:?}`",
                                            vlty.ty
                                        ),
                                    )
                                    .with_span(v.span),
                                );
                            }
                            sheet_tags = sheet_tags.union(&self.whole_value_tags(&vlty));
                            kv_args.push(kex);
                            kv_args.push(vex);
                        }
                        (
                            ExecExpr::Prim {
                                op: ExecPrimOp::Core(PrimOp::MapLit {
                                    key_lty: LTy::public(Ty::Text),
                                    val_lty: LTy::public(Ty::DynamicTable(TagSet::empty())),
                                }),
                                args: kv_args,
                            },
                            sheet_tags,
                        )
                    } else {
                        let (ex, lty) = self.check_expr(pe, env, None, pc, scope, ret_ctx);
                        if member.name == "write_markdown" && !matches!(lty.ty, Ty::Report(_)) {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    "`out.write_markdown` requires a `Report` payload",
                                )
                                .with_span(pe.span),
                            );
                        } else if member.name == "write_svg" && !matches!(lty.ty, Ty::Chart(_)) {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    "`out.write_svg` requires a `Chart` payload",
                                )
                                .with_span(pe.span),
                            );
                        } else if matches!(member.name.as_str(), "write_text" | "write_file")
                            && lty.ty != Ty::Text
                        {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!("`out.{}` requires a `Text` payload", member.name),
                                )
                                .with_span(pe.span),
                            );
                        } else if member.name == "write_xlsx"
                            && if is_xlsx_sheets_arg {
                                !matches!(&lty.ty, Ty::Map { key, val }
                                    if key.ty == Ty::Text && matches!(val.ty, Ty::Table(_)))
                            } else {
                                !matches!(lty.ty, Ty::Table(_))
                            }
                        {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    "`out.write_xlsx` requires a `Table` or `sheets:` with a `Map(Text, Table)`",
                                )
                                .with_span(pe.span),
                            );
                        }
                        if is_arrow && !matches!(lty.ty, Ty::Table(_)) {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!("`out.{}` requires a Table payload", member.name),
                                )
                                .with_span(pe.span),
                            );
                        }
                        if member.name == "write_csv"
                            && let Ty::Table(table) = &lty.ty
                        {
                            self.reject_untrusted_csv(
                                table,
                                &lty.tags,
                                sanitize_expr
                                    .is_some_and(|expr| matches!(expr.kind, ExprKind::Bool(true))),
                                pe.span,
                            );
                        }
                        if member.name == "write_xlsx"
                            && let Ty::Map { key, .. } = &lty.ty
                        {
                            self.reject_untrusted_input(
                                &key.effective_tags().union(&lty.tags).union(pc),
                                "sheet names",
                                pe.span,
                            );
                        }
                        let tags = self.whole_value_tags(&lty);
                        let coerced = if (member.name == "write_parquet" || is_arrow)
                            && let Ty::Table(ref tt) = lty.ty
                        {
                            let raw_tt = TableTy {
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
                            };
                            ExecExpr::Prim {
                                op: ExecPrimOp::TableCoerce(raw_tt),
                                args: vec![ex],
                            }
                        } else {
                            ex
                        };
                        (coerced, tags)
                    }
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`out.{}` requires a payload argument", member.name),
                        )
                        .with_span(span),
                    );
                    (ExecExpr::Lit(Literal::Unit), TagSet::empty())
                };

                let mut ctx_tags = self.whole_value_tags(&plty).union(&rlty.tags).union(pc);
                let mut total_tags = pay_tags.union(&ctx_tags);
                let has_explicit_private = private_expr.is_some();
                let priv_ex = if let Some(pe) = private_expr {
                    let (ex, lty) = self.check_expr(pe, env, Some(&Ty::Bool), pc, scope, ret_ctx);
                    if lty.ty != Ty::Bool {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!(
                                    "`private:` in `out.{}` must be `Bool`, found `{:?}`",
                                    member.name, lty.ty
                                ),
                            )
                            .with_span(pe.span),
                        );
                    }
                    let pt = lty.effective_tags();
                    ctx_tags = ctx_tags.union(&pt);
                    total_tags = total_tags.union(&pt);
                    ex
                } else {
                    ExecExpr::Lit(Literal::Bool(false))
                };
                let san_ex = if let Some(se) = sanitize_expr {
                    let (ex, lty) = self.check_expr(se, env, Some(&Ty::Bool), pc, scope, ret_ctx);
                    if lty.ty != Ty::Bool {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!(
                                    "`sanitize_formulas:` in `out.write_csv` must be `Bool`, found `{:?}`",
                                    lty.ty
                                ),
                            )
                            .with_span(se.span),
                        );
                    }
                    let st = lty.effective_tags();
                    ctx_tags = ctx_tags.union(&st);
                    total_tags = total_tags.union(&st);
                    ex
                } else {
                    ExecExpr::Lit(Literal::Bool(false))
                };

                if !total_tags.is_subset(allows) {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::PrivacyError,
                            format!(
                                "cannot write sensitive data tagged {:?} to `WriteFiles(\"{root}\", allows: {:?})`",
                                total_tags.elems(),
                                allows.elems()
                            ),
                        )
                        .with_span(span),
                    );
                }
                let (hop, op_args) = match member.name.as_str() {
                    "write_csv" => (
                        ExecHostOp::WriteCsv,
                        vec![rex, pex, pay_ex, priv_ex, san_ex],
                    ),
                    "write_jsonl" => (ExecHostOp::WriteJsonl, vec![rex, pex, pay_ex, priv_ex]),
                    "write_markdown" => (
                        ExecHostOp::WriteReportMarkdown,
                        vec![rex, pex, pay_ex, priv_ex],
                    ),
                    "write_svg" => (ExecHostOp::WriteChartSvg, vec![rex, pex, pay_ex, priv_ex]),
                    other => {
                        let core_op = match other {
                            "write_html" => HostOp::WriteReportHtml,
                            "write_parquet" => HostOp::WriteParquet,
                            "write_arrow" | "write_private" => HostOp::WriteArrow,
                            "write_xlsx" => HostOp::WriteXlsx,
                            _ => HostOp::WriteFile,
                        };
                        if member.name == "write_private" {
                            (
                                ExecHostOp::WritePrivate { inner: core_op },
                                vec![rex, pex, pay_ex, ExecExpr::Lit(Literal::Bool(true))],
                            )
                        } else if has_explicit_private || is_xlsx_sheets_arg {
                            (
                                ExecHostOp::WritePrivate { inner: core_op },
                                vec![rex, pex, pay_ex, priv_ex],
                            )
                        } else {
                            (ExecHostOp::Core(core_op), vec![rex, pex, pay_ex])
                        }
                    }
                };
                let res_ty = Ty::Result {
                    ok_ty: Box::new(Ty::Unit),
                    err_ty: Box::new(Ty::Text),
                };
                return (
                    ExecExpr::Host {
                        op: hop,
                        args: op_args,
                    },
                    LTy::new(res_ty, ctx_tags),
                );
            }
            (Ty::ReadDB(db), "table") => {
                let Some(sname) = args.first().and_then(|arg| match arg {
                    CallArg::Positional(expr) => extract_cap_path(expr),
                    CallArg::Named { .. } => None,
                }) else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::SchemaError,
                            "`db.table` requires a schema name",
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let mut from_table: Option<String> = None;
                for extra in args.iter().skip(1) {
                    match extra {
                        CallArg::Named { name, value, .. } if name.name == "from" => {
                            if from_table.is_some() {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        "duplicate `from:` argument in `db.table(...)`",
                                    )
                                    .with_span(name.span),
                                );
                                continue;
                            }
                            match &value.kind {
                                ExprKind::Text { value: raw, .. } if !raw.trim().is_empty() => {
                                    from_table = Some(raw.clone());
                                }
                                _ => {
                                    self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::SchemaError,
                                            "`db.table(..., from: \"...\")` requires a non-empty string literal table reference",
                                        )
                                        .with_span(value.span),
                                    );
                                }
                            }
                        }
                        CallArg::Named { name, .. } => {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!(
                                        "unknown named argument `{}` in `db.table(...)` (expected `from:`)",
                                        name.name
                                    ),
                                )
                                .with_span(name.span),
                            );
                        }
                        CallArg::Positional(e) => {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    "`db.table(Schema, from: \"...\")` accepts only one positional schema argument",
                                )
                                .with_span(e.span),
                            );
                        }
                    }
                }
                let Some(cs) = self.visible_schema(&sname, span) else {
                    return (
                        ExecExpr::TableLit {
                            schema: TableTy::default(),
                            rows: Vec::new(),
                        },
                        LTy::public(Ty::Table(TableTy::default())),
                    );
                };
                let declared_name = sname.rsplit('.').next().unwrap_or(&sname);
                let lookup_name = from_table.as_deref().unwrap_or(declared_name);
                let mut resolved_table_name = lookup_name.to_string();
                let keys = cs.decl.keys;
                if let Some(locked_db) = self.schema_lock.and_then(|l| l.find_db(db)) {
                    match locked_db.resolve_table(lookup_name) {
                        Ok(locked_tbl) => {
                            resolved_table_name = locked_tbl.name.clone();
                            for col in &cs.decl.schema.cols {
                                let Some(locked_col) = locked_tbl.find_col(&col.name) else {
                                    self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::SchemaError,
                                            format!(
                                                "column `{}.{}` declared in schema `{sname}` is missing from schema.lock for db `{db}`",
                                                locked_tbl.name, col.name
                                            ),
                                        )
                                        .with_span(span),
                                    );
                                    continue;
                                };
                                let locked_ty = locked_col.effective_scalar_ty();
                                if !crate::db::schema_lock::read_lock_ty_compatible(
                                    &locked_ty, &col.ty,
                                ) {
                                    self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::SchemaError,
                                            format!(
                                                "column `{}.{}` type drift: schema.lock has `{locked_ty:?}`, schema `{sname}` declares `{:?}`",
                                                locked_tbl.name, col.name, col.ty
                                            ),
                                        )
                                        .with_span(span),
                                    );
                                }
                                if !locked_col.tags.is_subset(&col.tags) {
                                    let missing = locked_col.tags.diff(&col.tags);
                                    self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::PrivacyError,
                                            format!(
                                                "column `{}.{}` requires sensitivity tags {:?} from schema.lock, but schema `{sname}` omits {:?}",
                                                locked_tbl.name,
                                                col.name,
                                                locked_col.tags.elems(),
                                                missing.elems()
                                            ),
                                        )
                                        .with_span(span),
                                    );
                                }
                            }
                        }
                        Err(err) => {
                            self.diags.push(
                                Diagnostic::error(DiagCode::SchemaError, err.to_string())
                                    .with_span(span),
                            );
                        }
                    }
                }
                let ty = LTy::public(Ty::Table(cs.decl.schema.clone()));
                let table = ExecExpr::Rel(Box::new(ExecPlan::SourceDB {
                    cap: Box::new(rex),
                    table_name: resolved_table_name,
                    schema: cs.decl.schema,
                }));
                if keys.is_empty() {
                    return (table, ty);
                }
                let var = self.fresh("keyed_table");
                let body = self.require_keys(&var, &ty, keys, ExecExpr::Var(var.clone()));
                return (
                    ExecExpr::LetE {
                        name: var,
                        lty: ty.clone(),
                        bound: Box::new(table),
                        body: Box::new(body),
                    },
                    ty,
                );
            }
            (
                Ty::WriteTable {
                    db,
                    table_name,
                    allows,
                    ..
                },
                "upsert",
            ) => {
                let Some(CallArg::Positional(tbl_e)) = args.first() else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`WriteTable.upsert` requires a table argument",
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let (tex, tlty) = self.check_expr(tbl_e, env, None, pc, scope, ret_ctx);
                let eff_tags = tlty.effective_tags().union(pc);
                if !eff_tags.is_subset(allows) {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::PrivacyError,
                            format!(
                                "cannot upsert sensitive table tagged {:?} into `WriteTable({db}, \"{table_name}\", allows: {:?})`",
                                eff_tags.elems(),
                                allows.elems()
                            ),
                        )
                        .with_span(span),
                    );
                }
                let key_col = match named_dot_col(args, "key") {
                    Some(k) => k,
                    None => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`WriteTable.upsert` requires `key: .column`",
                            )
                            .with_span(span),
                        );
                        String::new()
                    }
                };
                match &tlty.ty {
                    Ty::Table(src_tt) => {
                        if !key_col.is_empty() && src_tt.find_col(&key_col).is_none() {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!(
                                        "upsert key column `.{key_col}` does not exist on input table"
                                    ),
                                )
                                .with_span(span),
                            );
                        }
                        if let Some(locked_db) = self.schema_lock.and_then(|l| l.find_db(db)) {
                            match locked_db.resolve_table(table_name) {
                                Ok(locked_tbl) => {
                                    if !key_col.is_empty()
                                        && locked_tbl.find_col(&key_col).is_none()
                                    {
                                        self.diags.push(
                                            Diagnostic::error(
                                                DiagCode::SchemaError,
                                                format!(
                                                    "upsert key column `{}.{key_col}` missing from schema.lock for db `{db}`",
                                                    locked_tbl.name
                                                ),
                                            )
                                            .with_span(span),
                                        );
                                    }
                                    for src_col in &src_tt.cols {
                                        let Some(dest_col) = locked_tbl.find_col(&src_col.name)
                                        else {
                                            self.diags.push(
                                                Diagnostic::error(
                                                    DiagCode::SchemaError,
                                                    format!(
                                                        "column `{}.{}` missing from destination table in schema.lock for db `{db}`",
                                                        locked_tbl.name, src_col.name
                                                    ),
                                                )
                                                .with_span(span),
                                            );
                                            continue;
                                        };
                                        let dest_ty = dest_col.effective_scalar_ty();
                                        if dest_ty != src_col.ty {
                                            self.diags.push(
                                                Diagnostic::error(
                                                    DiagCode::SchemaError,
                                                    format!(
                                                        "column `{}.{}` type drift on WriteTable.upsert: schema.lock has `{dest_ty:?}`, input table has `{:?}`",
                                                        locked_tbl.name, src_col.name, src_col.ty
                                                    ),
                                                )
                                                .with_span(span),
                                            );
                                        }
                                        if !src_col.tags.is_subset(&dest_col.tags) {
                                            let unauth = src_col.tags.diff(&dest_col.tags);
                                            self.diags.push(
                                                Diagnostic::error(
                                                    DiagCode::PrivacyError,
                                                    format!(
                                                        "cannot upsert column `{}` tagged {:?} into destination column `{}.{}` tagged {:?} in schema.lock (unauthorized tags: {:?})",
                                                        src_col.name,
                                                        src_col.tags.elems(),
                                                        locked_tbl.name,
                                                        dest_col.name,
                                                        dest_col.tags.elems(),
                                                        unauth.elems()
                                                    ),
                                                )
                                                .with_span(span),
                                            );
                                        }
                                        if !src_tt.row_tags.is_subset(&dest_col.tags) {
                                            let unauth = src_tt.row_tags.diff(&dest_col.tags);
                                            self.diags.push(
                                                Diagnostic::error(
                                                    DiagCode::PrivacyError,
                                                    format!(
                                                        "cannot upsert row-level tags {:?} into destination column `{}.{}` tagged {:?} in schema.lock (unauthorized tags: {:?})",
                                                        src_tt.row_tags.elems(),
                                                        locked_tbl.name,
                                                        dest_col.name,
                                                        dest_col.tags.elems(),
                                                        unauth.elems()
                                                    ),
                                                )
                                                .with_span(span),
                                            );
                                        }
                                    }
                                }
                                Err(err) => {
                                    self.diags.push(
                                        Diagnostic::error(DiagCode::SchemaError, err.to_string())
                                            .with_span(span),
                                    );
                                }
                            }
                        }
                    }
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`WriteTable.upsert` first argument must be a `Table(...)`",
                            )
                            .with_span(tbl_e.span),
                        );
                    }
                }
                let res_ty = Ty::Result {
                    ok_ty: Box::new(Ty::Data(TY_UPSERT_STATS.to_string())),
                    err_ty: Box::new(Ty::Text),
                };
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::WriteTableUpsert {
                            key_col,
                            allows: allows.clone(),
                        },
                        args: vec![rex, tex],
                    },
                    LTy::new(res_ty, rlty.tags.union(&tlty.tags).union(pc)),
                );
            }
            (Ty::RawReadDB(db), "raw_sql") => {
                let sql = match args.first() {
                    Some(CallArg::Positional(Expr {
                        kind: ExprKind::Text { value, .. },
                        ..
                    })) => value.clone(),
                    Some(CallArg::Positional(other)) => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::CapabilityError,
                                "`RawReadDB.raw_sql` requires a compile-time constant SQL string literal (no string interpolation or dynamic expressions; bind values via `params: [...]`)",
                            )
                            .with_span(other.span),
                    );
                        return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                    }
                    _ => {
                        self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`RawReadDB.raw_sql` requires a constant SQL string literal as its first argument",
                        )
                        .with_span(span),
                    );
                        return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                    }
                };
                let Some(schema_name) = named_cap_arg(args, "as") else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::SchemaError,
                            "`RawReadDB.raw_sql` requires `as: SchemaName`",
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let Some(cs) = self.visible_schema(&schema_name, span) else {
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let schema_name = cs.decl.name.clone();
                let mut param_tags = TagSet::empty();
                let params_ex = if let Some(pe) = named_expr_arg(args, "params") {
                    if let ExprKind::List(items) = &pe.kind {
                        let mut pexprs = Vec::with_capacity(items.len());
                        for item in items {
                            let (iex, ilty) = self.check_expr(item, env, None, pc, scope, ret_ctx);
                            if ilty.ty.to_scalar_ty().is_none() {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        format!(
                                            "`raw_sql` param must be a scalar or `Option` scalar, got `{:?}`",
                                            ilty.ty
                                        ),
                                    )
                                    .with_span(item.span),
                                );
                            }
                            param_tags = param_tags.union(&ilty.effective_tags());
                            pexprs.push(iex);
                        }
                        ExecExpr::Tuple(pexprs)
                    } else {
                        let (pex, plty) = self.check_expr(pe, env, None, pc, scope, ret_ctx);
                        let valid_list = match &plty.ty {
                            Ty::List(elem) => {
                                elem.ty.to_scalar_ty().is_some()
                                    || matches!(
                                        &elem.ty,
                                        Ty::Data(n) if n == TY_UNRESOLVED_LIST_ELEM
                                    )
                            }
                            _ => false,
                        };
                        if !valid_list {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    "`raw_sql` `params:` argument must be a list of scalar values",
                                )
                                .with_span(pe.span),
                            );
                        }
                        param_tags = param_tags.union(&plty.effective_tags());
                        pex
                    }
                } else {
                    ExecExpr::Tuple(Vec::new())
                };

                // SQL is opaque to the checker. Views and subqueries can make any
                // locked column affect any result column or the row count.
                let locked_query_tags = self.schema_lock.and_then(|l| l.find_db(db)).map_or_else(
                    TagSet::empty,
                    |locked| {
                        TagSet::union_list(
                            locked
                                .tables
                                .iter()
                                .flat_map(|t| t.cols.iter().map(|c| &c.tags)),
                        )
                    },
                );
                for col in &cs.decl.schema.cols {
                    let missing = locked_query_tags.diff(&col.tags);
                    if !missing.is_empty() {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::PrivacyError,
                                format!(
                                    "`RawReadDB.raw_sql` output column `{}` in `{schema_name}` requires `schema.lock` database tags [{}]",
                                    col.name,
                                    missing.elems().join(", ")
                                ),
                            )
                            .with_span(span),
                        );
                    }
                }
                let taint = param_tags.union(pc);
                let mut out_schema = cs.decl.schema;
                out_schema.row_tags = out_schema.row_tags.union(&taint).union(&locked_query_tags);
                let res_ty = Ty::Result {
                    ok_ty: Box::new(Ty::Table(out_schema.clone())),
                    err_ty: Box::new(Ty::Text),
                };
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::RawSqlQuery {
                            db: db.clone(),
                            sql,
                            out_schema,
                        },
                        args: vec![rex, params_ex],
                    },
                    LTy::new(res_ty, taint),
                );
            }
            (Ty::S3Allow { target, allows }, method @ ("list" | "read_parquet")) => {
                let invalid = (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                let mut args = args.iter();
                let path = match args.next() {
                    Some(CallArg::Positional(path)) => Some(path),
                    None if method == "list" => None,
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "S3.read_parquet requires an object path and as: SchemaName",
                            )
                            .with_span(span),
                        );
                        return invalid;
                    }
                };
                let (op, mut ok_ty) = if method == "list" && args.len() == 0 {
                    (
                        ExecHostOp::S3List,
                        Ty::List(Box::new(LTy::public(Ty::Text))),
                    )
                } else if method == "read_parquet" && args.len() == 1 {
                    let Some(schema_name) = named_cap_arg(args.as_slice(), "as") else {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::SchemaError,
                                "S3.read_parquet requires as: SchemaName",
                            )
                            .with_span(span),
                        );
                        return invalid;
                    };
                    let Some(schema) = self.visible_schema(&schema_name, span) else {
                        return invalid;
                    };
                    let table = schema.decl.schema.clone();
                    (
                        ExecHostOp::S3ReadParquet {
                            schema: schema.decl.name,
                            table: table.clone(),
                        },
                        Ty::Table(table),
                    )
                } else {
                    self.diags.push(
                        Diagnostic::error(DiagCode::TypeError, "invalid S3 argument list")
                            .with_span(span),
                    );
                    return invalid;
                };
                let operation = if method == "list" {
                    crate::core::check::S3Operation::List
                } else {
                    crate::core::check::S3Operation::ReadParquet
                };
                if matches!(scope, LocalScopeKind::Normal)
                    && !crate::core::check::s3_policy_allows(
                        self.resolved.policy.as_ref(),
                        target,
                        allows,
                        operation,
                    )
                {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::PrivacyError,
                            "S3 operation exceeds dana.policy",
                        )
                        .with_span(span),
                    );
                }
                if let Some(Expr {
                    kind: ExprKind::Text { value, .. },
                    ..
                }) = path
                    && crate::net::s3::Scope::parse(target)
                        .and_then(|s| s.key(value))
                        .is_err()
                {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::CapabilityError,
                            "S3 path is invalid or outside the capability prefix",
                        )
                        .with_span(span),
                    );
                }
                let (path, path_ty) = path.map_or_else(
                    || {
                        (
                            ExecExpr::Lit(Literal::Text(String::new())),
                            LTy::public(Ty::Text),
                        )
                    },
                    |e| self.check_expr(e, env, Some(&Ty::Text), pc, scope, ret_ctx),
                );
                self.reject_untrusted_input(
                    &path_ty.effective_tags().union(pc),
                    "S3 object paths",
                    span,
                );
                let tags = pc.union(&rlty.tags).union(&path_ty.tags);
                if !tags.is_subset(allows) {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::PrivacyError,
                            "S3Allow unauthorized for request sensitivity tags",
                        )
                        .with_span(span),
                    );
                }
                if let Ty::Table(table) = &mut ok_ty {
                    table.row_tags = table.row_tags.union(&tags);
                    table.order_tags = table.order_tags.union(&tags);
                }
                return (
                    ExecExpr::Host {
                        op,
                        args: vec![rex, path],
                    },
                    LTy::new(
                        Ty::Result {
                            ok_ty: Box::new(ok_ty),
                            err_ty: Box::new(Ty::Text),
                        },
                        tags,
                    ),
                );
            }
            (Ty::HttpsAllow { host, allows }, method @ ("get_json" | "post_json" | "put_json")) => {
                let op = match method {
                    "get_json" => ExecHostOp::Core(HostOp::HttpsGetJson),
                    "post_json" => ExecHostOp::HttpsPostJson,
                    _ => ExecHostOp::HttpsPutJson,
                };
                let label = format!("HttpsAllow(\"{host}\")");
                return self.check_http_json_call(
                    &label, "URL", rex, &rlty.tags, allows, method, op, args, env, pc, scope,
                    ret_ctx, span,
                );
            }
            (
                Ty::LocalHttpAllow { target, allows },
                method @ ("get_json" | "post_json" | "put_json" | "delete_json"),
            ) => {
                let op = match method {
                    "get_json" => ExecHostOp::LocalHttpGetJson,
                    "post_json" => ExecHostOp::LocalHttpPostJson,
                    "put_json" => ExecHostOp::LocalHttpPutJson,
                    _ => ExecHostOp::LocalHttpDeleteJson,
                };
                let label = format!("LocalHttpAllow({})", target.display_label());
                return self.check_http_json_call(
                    &label, "URL", rex, &rlty.tags, allows, method, op, args, env, pc, scope,
                    ret_ctx, span,
                );
            }
            (
                Ty::LocalSocketAllow { target, allows },
                method @ ("get_json" | "post_json" | "put_json" | "delete_json"),
            ) => {
                let op = match method {
                    "get_json" => ExecHostOp::LocalSocketGetJson,
                    "post_json" => ExecHostOp::LocalSocketPostJson,
                    "put_json" => ExecHostOp::LocalSocketPutJson,
                    _ => ExecHostOp::LocalSocketDeleteJson,
                };
                let label = format!("LocalSocketAllow({})", target.display_label());
                return self.check_http_json_call(
                    &label, "path", rex, &rlty.tags, allows, method, op, args, env, pc, scope,
                    ret_ctx, span,
                );
            }
            (Ty::Data(dname), "parse_table") if dname == TY_JSON_RESPONSE => {
                let (fex, flty) = match args.first() {
                    Some(CallArg::Positional(e)) => {
                        self.check_expr(e, env, Some(&Ty::Text), pc, scope, ret_ctx)
                    }
                    _ => (
                        ExecExpr::Lit(Literal::Text(String::new())),
                        LTy::public(Ty::Text),
                    ),
                };
                let Some(sname) = named_cap_arg(args, "as") else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::SchemaError,
                            "`parse_table` requires `as: SchemaName`",
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let Some(cs) = self.visible_schema(&sname, span) else {
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let sname = cs.decl.name.clone();
                let (fields_ex, fields_tags) = if let Some(fe) = named_expr_arg(args, "fields") {
                    let (fex_map, flty_map) = self.check_expr(fe, env, None, pc, scope, ret_ctx);
                    let valid_map = matches!(
                        &flty_map.ty,
                        Ty::Map { key, val }
                            if key.ty == Ty::Text
                                && (val.ty == Ty::Text
                                    || matches!(&fe.kind, ExprKind::Map(es) if es.is_empty()))
                    );
                    if !valid_map {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`parse_table` `fields:` must be `Map(Text, Text)` mapping column names to JSON paths",
                            )
                            .with_span(fe.span),
                        );
                    }
                    if let ExprKind::Map(entries) = &fe.kind {
                        for (k, _) in entries {
                            let col_name = match &k.kind {
                                ExprKind::Text { value, .. } => Some(value.as_str()),
                                ExprKind::Ident(s) | ExprKind::CapName(s) => Some(s.as_str()),
                                _ => None,
                            };
                            if let Some(cname) = col_name
                                && cs.decl.schema.find_col(cname).is_none()
                            {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::SchemaError,
                                        format!(
                                            "`parse_table` `fields:` references unknown column `{cname}` on schema `{sname}`"
                                        ),
                                    )
                                    .with_span(k.span),
                                );
                            }
                        }
                    }
                    (fex_map, self.whole_value_tags(&flty_map))
                } else {
                    (ExecExpr::Lit(Literal::Unit), TagSet::empty())
                };
                let ctx_ts = pc.union(&rlty.tags).union(&flty.tags).union(&fields_tags);
                let mut good_tt = cs.decl.schema.clone();
                good_tt.row_tags = good_tt.row_tags.union(&ctx_ts);
                good_tt.order_tags = good_tt.order_tags.union(&ctx_ts);
                let mut bad_tt = quarantine_bad_row_table_ty(&cs.decl.schema);
                bad_tt.row_tags = bad_tt.row_tags.union(&ctx_ts);
                bad_tt.order_tags = bad_tt.order_tags.union(&ctx_ts);
                let out_ty = Ty::Tuple(vec![
                    LTy::public(Ty::Table(good_tt)),
                    LTy::public(Ty::Table(bad_tt)),
                ]);
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::JsonParseTable(sname),
                        args: vec![rex, fex, fields_ex],
                    },
                    LTy::new(out_ty, ctx_ts),
                );
            }
            (Ty::Data(dname), "bool_at") if dname == TY_JSON_RESPONSE => {
                let (fex, flty) = match args.first() {
                    Some(CallArg::Positional(e)) => {
                        self.check_expr(e, env, Some(&Ty::Text), pc, scope, ret_ctx)
                    }
                    _ => (
                        ExecExpr::Lit(Literal::Text(String::new())),
                        LTy::public(Ty::Text),
                    ),
                };
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::JsonBoolAt,
                        args: vec![rex, fex],
                    },
                    LTy::new(Ty::Bool, rlty.tags.union(&flty.tags).union(pc)),
                );
            }
            (Ty::Data(dname), "text_at") if dname == TY_JSON_RESPONSE => {
                let (fex, flty) = match args.first() {
                    Some(CallArg::Positional(e)) => {
                        self.check_expr(e, env, Some(&Ty::Text), pc, scope, ret_ctx)
                    }
                    _ => (
                        ExecExpr::Lit(Literal::Text(String::new())),
                        LTy::public(Ty::Text),
                    ),
                };
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::JsonTextAt,
                        args: vec![rex, fex],
                    },
                    LTy::new(Ty::Text, rlty.tags.union(&flty.tags).union(pc)),
                );
            }
            (Ty::Data(dname), "int_at") if dname == TY_JSON_RESPONSE => {
                let (fex, flty) = match args.first() {
                    Some(CallArg::Positional(e)) => {
                        self.check_expr(e, env, Some(&Ty::Text), pc, scope, ret_ctx)
                    }
                    _ => (
                        ExecExpr::Lit(Literal::Text(String::new())),
                        LTy::public(Ty::Text),
                    ),
                };
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::JsonIntAt,
                        args: vec![rex, fex],
                    },
                    LTy::new(Ty::Int, rlty.tags.union(&flty.tags).union(pc)),
                );
            }
            (Ty::Data(dname), "read_write") if dname == TY_IN_MEMORY_FILES => {
                self.require_spec_scope(scope, span, "`files.read_write(...)`");
                let root = match args.first() {
                    Some(CallArg::Positional(Expr {
                        kind: ExprKind::Text { value, .. },
                        ..
                    })) => value.clone(),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::CapabilityError,
                                "`read_write` requires a directory prefix string literal",
                            )
                            .with_span(span),
                        );
                        String::new()
                    }
                };
                let allows = self.extract_fake_allows_list(args);
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::FakeFilesMakeWriter {
                            root: root.clone(),
                            allows: allows.clone(),
                        },
                        args: vec![rex],
                    },
                    LTy::public(Ty::WriteFiles { root, allows }),
                );
            }
            (Ty::Data(dname), "has?") if dname == TY_JSON_RESPONSE => {
                let (fex, flty) = match args {
                    [CallArg::Positional(e)] => {
                        let (fx, ft) = self.check_expr(e, env, Some(&Ty::Text), pc, scope, ret_ctx);
                        if ft.ty != Ty::Text {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    "`JsonResponse.has?` path must be `Text`",
                                )
                                .with_span(e.span),
                            );
                        }
                        (fx, ft)
                    }
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`JsonResponse.has?` requires 1 `Text` path argument",
                            )
                            .with_span(span),
                        );
                        (
                            ExecExpr::Lit(Literal::Text(String::new())),
                            LTy::public(Ty::Text),
                        )
                    }
                };
                return (
                    ExecExpr::Host {
                        op: ExecHostOp::JsonHas,
                        args: vec![rex, fex],
                    },
                    LTy::new(Ty::Bool, rlty.tags.union(&flty.effective_tags()).union(pc)),
                );
            }
            (Ty::Option(inner), "or_return") => {
                let Some(CallArg::Positional(ret_e)) = args.first() else {
                    return (rex, LTy::new(inner.as_ref().clone(), rlty.tags));
                };
                let r_exp = ret_ctx.and_then(|(_, t)| t);
                let ret_pc = pc.union(&rlty.tags);
                let (ret_ex, mut ret_lty) =
                    self.check_expr(ret_e, env, r_exp, &ret_pc, scope, ret_ctx);
                ret_lty.tags = ret_lty.tags.union(&ret_pc);
                let ret_ex = if let Some(decl_ret) = self.current_fn_declared_ret.clone() {
                    self.coerce_expr(ret_ex, &ret_lty, &decl_ret, ret_e.span, "`or_return` value")
                } else {
                    ret_ex
                };
                self.record_flow_ret(&ret_lty.tags, &ret_pc);
                let ok_v = self.fresh("or_ret");
                let none_arm = if let Some((lbl, _)) = ret_ctx {
                    ExecExpr::Jump {
                        label: lbl.to_string(),
                        args: vec![ret_ex],
                    }
                } else {
                    ret_ex
                };
                return (
                    ExecExpr::CaseE {
                        scrut: Box::new(rex),
                        arms: vec![
                            ExecCaseArm {
                                pattern: ExecPattern::Ctor {
                                    ctor: "Some".to_string(),
                                    args: vec![ExecPattern::Bind(ok_v.clone())],
                                },
                                body: ExecExpr::Var(ok_v),
                            },
                            ExecCaseArm {
                                pattern: ExecPattern::Ctor {
                                    ctor: "None".to_string(),
                                    args: Vec::new(),
                                },
                                body: none_arm,
                            },
                        ],
                    },
                    LTy::new(inner.as_ref().clone(), rlty.tags),
                );
            }
            (Ty::Text, prop) if args.is_empty() && text_prop_op(prop).is_some() => {
                if let Some((op, out_ty)) = text_prop_op(prop) {
                    return (
                        ExecExpr::Prim {
                            op,
                            args: vec![rex],
                        },
                        LTy::new(out_ty, text_prop_tags(prop, rlty.tags)),
                    );
                }
            }
            (ty, prop @ ("ceil" | "floor" | "trunc" | "to_int"))
                if args.is_empty() && numeric_prop_op(ty, prop).is_some() =>
            {
                if let Some((op, out_ty)) = numeric_prop_op(ty, prop) {
                    return (
                        ExecExpr::Prim {
                            op,
                            args: vec![rex],
                        },
                        LTy::new(out_ty, rlty.tags),
                    );
                }
            }
            (Ty::Text, "json_get" | "json_text") => {
                if let Some(arg_e) = extract_one_arg(args, "path") {
                    let (aex, alty) =
                        self.check_expr(arg_e, env, Some(&Ty::Text), pc, scope, ret_ctx);
                    self.check_scalar_stdlib_arg_type(&alty.ty, &Ty::Text, arg_e.span);
                    return (
                        ExecExpr::Prim {
                            op: ExecPrimOp::JsonGet,
                            args: vec![rex, aex],
                        },
                        LTy::new(Ty::Option(Box::new(Ty::Text)), rlty.tags.union(&alty.tags)),
                    );
                }
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`.json_get` requires 1 `Text` path argument",
                    )
                    .with_span(span),
                );
                return (
                    ExecExpr::Lit(Literal::Unit),
                    LTy::public(Ty::Option(Box::new(Ty::Text))),
                );
            }
            (Ty::Text, "regex_extract") => {
                if args.len() == 2
                    && let (CallArg::Positional(pat_e), CallArg::Positional(grp_e)) =
                        (&args[0], &args[1])
                {
                    let (pex, plty) =
                        self.check_expr(pat_e, env, Some(&Ty::Text), pc, scope, ret_ctx);
                    let (gex, glty) =
                        self.check_expr(grp_e, env, Some(&Ty::Int), pc, scope, ret_ctx);
                    return (
                        ExecExpr::Prim {
                            op: ExecPrimOp::RegexExtract,
                            args: vec![rex, pex, gex],
                        },
                        LTy::new(
                            Ty::Option(Box::new(Ty::Text)),
                            rlty.tags.union(&plty.tags).union(&glty.tags),
                        ),
                    );
                }
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`.regex_extract` requires `(pattern: Text, group: Int)`",
                    )
                    .with_span(span),
                );
                return (
                    ExecExpr::Lit(Literal::Unit),
                    LTy::public(Ty::Option(Box::new(Ty::Text))),
                );
            }
            (Ty::Text, "regex_replace") => {
                if args.len() == 2
                    && let (CallArg::Positional(pat_e), CallArg::Positional(rep_e)) =
                        (&args[0], &args[1])
                {
                    let (pex, plty) =
                        self.check_expr(pat_e, env, Some(&Ty::Text), pc, scope, ret_ctx);
                    let (repex, replty) =
                        self.check_expr(rep_e, env, Some(&Ty::Text), pc, scope, ret_ctx);
                    return (
                        ExecExpr::Prim {
                            op: ExecPrimOp::RegexReplace,
                            args: vec![rex, pex, repex],
                        },
                        LTy::new(Ty::Text, rlty.tags.union(&plty.tags).union(&replty.tags)),
                    );
                }
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`.regex_replace` requires `(pattern: Text, replacement: Text)`",
                    )
                    .with_span(span),
                );
                return (
                    ExecExpr::Lit(Literal::Text(String::new())),
                    LTy::public(Ty::Text),
                );
            }
            (Ty::Text, "contains?" | "starts_with?" | "ends_with?" | "matches?") => {
                let (key, op) = match member.name.as_str() {
                    "contains?" => ("sub", ExecPrimOp::Core(PrimOp::ContainsText)),
                    "starts_with?" => ("prefix", ExecPrimOp::StartsWithText),
                    "matches?" => ("pattern", ExecPrimOp::RegexMatch),
                    _ => ("suffix", ExecPrimOp::EndsWithText),
                };
                if let Some(arg_e) = extract_one_arg(args, key) {
                    let (aex, alty) =
                        self.check_expr(arg_e, env, Some(&Ty::Text), pc, scope, ret_ctx);
                    if alty.ty != Ty::Text {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!(
                                    "`.{}` expects a `Text` argument, found `{:?}`",
                                    member.name, alty.ty
                                ),
                            )
                            .with_span(arg_e.span),
                        );
                    }
                    return (
                        ExecExpr::Prim {
                            op,
                            args: vec![rex, aex],
                        },
                        LTy::new(Ty::Bool, rlty.tags.union(&alty.tags)),
                    );
                }
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!(
                            "`Text.{}` expects 1 `Text` argument (`{key}:`)",
                            member.name
                        ),
                    )
                    .with_span(span),
                );
                return (
                    ExecExpr::Lit(Literal::Bool(false)),
                    LTy::new(Ty::Bool, rlty.tags),
                );
            }
            (Ty::Text, "slice") => {
                if let Some((start_e, len_e)) = extract_two_args(args, "start", "len") {
                    let (sex, slty) =
                        self.check_expr(start_e, env, Some(&Ty::Int), pc, scope, ret_ctx);
                    let (lex, llty) =
                        self.check_expr(len_e, env, Some(&Ty::Int), pc, scope, ret_ctx);
                    if slty.ty != Ty::Int {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!(
                                    "`Text.slice` `start` must be `Int`, found `{:?}`",
                                    slty.ty
                                ),
                            )
                            .with_span(start_e.span),
                        );
                    }
                    if llty.ty != Ty::Int {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!("`Text.slice` `len` must be `Int`, found `{:?}`", llty.ty),
                            )
                            .with_span(len_e.span),
                        );
                    }
                    return (
                        ExecExpr::Prim {
                            op: ExecPrimOp::SliceText,
                            args: vec![rex, sex, lex],
                        },
                        LTy::new(Ty::Text, rlty.tags.union(&slty.tags).union(&llty.tags)),
                    );
                }
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`Text.slice` expects `(start: Int, len: Int)`",
                    )
                    .with_span(span),
                );
                return (
                    ExecExpr::Lit(Literal::Text(String::new())),
                    LTy::new(Ty::Text, rlty.tags),
                );
            }
            (Ty::Int | Ty::Float | Ty::Decimal, "clamp") => {
                if let Some((lo_e, hi_e)) = extract_two_args(args, "lo", "hi") {
                    let expected_ty = rlty.ty.clone();
                    let (lo_ex, lo_lty) =
                        self.check_expr(lo_e, env, Some(&expected_ty), pc, scope, ret_ctx);
                    let (hi_ex, hi_lty) =
                        self.check_expr(hi_e, env, Some(&expected_ty), pc, scope, ret_ctx);
                    if lo_lty.ty != expected_ty || hi_lty.ty != expected_ty {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!(
                                    "`.clamp(lo, hi)` bounds must match receiver type `{expected_ty:?}`"
                                ),
                            )
                            .with_span(span),
                        );
                    }
                    let op = clamp_op_for_ty(&expected_ty).unwrap_or(ExecPrimOp::ClampInt);
                    return (
                        ExecExpr::Prim {
                            op,
                            args: vec![rex, lo_ex, hi_ex],
                        },
                        LTy::new(
                            expected_ty,
                            rlty.tags.union(&lo_lty.tags).union(&hi_lty.tags),
                        ),
                    );
                }
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`.clamp` expects `(lo, hi)` bounds of the same numeric type",
                    )
                    .with_span(span),
                );
                return (rex, rlty);
            }
            (Ty::Float, "round_to") => {
                let (step_opt, half_even) = self.parse_round_to_args(args, span);
                if let Some(step_e) = step_opt {
                    let (sex, slty) =
                        self.check_expr(step_e, env, Some(&Ty::Float), pc, scope, ret_ctx);
                    if slty.ty != Ty::Float {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!(
                                    "`Float.round_to` `step` must be `Float`, found `{:?}`",
                                    slty.ty
                                ),
                            )
                            .with_span(step_e.span),
                        );
                    }
                    let op = if half_even {
                        ExecPrimOp::RoundToFloatEven
                    } else {
                        ExecPrimOp::RoundToFloat
                    };
                    return (
                        ExecExpr::Prim {
                            op,
                            args: vec![rex, sex],
                        },
                        LTy::new(Ty::Float, rlty.tags.union(&slty.tags)),
                    );
                }
                return (rex, rlty);
            }
            (Ty::Timestamp, "in_tz" | "date_in_tz") => {
                if let Some(CallArg::Positional(e)) = args.first() {
                    let (aex, alty) = self.check_expr(e, env, Some(&Ty::Text), pc, scope, ret_ctx);
                    if alty.ty != Ty::Text {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!("`.{}` expects a `Text` IANA timezone name", member.name),
                            )
                            .with_span(e.span),
                        );
                    }
                    let (op, out_ty) = if member.name == "in_tz" {
                        (ExecPrimOp::InTz, Ty::Text)
                    } else {
                        (ExecPrimOp::DateInTz, Ty::Date)
                    };
                    return (
                        ExecExpr::Prim {
                            op,
                            args: vec![rex, aex],
                        },
                        LTy::new(out_ty, rlty.tags.union(&alty.tags)),
                    );
                }
            }
            (Ty::Date, "add_days") => {
                if let Some(e) = extract_one_arg(args, "days") {
                    return self
                        .check_date_add_days_expr(rex, rlty, span, e, env, pc, scope, ret_ctx);
                }
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`Date.add_days` expects 1 `Int` argument",
                    )
                    .with_span(span),
                );
                return (rex, rlty);
            }
            (Ty::Date, "at_midnight_in_tz") => {
                if let Some(e) = extract_one_arg(args, "tz") {
                    return self
                        .check_date_midnight_tz_expr(rex, rlty, span, e, env, pc, scope, ret_ctx);
                }
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`Date.at_midnight_in_tz` expects a `Text` IANA timezone name",
                    )
                    .with_span(span),
                );
                return (
                    ExecExpr::Lit(Literal::timestamp(0i64)),
                    LTy::new(Ty::Timestamp, rlty.tags),
                );
            }
            (Ty::Float | Ty::Decimal, "round") => {
                let is_dec = rlty.ty == Ty::Decimal;
                let (places_opt, half_even) = self.parse_round_args(args, span);
                let (pex, plty) = if let Some(pe) = places_opt {
                    let (e, l) = self.check_expr(pe, env, Some(&Ty::Int), pc, scope, ret_ctx);
                    if l.ty != Ty::Int {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!("`.round` places must be `Int`, found `{:?}`", l.ty),
                            )
                            .with_span(pe.span),
                        );
                    }
                    (e, l)
                } else {
                    (ExecExpr::Lit(Literal::int(0i64)), LTy::public(Ty::Int))
                };
                let op = match (is_dec, half_even) {
                    (false, false) => ExecPrimOp::RoundFloat,
                    (false, true) => ExecPrimOp::RoundFloatEven,
                    (true, false) => ExecPrimOp::RoundDecimal,
                    (true, true) => ExecPrimOp::RoundDecimalEven,
                };
                return (
                    ExecExpr::Prim {
                        op,
                        args: vec![rex, pex],
                    },
                    LTy::new(rlty.ty, rlty.tags.union(&plty.tags)),
                );
            }
            (Ty::List(_), "map" | "filter" | "fold" | "any?" | "all?") => {
                return self.check_list_transform(
                    rex,
                    rlty,
                    &member.name,
                    args,
                    span,
                    env,
                    pc,
                    scope,
                    ret_ctx,
                );
            }
            (Ty::List(_), "concat") => {
                let Some(arg) = extract_one_arg(args, "other") else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`List.concat` expects one list argument",
                        )
                        .with_span(span),
                    );
                    return (rex, rlty);
                };
                let expected = (!is_unresolved_list(&rlty.ty)).then_some(&rlty.ty);
                let (other, other_lty) = self.check_expr(arg, env, expected, pc, scope, ret_ctx);
                if !self.types_compat_no_diag(&rlty.ty, &other_lty.ty) {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`List.concat` requires lists of the same element type",
                        )
                        .with_span(arg.span),
                    );
                    return (rex, rlty);
                }
                let inner_list = LTy::new(
                    if is_unresolved_list(&rlty.ty) {
                        other_lty.ty.clone()
                    } else if is_unresolved_list(&other_lty.ty) {
                        rlty.ty.clone()
                    } else {
                        union_ty_tags(&rlty.ty, &other_lty.ty)
                    },
                    rlty.tags.union(&other_lty.tags).union(pc),
                );
                let Ty::List(elem) = &inner_list.ty else {
                    unreachable!("compatible list types produce a list type");
                };
                let result = LTy::new(
                    Ty::List(Box::new(elem.add_tags(&inner_list.tags))),
                    inner_list.tags.clone(),
                );
                return (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::ListConcat),
                        args: vec![ExecExpr::Prim {
                            op: ExecPrimOp::Core(PrimOp::ListLit(inner_list.clone())),
                            args: vec![
                                self.coerce_expr(rex, &rlty, &inner_list, span, "left list"),
                                self.coerce_expr(
                                    other,
                                    &other_lty,
                                    &inner_list,
                                    arg.span,
                                    "right list",
                                ),
                            ],
                        }],
                    },
                    result,
                );
            }
            (Ty::List(el), "append") => {
                if let Some(CallArg::Positional(e)) = args.first() {
                    let hint = if is_unresolved_list(&rlty.ty) {
                        None
                    } else {
                        Some(&el.ty)
                    };
                    let (mut aex, alty) = self.check_expr(e, env, hint, pc, scope, ret_ctx);
                    let new_el = if is_unresolved_list(&rlty.ty) {
                        alty
                    } else {
                        let target_el =
                            LTy::new(union_ty_tags(&el.ty, &alty.ty), el.tags.union(&alty.tags));
                        aex = self.coerce_expr(
                            aex,
                            &alty,
                            &target_el,
                            e.span,
                            "`List.append` element",
                        );
                        target_el
                    };
                    return (
                        ExecExpr::Prim {
                            op: ExecPrimOp::Core(PrimOp::ListAppend),
                            args: vec![rex, aex],
                        },
                        LTy::new(Ty::List(Box::new(new_el)), rlty.tags.union(pc)),
                    );
                }
            }
            (Ty::List(el), "join") => {
                if !is_unresolved_list(&rlty.ty) && el.ty != Ty::Text {
                    self.diags.push(
                        Diagnostic::error(DiagCode::TypeError, "`List.join` requires `List(Text)`")
                            .with_span(member.span),
                    );
                }
                let sep_arg = match args {
                    [CallArg::Positional(e)] => Some(e),
                    [CallArg::Named { name, value, .. }] if name.name == "sep" => Some(value),
                    _ => None,
                };
                let (sep_ex, sep_lty) = if let Some(se) = sep_arg {
                    let (sx, st) = self.check_expr(se, env, Some(&Ty::Text), pc, scope, ret_ctx);
                    if st.ty != Ty::Text {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`List.join` separator must be `Text`",
                            )
                            .with_span(se.span),
                        );
                    }
                    (sx, st)
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`List.join` expects 1 `Text` separator argument (positional or `sep:`)",
                        )
                        .with_span(span),
                    );
                    (
                        ExecExpr::Lit(Literal::Text(String::new())),
                        LTy::public(Ty::Text),
                    )
                };
                return (
                    ExecExpr::Prim {
                        op: ExecPrimOp::ListJoin,
                        args: vec![rex, sep_ex],
                    },
                    LTy::new(
                        Ty::Text,
                        rlty.tags
                            .union(&el.effective_tags())
                            .union(&sep_lty.effective_tags())
                            .union(pc),
                    ),
                );
            }
            (Ty::LinearModel, "predict") => {
                let Some(CallArg::Positional(x_e)) = args.first() else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`LinearModel.predict` requires 1 numeric argument",
                        )
                        .with_span(span),
                    );
                    return (
                        ExecExpr::Lit(Literal::Float(Float64::ZERO)),
                        LTy::new(Ty::Float, rlty.tags),
                    );
                };
                let (xex, xlty) = self.check_expr(x_e, env, Some(&Ty::Float), pc, scope, ret_ctx);
                if !matches!(xlty.ty, Ty::Int | Ty::Float | Ty::Decimal) {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`LinearModel.predict` argument must be `Int`, `Float`, or `Decimal`",
                        )
                        .with_span(x_e.span),
                    );
                }
                return (
                    ExecExpr::Prim {
                        op: ExecPrimOp::LinearModelPredict,
                        args: vec![rex, xex],
                    },
                    LTy::new(Ty::Float, rlty.tags.union(&xlty.effective_tags())),
                );
            }
            (Ty::Table(tt), "count") => {
                return (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::TableCount),
                        args: vec![rex],
                    },
                    LTy::new(Ty::Int, tt.row_tags.union(&rlty.tags).remove("untrusted")),
                );
            }
            (Ty::Table(tt), "profile") => {
                let col_tags: Vec<(Ident, TagSet)> = tt
                    .cols
                    .iter()
                    .filter(|c| !c.tags.is_empty())
                    .map(|c| (c.name.clone(), c.tags.clone()))
                    .collect();
                let row_tags = tt.row_tags.clone();
                // Column-tagged values are strictly redacted to `[REDACTED:...]` by `profile()`,
                // whereas table-level `row_tags` (e.g. after filtering on a sensitive column)
                // still taint structural row counts and remain on `Ty::Profile`.
                let profile_tags = row_tags.union(&rlty.tags);
                let op = if row_tags.is_empty() && col_tags.is_empty() {
                    ExecPrimOp::Core(PrimOp::TableProfile)
                } else {
                    ExecPrimOp::TableProfileEx { row_tags, col_tags }
                };
                return (
                    ExecExpr::Prim {
                        op,
                        args: vec![rex],
                    },
                    LTy::new(Ty::Profile(profile_tags), TagSet::empty()),
                );
            }
            (Ty::Table(tt), "sum" | "mean" | "stddev") => {
                let col = match args.first() {
                    Some(CallArg::Positional(Expr {
                        kind: ExprKind::DotField(m),
                        ..
                    })) => m.name.clone(),
                    _ => String::new(),
                };
                let Some(cs) = tt.find_col(&col) else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("unknown column `.{col}` in `table.{}(...)`", member.name),
                        )
                        .with_span(span),
                    );
                    return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
                };
                let tags = tt
                    .row_tags
                    .union(&cs.tags)
                    .union(&rlty.tags)
                    .remove("untrusted");
                let (pop, out_ty) = match member.name.as_str() {
                    "sum" => (
                        ExecPrimOp::TableColSum(col),
                        numeric_core_of_scalar(&cs.ty).map_or(Ty::Int, |s| s.to_ty()),
                    ),
                    "mean" => {
                        let inner = match numeric_core_of_scalar(&cs.ty) {
                            Some(ScalarTy::Decimal) => Ty::Decimal,
                            _ => Ty::Float,
                        };
                        (ExecPrimOp::TableColMean(col), Ty::Option(Box::new(inner)))
                    }
                    _ => (
                        ExecPrimOp::TableColStddev(col),
                        Ty::Option(Box::new(Ty::Float)),
                    ),
                };
                return (
                    ExecExpr::Prim {
                        op: pop,
                        args: vec![rex],
                    },
                    LTy::new(out_ty, tags),
                );
            }
            (Ty::Table(tt), "format_csv") => {
                return self.check_format_csv_call(
                    rex, tt, &rlty.tags, args, span, env, pc, scope, ret_ctx,
                );
            }
            (Ty::Table(tt), verb) => {
                // Allow method-style table verbs (`long.select(.a, .b)`).
                let in_plan = expr_to_plan(rex);
                return self.check_table_verb(
                    in_plan,
                    tt.clone(),
                    rlty.tags,
                    verb,
                    member.span,
                    args,
                    span,
                    env,
                    pc,
                    scope,
                    ret_ctx,
                );
            }
            (ty, "in?") => {
                let Some(base_ty) = in_list_base_ty(ty).cloned() else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`.in?(list)` is not supported on receiver type `{ty:?}`"),
                        )
                        .with_span(span),
                    );
                    return (
                        ExecExpr::Lit(Literal::Bool(false)),
                        LTy::new(Ty::Bool, rlty.tags),
                    );
                };
                let Some(list_e) = extract_one_arg(args, "list") else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`.in?(list)` requires 1 `List` argument",
                        )
                        .with_span(span),
                    );
                    return (
                        ExecExpr::Lit(Literal::Bool(false)),
                        LTy::new(Ty::Bool, rlty.tags),
                    );
                };
                let exp_list_ty = Ty::List(Box::new(LTy::public(base_ty.clone())));
                let (lex, llty) =
                    self.check_expr(list_e, env, Some(&exp_list_ty), pc, scope, ret_ctx);
                match &llty.ty {
                    Ty::List(el) if el.ty == base_ty || is_unresolved_list(&llty.ty) => {}
                    other => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!("`.in?` expects `List({base_ty:?})`, found `{other:?}`"),
                            )
                            .with_span(list_e.span),
                        );
                    }
                }
                return (
                    ExecExpr::Prim {
                        op: ExecPrimOp::InList,
                        args: vec![rex, lex],
                    },
                    LTy::new(Ty::Bool, rlty.tags.union(&llty.effective_tags())),
                );
            }
            _ => {}
        }

        let mut diag = Diagnostic::error(
            DiagCode::TypeError,
            format!("unknown method `.{}(...)`", member.name),
        )
        .with_span(span);
        if matches!(&rlty.ty, Ty::List(_)) && member.name == "count" {
            diag = diag.with_hint(
                "`List` has no `.count()` method; use `.size` (or `.len`) to get the number of elements",
            );
        }
        self.diags.push(diag);
        (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit))
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "constructor call handles Ok/Error/Some, structs, and enums"
    )]
    fn check_ctor_call(
        &mut self,
        cname: &str,
        args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        expected: Option<&Ty>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        match cname {
            "Ok" => {
                let (ok_hint, err_ty) = match expected {
                    Some(Ty::Result { ok_ty, err_ty }) => {
                        (Some(ok_ty.as_ref()), err_ty.as_ref().clone())
                    }
                    _ => (None, Ty::Text),
                };
                let (vex, vlty) = match args.first() {
                    Some(CallArg::Positional(e)) => {
                        self.check_expr(e, env, ok_hint, pc, scope, ret_ctx)
                    }
                    _ => (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit)),
                };
                (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::OkVal(err_ty.clone())),
                        args: vec![vex],
                    },
                    LTy::new(
                        Ty::Result {
                            ok_ty: Box::new(vlty.ty),
                            err_ty: Box::new(err_ty),
                        },
                        vlty.tags,
                    ),
                )
            }
            "Error" => {
                let (ok_ty, err_hint) = match expected {
                    Some(Ty::Result { ok_ty, err_ty }) => {
                        (ok_ty.as_ref().clone(), Some(err_ty.as_ref()))
                    }
                    _ => (Ty::Unit, None),
                };
                let (eex, elty) = match args.first() {
                    Some(CallArg::Positional(e)) => {
                        self.check_expr(e, env, err_hint, pc, scope, ret_ctx)
                    }
                    _ => (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit)),
                };
                (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::ErrVal(ok_ty.clone())),
                        args: vec![eex],
                    },
                    LTy::new(
                        Ty::Result {
                            ok_ty: Box::new(ok_ty),
                            err_ty: Box::new(elty.ty),
                        },
                        elty.tags,
                    ),
                )
            }
            "Some" => {
                let hint = match expected {
                    Some(Ty::Option(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let (vex, vlty) = match args.first() {
                    Some(CallArg::Positional(e)) => {
                        self.check_expr(e, env, hint, pc, scope, ret_ctx)
                    }
                    _ => (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit)),
                };
                (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::SomeVal(vlty.ty.clone())),
                        args: vec![vex],
                    },
                    LTy::new(Ty::Option(Box::new(vlty.ty)), vlty.tags),
                )
            }
            _ => {
                // Struct constructor (positional or named fields in any order).
                if let Some(key) = self.scoped_type(cname)
                    && self.structs.contains_key(&key)
                {
                    return self.check_struct_call(&key, cname, args, env, pc, scope, ret_ctx);
                }

                if let Some((enum_name, vidx)) = self.scoped_enum_ctor(cname) {
                    return self.check_enum_ctor((enum_name, vidx), args, env, pc, scope, ret_ctx);
                }

                self.diags.push(
                    Diagnostic::error(
                        DiagCode::ResolveError,
                        format!("unknown constructor `{cname}`"),
                    )
                    .with_span(span),
                );
                (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit))
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "struct arguments use the enclosing type and flow context"
    )]
    fn check_struct_call(
        &mut self,
        key: &str,
        cname: &str,
        args: &[CallArg],
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        let layout = self.structs[key].clone();
        let mut ordered: Vec<Option<ExecExpr>> = vec![None; layout.field_names.len()];
        let mut extra_arg_tags = pc.clone();
        for (idx, arg) in args.iter().enumerate() {
            let (fidx, expr_arg) = match arg {
                CallArg::Named { name, value, .. } => {
                    if let Some(pos) = layout.field_names.iter().position(|n| n == &name.name) {
                        (pos, value)
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!("struct `{cname}` has no field `{}`", name.name),
                            )
                            .with_span(name.span),
                        );
                        continue;
                    }
                }
                CallArg::Positional(e) => (idx, e),
            };
            if let Some(flty) = layout.field_ltys.get(fidx) {
                let (mut aex, alty) =
                    self.check_expr(expr_arg, env, Some(&flty.ty), pc, scope, ret_ctx);
                extra_arg_tags =
                    extra_arg_tags.union(&alty.effective_tags().diff(&flty.effective_tags()));
                aex = self.coerce_expr(
                    aex,
                    &alty,
                    flty,
                    expr_arg.span,
                    &format!("field `{}.{}`", cname, layout.field_names[fidx]),
                );
                ordered[fidx] = Some(aex);
            }
        }
        let final_args = ordered
            .into_iter()
            .map(|o| o.unwrap_or(ExecExpr::Lit(Literal::Unit)))
            .collect();
        (
            ExecExpr::Ctor {
                type_name: key.to_owned(),
                ctor_name: key.to_owned(),
                args: final_args,
            },
            LTy::new(Ty::Data(key.to_owned()), extra_arg_tags),
        )
    }

    fn check_enum_ctor(
        &mut self,
        (enum_name, vidx): (Ident, usize),
        args: &[CallArg],
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        let ctor = self
            .enums
            .get(&enum_name)
            .and_then(|d| d.ctors.get(vidx))
            .cloned()
            .unwrap_or_default();
        let mut cargs = Vec::with_capacity(args.len());
        let mut extra_arg_tags = pc.clone();
        for (i, arg) in args.iter().enumerate() {
            let e = match arg {
                CallArg::Positional(e) | CallArg::Named { value: e, .. } => e,
            };
            let flty = ctor.fields.get(i);
            let (mut ae, alty) = self.check_expr(e, env, flty.map(|l| &l.ty), pc, scope, ret_ctx);
            let declared_field_tags = flty.map_or_else(TagSet::empty, LTy::effective_tags);
            extra_arg_tags =
                extra_arg_tags.union(&alty.effective_tags().diff(&declared_field_tags));
            if let Some(flty) = flty {
                ae = self.coerce_expr(
                    ae,
                    &alty,
                    flty,
                    e.span,
                    &format!("argument {} of `{}`", i + 1, ctor.name),
                );
            }
            cargs.push(ae);
        }
        (
            ExecExpr::Ctor {
                type_name: enum_name.clone(),
                ctor_name: ctor.name,
                args: cargs,
            },
            LTy::new(Ty::Data(enum_name), extra_arg_tags),
        )
    }

    fn check_date_trunc_expr(
        &mut self,
        args: &[CallArg],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        let (Some(CallArg::Positional(a)), Some(CallArg::Positional(b))) =
            (args.first(), args.get(1))
        else {
            self.diags.push(
                Diagnostic::error(DiagCode::TypeError, "`date_trunc` expects 2 arguments")
                    .with_span(span),
            );
            return (ExecExpr::Lit(Literal::Unit), LTy::public(Ty::Unit));
        };
        let (ea, la) = self.check_expr(a, env, None, pc, scope, ret_ctx);
        if let ExprKind::Atom(unit) = &b.kind {
            if unit == "month" && la.ty == Ty::Date {
                return (
                    ExecExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::DateTruncMonth),
                        args: vec![ea],
                    },
                    la,
                );
            }
            return (
                ExecExpr::Prim {
                    op: ExecPrimOp::DateTruncUnit(unit.clone()),
                    args: vec![ea],
                },
                la,
            );
        }
        let (eb, lb) = self.check_expr(b, env, Some(&Ty::Duration), pc, scope, ret_ctx);
        (
            ExecExpr::Prim {
                op: ExecPrimOp::DateTruncDuration,
                args: vec![ea, eb],
            },
            LTy::new(la.ty, la.tags.union(&lb.tags)),
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "expression temporal checker threads environment, sensitivity pc, and return context"
    )]
    fn check_date_add_days_expr(
        &mut self,
        rex: ExecExpr,
        rlty: LTy,
        recv_span: Span,
        days_e: &Expr,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        if rlty.ty != Ty::Date {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!("`add_days` requires a `Date`, found `{:?}`", rlty.ty),
                )
                .with_span(recv_span),
            );
        }
        let (aex, alty) = self.check_expr(days_e, env, Some(&Ty::Int), pc, scope, ret_ctx);
        if alty.ty != Ty::Int {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!("`add_days` `days` must be `Int`, found `{:?}`", alty.ty),
                )
                .with_span(days_e.span),
            );
        }
        (
            ExecExpr::Prim {
                op: ExecPrimOp::AddDays,
                args: vec![rex, aex],
            },
            LTy::new(Ty::Date, rlty.tags.union(&alty.tags)),
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "expression timezone checker threads environment, sensitivity pc, and return context"
    )]
    fn check_date_midnight_tz_expr(
        &mut self,
        rex: ExecExpr,
        rlty: LTy,
        recv_span: Span,
        tz_e: &Expr,
        env: &HashMap<Ident, VarBinding>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        if rlty.ty != Ty::Date {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!(
                        "`at_midnight_in_tz` requires a `Date`, found `{:?}`",
                        rlty.ty
                    ),
                )
                .with_span(recv_span),
            );
        }
        let (aex, alty) = self.check_expr(tz_e, env, Some(&Ty::Text), pc, scope, ret_ctx);
        if alty.ty != Ty::Text {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    "`at_midnight_in_tz` expects a `Text` IANA timezone name",
                )
                .with_span(tz_e.span),
            );
        }
        (
            ExecExpr::Prim {
                op: ExecPrimOp::AtMidnightInTz,
                args: vec![rex, aex],
            },
            LTy::new(Ty::Timestamp, rlty.tags.union(&alty.tags)),
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "row temporal checker threads table columns and outer scope"
    )]
    fn check_row_date_add_days(
        &mut self,
        re: ExecRowExpr,
        rty: Ty,
        rtags: TagSet,
        recv_span: Span,
        days_e: &Expr,
        cols: &[ColSpec],
        outer_env: &HashMap<Ident, VarBinding>,
        allow_dot_self: bool,
    ) -> (ExecRowExpr, Ty, TagSet) {
        if rty != Ty::Date {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!("`add_days` requires a `Date`, found `{rty:?}`"),
                )
                .with_span(recv_span),
            );
        }
        let (are, aty, atags) =
            self.check_row_expr(days_e, cols, outer_env, Some(&Ty::Int), allow_dot_self);
        if aty != Ty::Int {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!("`add_days` `days` must be `Int`, found `{aty:?}`"),
                )
                .with_span(days_e.span),
            );
        }
        (
            ExecRowExpr::Prim {
                op: ExecPrimOp::AddDays,
                args: vec![re, are],
            },
            Ty::Date,
            rtags.union(&atags),
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "row timezone checker threads table columns and outer scope"
    )]
    fn check_row_date_midnight_tz(
        &mut self,
        re: ExecRowExpr,
        rty: Ty,
        rtags: TagSet,
        recv_span: Span,
        tz_e: &Expr,
        cols: &[ColSpec],
        outer_env: &HashMap<Ident, VarBinding>,
        allow_dot_self: bool,
    ) -> (ExecRowExpr, Ty, TagSet) {
        if rty != Ty::Date {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!("`at_midnight_in_tz` requires a `Date`, found `{rty:?}`"),
                )
                .with_span(recv_span),
            );
        }
        let (are, aty, atags) =
            self.check_row_expr(tz_e, cols, outer_env, Some(&Ty::Text), allow_dot_self);
        if aty != Ty::Text {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    "`at_midnight_in_tz` expects a `Text` IANA timezone name",
                )
                .with_span(tz_e.span),
            );
        }
        (
            ExecRowExpr::Prim {
                op: ExecPrimOp::AtMidnightInTz,
                args: vec![re, are],
            },
            Ty::Timestamp,
            rtags.union(&atags),
        )
    }

    // -----------------------------------------------------------------------
    // Control Flow Expressions (`if`, `case`, `table ... end`)
    // -----------------------------------------------------------------------

    #[expect(
        clippy::too_many_arguments,
        reason = "iterative inline if handles arbitrarily long else-if chains in O(1) stack"
    )]
    fn check_if_inline(
        &mut self,
        cond: &Expr,
        then_expr: &Expr,
        else_ifs: &[(Expr, Expr)],
        else_expr: &Expr,
        env: &HashMap<Ident, VarBinding>,
        expected: Option<&Ty>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        let mut cur_pc = pc.clone();
        let mut arms: Vec<(ExecExpr, ExecExpr, LTy, Span)> = Vec::with_capacity(1 + else_ifs.len());

        let (c0, cl0) = self.check_expr(cond, env, Some(&Ty::Bool), &cur_pc, scope, ret_ctx);
        let c0 = self.coerce_expr(
            c0,
            &cl0,
            &LTy::new(Ty::Bool, cl0.tags.clone()),
            cond.span,
            "`if` condition",
        );
        cur_pc = cur_pc.union(&cl0.tags);
        let (t0, tl0) = self.check_expr(then_expr, env, expected, &cur_pc, scope, ret_ctx);
        let target_ty = expected.cloned().unwrap_or_else(|| tl0.ty.clone());
        let mut all_tags = cur_pc.union(&tl0.tags);
        arms.push((c0, t0, tl0, then_expr.span));

        for (ec, et) in else_ifs {
            let (cex, clty) = self.check_expr(ec, env, Some(&Ty::Bool), &cur_pc, scope, ret_ctx);
            let cex = self.coerce_expr(
                cex,
                &clty,
                &LTy::new(Ty::Bool, clty.tags.clone()),
                ec.span,
                "`else if` condition",
            );
            cur_pc = cur_pc.union(&clty.tags);
            let (tex, tlty) = self.check_expr(et, env, Some(&target_ty), &cur_pc, scope, ret_ctx);
            all_tags = all_tags.union(&cur_pc).union(&tlty.tags);
            arms.push((cex, tex, tlty, et.span));
        }

        let (mut acc_else, else_lty) =
            self.check_expr(else_expr, env, Some(&target_ty), &cur_pc, scope, ret_ctx);
        all_tags = all_tags.union(&else_lty.tags);
        if else_lty.ty != target_ty {
            acc_else = self.coerce_expr(
                acc_else,
                &else_lty,
                &LTy::new(target_ty.clone(), all_tags.clone()),
                else_expr.span,
                "`if` else branch",
            );
        }

        while let Some((cex, mut tex, tlty, tspan)) = arms.pop() {
            if tlty.ty != target_ty {
                tex = self.coerce_expr(
                    tex,
                    &tlty,
                    &LTy::new(target_ty.clone(), all_tags.clone()),
                    tspan,
                    "`if` branch",
                );
            }
            acc_else = ExecExpr::IfE {
                cond: Box::new(cex),
                then_br: Box::new(tex),
                else_br: Box::new(acc_else),
            };
        }

        (acc_else, LTy::new(target_ty, all_tags))
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "iterative block if handles arbitrarily long else-if chains, branch pc taint, and mutated var tuples"
    )]
    fn check_if_block_with_state(
        &mut self,
        cond: &Expr,
        then_body: &[Stmt],
        else_ifs: &[ast::ElseIfBranch],
        else_body: Option<&ast::ElseBranch>,
        env: &HashMap<Ident, VarBinding>,
        expected: Option<&Ty>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
        state_vars: &[Ident],
        branch_envs: &mut Vec<HashMap<Ident, VarBinding>>,
    ) -> (ExecExpr, LTy) {
        // Without a trailing `else`, the implicit fallthrough produces `Unit`, so every branch
        // must also produce `Unit` at slot 0 (preventing Core IR branch type mismatch).
        let branch_expected = if else_body.is_none() {
            Some(&Ty::Unit)
        } else {
            expected
        };
        let tail = if state_vars.is_empty() {
            BlockTail::Value
        } else {
            BlockTail::ValueAndState(state_vars)
        };

        let mut cur_pc = pc.clone();
        let mut arms: Vec<(ExecExpr, ExecExpr, LTy, bool, usize, TagSet)> =
            Vec::with_capacity(1 + else_ifs.len());

        let (c0, cl0) = self.check_expr(cond, env, Some(&Ty::Bool), &cur_pc, scope, ret_ctx);
        let c0 = self.coerce_expr(
            c0,
            &cl0,
            &LTy::new(Ty::Bool, cl0.tags.clone()),
            cond.span,
            "`if` condition",
        );
        cur_pc = cur_pc.union(&cl0.tags);
        let mut then_env = env.clone();
        let (t0, tl0) = self.check_block_inner(
            then_body,
            &mut then_env,
            branch_expected,
            &cur_pc,
            scope,
            ret_ctx,
            tail,
            Vec::new(),
            false,
            "",
        );
        let t0_div = block_ends_diverging(then_body);
        let env0_idx = branch_envs.len();
        branch_envs.push(then_env);
        let mut all_tags = cur_pc.union(&tl0.tags);
        let mut out_ty: Option<Ty> = if else_body.is_none() {
            Some(Ty::Unit)
        } else if !t0_div {
            Some(tl0.ty.clone())
        } else {
            None
        };
        arms.push((c0, t0, tl0, t0_div, env0_idx, cur_pc.clone()));

        for ei in else_ifs {
            let (cex, clty) =
                self.check_expr(&ei.cond, env, Some(&Ty::Bool), &cur_pc, scope, ret_ctx);
            let cex = self.coerce_expr(
                cex,
                &clty,
                &LTy::new(Ty::Bool, clty.tags.clone()),
                ei.cond.span,
                "`else if` condition",
            );
            cur_pc = cur_pc.union(&clty.tags);
            let mut ei_env = env.clone();
            let (bex, blty) = self.check_block_inner(
                &ei.body,
                &mut ei_env,
                branch_expected.or(out_ty.as_ref()),
                &cur_pc,
                scope,
                ret_ctx,
                tail,
                Vec::new(),
                false,
                "",
            );
            let div = block_ends_diverging(&ei.body);
            let env_idx = branch_envs.len();
            branch_envs.push(ei_env);
            all_tags = all_tags.union(&cur_pc).union(&blty.tags);
            if out_ty.is_none() && !div {
                out_ty = Some(blty.ty.clone());
            }
            arms.push((cex, bex, blty, div, env_idx, cur_pc.clone()));
        }

        let (mut acc_else, else_lty, else_div, else_env_idx) = if let Some(eb) = else_body {
            let mut else_env = env.clone();
            let (eex, elty) = self.check_block_inner(
                &eb.body,
                &mut else_env,
                branch_expected.or(out_ty.as_ref()),
                &cur_pc,
                scope,
                ret_ctx,
                tail,
                Vec::new(),
                false,
                "",
            );
            let div = block_ends_diverging(&eb.body);
            let env_idx = branch_envs.len();
            branch_envs.push(else_env);
            all_tags = all_tags.union(&elty.tags);
            if out_ty.is_none() && !div {
                out_ty = Some(elty.ty.clone());
            }
            (eex, elty, div, env_idx)
        } else {
            let env_idx = branch_envs.len();
            branch_envs.push(env.clone());
            let unit_branch = if state_vars.is_empty() {
                ExecExpr::Lit(Literal::Unit)
            } else {
                build_val_and_var_tuple(ExecExpr::Lit(Literal::Unit), state_vars)
            };
            (
                unit_branch,
                LTy::new(Ty::Unit, cur_pc.clone()),
                false,
                env_idx,
            )
        };

        let resolved_ty = match (branch_expected, out_ty) {
            (Some(ty @ Ty::Option(_)), Some(_)) => ty.clone(),
            (_, out_ty) => out_ty.unwrap_or(Ty::Unit),
        };
        // When returning a state tuple across branches in Core IR, ensure every non-diverging
        // branch tuple carries identical merged element `LTy.tags` so `t_lty.ty == e_lty.ty`.
        if !state_vars.is_empty() {
            let merged_val_lty = LTy::new(resolved_ty.clone(), all_tags.clone());
            let merged_var_ltys = compute_merged_var_ltys(env, state_vars, branch_envs, &cur_pc);
            if !else_div {
                acc_else = self.harmonize_state_tuple_branch(
                    acc_else,
                    &else_lty,
                    &branch_envs[else_env_idx],
                    &cur_pc,
                    state_vars,
                    &merged_val_lty,
                    &merged_var_ltys,
                    cond.span,
                );
            }
            while let Some((cex, mut tex, tlty, div, eidx, arm_pc)) = arms.pop() {
                if !div {
                    tex = self.harmonize_state_tuple_branch(
                        tex,
                        &tlty,
                        &branch_envs[eidx],
                        &arm_pc,
                        state_vars,
                        &merged_val_lty,
                        &merged_var_ltys,
                        cond.span,
                    );
                }
                acc_else = ExecExpr::IfE {
                    cond: Box::new(cex),
                    then_br: Box::new(tex),
                    else_br: Box::new(acc_else),
                };
            }
        } else {
            let check_branch_compat = else_body.is_some() && !matches!(expected, Some(Ty::Unit));
            if else_body.is_none() && !else_div && else_lty.ty != Ty::Unit {
                acc_else = self.discard_branch_to_unit(acc_else, else_lty);
            } else if check_branch_compat && !else_div && else_lty.ty != resolved_ty {
                let target_lty = LTy::new(resolved_ty.clone(), all_tags.clone());
                let eb_span = else_body.as_ref().map_or(cond.span, |eb| eb.else_kw);
                acc_else = self.coerce_expr(
                    acc_else,
                    &else_lty,
                    &target_lty,
                    eb_span,
                    "`if` else branch",
                );
            }
            while let Some((cex, mut tex, tlty, div, _, _)) = arms.pop() {
                if else_body.is_none() && !div && tlty.ty != Ty::Unit {
                    tex = self.discard_branch_to_unit(tex, tlty);
                } else if check_branch_compat && !div && tlty.ty != resolved_ty {
                    let target_lty = LTy::new(resolved_ty.clone(), all_tags.clone());
                    tex = self.coerce_expr(tex, &tlty, &target_lty, cond.span, "`if` branch");
                }
                acc_else = ExecExpr::IfE {
                    cond: Box::new(cex),
                    then_br: Box::new(tex),
                    else_br: Box::new(acc_else),
                };
            }
        }

        (acc_else, LTy::new(resolved_ty, all_tags))
    }

    fn discard_branch_to_unit(&mut self, mut br_ex: ExecExpr, br_lty: LTy) -> ExecExpr {
        let tmp = self.fresh("seq");
        if expr_has_any_jump(&br_ex) {
            let cont = self.fresh("cont");
            rewrite_tail_to_jump(&mut br_ex, &cont);
            ExecExpr::Join {
                label: cont,
                params: vec![(tmp, br_lty)],
                rhs: Box::new(ExecExpr::Lit(Literal::Unit)),
                body: Box::new(br_ex),
            }
        } else {
            ExecExpr::LetE {
                name: tmp,
                lty: br_lty,
                bound: Box::new(br_ex),
                body: Box::new(ExecExpr::Lit(Literal::Unit)),
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "state tuple harmonization needs branch pc, env, and merged target element types"
    )]
    fn harmonize_state_tuple_branch(
        &mut self,
        mut br_ex: ExecExpr,
        br_val_lty: &LTy,
        br_env: &HashMap<Ident, VarBinding>,
        branch_pc: &TagSet,
        state_vars: &[Ident],
        merged_val_lty: &LTy,
        merged_var_ltys: &[LTy],
        span: Span,
    ) -> ExecExpr {
        let actual_val_lty = br_val_lty.add_tags(branch_pc);
        let mut needs_widen = actual_val_lty != *merged_val_lty;
        let mut br_tup_ltys = Vec::with_capacity(1 + state_vars.len());
        br_tup_ltys.push(actual_val_lty);
        for (v, target_lty) in state_vars.iter().zip(merged_var_ltys) {
            let cur_lty = br_env
                .get(v)
                .map_or_else(|| target_lty.clone(), |b| b.lty.add_tags(branch_pc));
            if cur_lty != *target_lty {
                needs_widen = true;
            }
            br_tup_ltys.push(cur_lty);
        }
        if !needs_widen {
            return br_ex;
        }
        let tup_tmp = self.fresh("br_tup");
        let mut proj_names = Vec::with_capacity(1 + state_vars.len());
        let val_name = self.fresh("br_el");
        proj_names.push((val_name, merged_val_lty.clone()));
        for target_lty in merged_var_ltys {
            proj_names.push((self.fresh("br_el"), target_lty.clone()));
        }
        let mut body = ExecExpr::Tuple(
            proj_names
                .iter()
                .map(|(n, _)| ExecExpr::Var(n.clone()))
                .collect(),
        );
        for (idx, ((el_name, target_lty), actual_lty)) in
            proj_names.into_iter().zip(&br_tup_ltys).enumerate().rev()
        {
            let projection = ExecExpr::Proj {
                tup: Box::new(ExecExpr::Var(tup_tmp.clone())),
                idx: BigInt::from(idx),
            };
            let bound =
                self.coerce_expr(projection, actual_lty, &target_lty, span, "branch result");
            body = ExecExpr::LetE {
                name: el_name,
                lty: target_lty,
                bound: Box::new(bound),
                body: Box::new(body),
            };
        }
        let tup_lty = LTy::new(Ty::Tuple(br_tup_ltys), merged_val_lty.tags.clone());
        if expr_has_any_jump(&br_ex) {
            let cont = self.fresh("br_join");
            rewrite_tail_to_jump(&mut br_ex, &cont);
            ExecExpr::Join {
                label: cont,
                params: vec![(tup_tmp, tup_lty)],
                rhs: Box::new(body),
                body: Box::new(br_ex),
            }
        } else {
            ExecExpr::LetE {
                name: tup_tmp,
                lty: tup_lty,
                bound: Box::new(br_ex),
                body: Box::new(body),
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "case expression groups flat arms, binds pattern vars, propagates scrutinee taint and mutated vars"
    )]
    fn check_case_with_state(
        &mut self,
        scrut: &Expr,
        lines: &[ast::CaseLine],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        expected: Option<&Ty>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
        state_vars: &[Ident],
        arm_envs: &mut Vec<HashMap<Ident, VarBinding>>,
    ) -> (ExecExpr, LTy) {
        let (sex, slty) = self.check_expr(scrut, env, None, pc, scope, ret_ctx);
        let tail = if state_vars.is_empty() {
            BlockTail::Value
        } else {
            BlockTail::ValueAndState(state_vars)
        };

        // Group flat `CaseLine`s into borrowed arms without cloning deep expressions.
        enum CaseArmBody<'b> {
            Inline(&'b Expr),
            Stmts(Vec<&'b Stmt>),
        }
        let mut grouped: Vec<(&Expr, CaseArmBody<'_>)> = Vec::new();
        for line in lines {
            match line {
                ast::CaseLine::ArmHeader { pattern, .. } => {
                    grouped.push((pattern, CaseArmBody::Stmts(Vec::new())));
                }
                ast::CaseLine::ArmInline { pattern, expr, .. } => {
                    grouped.push((pattern, CaseArmBody::Inline(expr)));
                }
                ast::CaseLine::Stmt(st) => {
                    if let Some((_, CaseArmBody::Stmts(body))) = grouped.last_mut() {
                        body.push(st);
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::ParseError,
                                "statement inside `case` must follow a `pattern:` arm header",
                            )
                            .with_span(st.span),
                        );
                    }
                }
            }
        }

        let mut case_pc = pc.union(&slty.tags);
        let mut arm_patterns = Vec::with_capacity(grouped.len());
        for (pat_expr, _) in &grouped {
            let mut arm_env = env.clone();
            let pat = self.check_case_pattern(pat_expr, &slty, &mut arm_env, &mut case_pc);
            arm_patterns.push((pat, arm_env));
        }

        let mut raw_arms: Vec<(ExecPattern, ExecExpr, LTy, bool, usize)> =
            Vec::with_capacity(grouped.len());
        let mut out_ty: Option<Ty> = expected.cloned();
        let mut out_tags = case_pc.clone();

        for ((pat_expr, arm_body), (pat, mut arm_env)) in grouped.into_iter().zip(arm_patterns) {
            let (body_ex, body_lty, arm_diverges) = match arm_body {
                CaseArmBody::Inline(expr) => {
                    let (ex, lty) =
                        self.check_expr(expr, &arm_env, out_ty.as_ref(), &case_pc, scope, ret_ctx);
                    let wrapped = if state_vars.is_empty() {
                        ex
                    } else {
                        build_val_and_var_tuple(ex, state_vars)
                    };
                    (wrapped, lty, false)
                }
                CaseArmBody::Stmts(body_stmts) => {
                    let (ex, lty) = self.check_stmt_refs_inner(
                        &body_stmts,
                        &mut arm_env,
                        out_ty.as_ref(),
                        &case_pc,
                        scope,
                        ret_ctx,
                        tail,
                        Vec::new(),
                        false,
                        "",
                    );
                    let diverges = body_stmts.last().is_some_and(|s| {
                        matches!(
                            s.kind,
                            StmtKind::Return { guard: None, .. }
                                | StmtKind::Break { guard: None, .. }
                                | StmtKind::Continue { guard: None, .. }
                                | StmtKind::Stop(_)
                        )
                    });
                    (ex, lty, diverges)
                }
            };
            let env_idx = arm_envs.len();
            arm_envs.push(arm_env);
            // If an arm jumps away via `return`, its static type is Unit; don't overwrite a real arm type!
            if !arm_diverges {
                if let Some(want) = &out_ty {
                    if !Self::case_arm_types_compatible(want, &body_lty.ty) {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!(
                                    "`case` arms have incompatible types: expected {:?}, found {:?}",
                                    want, body_lty.ty
                                ),
                            )
                            .with_span(pat_expr.span),
                        );
                    } else {
                        out_ty = Some(Self::case_unified_arm_type(want, &body_lty.ty));
                    }
                } else {
                    out_ty = Some(body_lty.ty.clone());
                }
            }
            out_tags = out_tags.union(&body_lty.tags);
            raw_arms.push((pat, body_ex, body_lty, arm_diverges, env_idx));
        }

        let case_patterns: Vec<ExecPattern> =
            raw_arms.iter().map(|(p, _, _, _, _)| p.clone()).collect();
        self.check_case_exhaustiveness(&case_patterns, &slty.ty, span);
        let resolved_ty = out_ty.unwrap_or(Ty::Unit);
        let arms: Vec<ExecCaseArm> = if !state_vars.is_empty() {
            let merged_val_lty = LTy::new(resolved_ty.clone(), out_tags.clone());
            let merged_var_ltys = compute_merged_var_ltys(env, state_vars, arm_envs, &case_pc);
            raw_arms
                .into_iter()
                .map(|(pat, mut body_ex, body_lty, div, eidx)| {
                    if !div {
                        body_ex = self.harmonize_state_tuple_branch(
                            body_ex,
                            &body_lty,
                            &arm_envs[eidx],
                            &case_pc,
                            state_vars,
                            &merged_val_lty,
                            &merged_var_ltys,
                            span,
                        );
                    }
                    ExecCaseArm {
                        pattern: pat,
                        body: body_ex,
                    }
                })
                .collect()
        } else {
            raw_arms
                .into_iter()
                .map(|(pat, body_ex, _, _, _)| ExecCaseArm {
                    pattern: pat,
                    body: body_ex,
                })
                .collect()
        };

        if arms.is_empty() {
            self.diags.push(
                Diagnostic::error(DiagCode::ExhaustivenessError, "`case` has no match arms")
                    .with_span(span),
            );
        }

        (
            ExecExpr::CaseE {
                scrut: Box::new(sex),
                arms,
            },
            LTy::new(resolved_ty, out_tags),
        )
    }

    fn check_case_pattern(
        &mut self,
        pat: &Expr,
        scrut_lty: &LTy,
        arm_env: &mut HashMap<Ident, VarBinding>,
        tested: &mut TagSet,
    ) -> ExecPattern {
        if !matches!(
            pat.kind,
            ExprKind::Underscore | ExprKind::Ident(_) | ExprKind::Tuple(_)
        ) {
            *tested = tested.union(&scrut_lty.tags);
        }
        match &pat.kind {
            ExprKind::Underscore => ExecPattern::Wildcard,
            ExprKind::Ident(n) => {
                arm_env.insert(
                    n.clone(),
                    VarBinding {
                        lty: scrut_lty.clone(),
                        mutable: false,
                    },
                );
                ExecPattern::Bind(n.clone())
            }
            ExprKind::None => {
                if !matches!(scrut_lty.ty, Ty::Option(_)) {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`none` pattern requires an `Option` scrutinee",
                        )
                        .with_span(pat.span),
                    );
                }
                ExecPattern::Ctor {
                    ctor: "None".to_string(),
                    args: Vec::new(),
                }
            }
            ExprKind::CapName(cname) => {
                let fields = self.case_ctor_field_ltys(cname, scrut_lty, pat.span);
                if let Some(fields) = fields
                    && !fields.is_empty()
                {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!(
                                "constructor `{cname}` expects {} field(s), found 0",
                                fields.len()
                            ),
                        )
                        .with_span(pat.span),
                    );
                }
                ExecPattern::Ctor {
                    ctor: cname.clone(),
                    args: Vec::new(),
                }
            }
            ExprKind::Call { callee, args } => {
                let ExprKind::CapName(cname) = &callee.kind else {
                    self.diags.push(
                        Diagnostic::error(DiagCode::TypeError, "unsupported pattern in `case`")
                            .with_span(pat.span),
                    );
                    return ExecPattern::Wildcard;
                };
                let field_ltys = self
                    .case_ctor_field_ltys(cname, scrut_lty, pat.span)
                    .unwrap_or_default();
                if args.len() != field_ltys.len() {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!(
                                "constructor `{cname}` expects {} field(s), found {}",
                                field_ltys.len(),
                                args.len()
                            ),
                        )
                        .with_span(pat.span),
                    );
                }
                let mut pats = Vec::with_capacity(args.len());
                for (i, a) in args.iter().enumerate() {
                    let CallArg::Positional(sub) = a else {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "constructor patterns do not accept named arguments",
                            )
                            .with_span(a.span()),
                        );
                        continue;
                    };
                    let flty = field_ltys
                        .get(i)
                        .cloned()
                        .unwrap_or_else(|| LTy::new(Ty::Unit, scrut_lty.tags.clone()));
                    pats.push(self.check_case_pattern(sub, &flty, arm_env, tested));
                }
                ExecPattern::Ctor {
                    ctor: cname.clone(),
                    args: pats,
                }
            }
            ExprKind::Tuple(items) => {
                let elem_ltys: Vec<LTy> = match &scrut_lty.ty {
                    Ty::Tuple(xs) if xs.len() == items.len() => xs.clone(),
                    Ty::Tuple(xs) => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!(
                                    "tuple pattern has {} element(s), but scrutinee tuple has {}",
                                    items.len(),
                                    xs.len()
                                ),
                            )
                            .with_span(pat.span),
                        );
                        xs.clone()
                    }
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "tuple pattern requires a tuple scrutinee",
                            )
                            .with_span(pat.span),
                        );
                        Vec::new()
                    }
                };
                ExecPattern::Tuple(
                    items
                        .iter()
                        .enumerate()
                        .map(|(i, sub)| {
                            let lty = elem_ltys
                                .get(i)
                                .map(|l| LTy::new(l.ty.clone(), l.tags.union(&scrut_lty.tags)))
                                .unwrap_or_else(|| LTy::new(Ty::Unit, scrut_lty.tags.clone()));
                            self.check_case_pattern(sub, &lty, arm_env, tested)
                        })
                        .collect(),
                )
            }
            ExprKind::List(items) => {
                let elem_lty = match &scrut_lty.ty {
                    Ty::List(el) => LTy::new(el.ty.clone(), el.tags.union(&scrut_lty.tags)),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "list pattern requires a list scrutinee",
                            )
                            .with_span(pat.span),
                        );
                        LTy::new(Ty::Unit, scrut_lty.tags.clone())
                    }
                };
                ExecPattern::List(
                    items
                        .iter()
                        .map(|sub| self.check_case_pattern(sub, &elem_lty, arm_env, tested))
                        .collect(),
                )
            }
            ExprKind::Int(raw) => {
                let v = raw.replace('_', "").parse::<i64>().unwrap_or(0);
                ExecPattern::Lit(Literal::int(v))
            }
            ExprKind::Unary {
                op: UnaryOp::Neg,
                expr: inner,
            } => match &inner.kind {
                ExprKind::Int(raw) => {
                    let v = raw.replace('_', "").parse::<i64>().unwrap_or(0);
                    ExecPattern::Lit(Literal::int(-v))
                }
                ExprKind::Decimal(raw) => {
                    let v = parse_decimal_bigint(raw).unwrap_or(BigInt::ZERO);
                    ExecPattern::Lit(Literal::Decimal(-v))
                }
                _ => {
                    self.diags.push(
                        Diagnostic::error(DiagCode::TypeError, "unsupported pattern in `case`")
                            .with_span(pat.span),
                    );
                    ExecPattern::Wildcard
                }
            },
            ExprKind::Decimal(raw) => {
                let v = parse_decimal_bigint(raw).unwrap_or(BigInt::ZERO);
                ExecPattern::Lit(Literal::Decimal(v))
            }
            ExprKind::Text { value, .. } => ExecPattern::Lit(Literal::Text(value.clone())),
            ExprKind::Bool(b) => ExecPattern::Lit(Literal::Bool(*b)),
            ExprKind::Atom(a) => ExecPattern::Atom(a.clone()),
            ExprKind::Date(raw) => {
                ExecPattern::Lit(Literal::date(parse_iso_date(raw).unwrap_or(0)))
            }
            ExprKind::Timestamp(raw) => {
                ExecPattern::Lit(Literal::timestamp(parse_iso_timestamp(raw).unwrap_or(0)))
            }
            _ => {
                self.diags.push(
                    Diagnostic::error(DiagCode::TypeError, "unsupported pattern in `case`")
                        .with_span(pat.span),
                );
                ExecPattern::Wildcard
            }
        }
    }

    fn case_ctor_field_ltys(
        &mut self,
        cname: &str,
        scrut_lty: &LTy,
        span: Span,
    ) -> Option<Vec<LTy>> {
        match (cname, &scrut_lty.ty) {
            ("None", Ty::Option(_)) => Some(Vec::new()),
            ("Some", Ty::Option(inner)) => Some(vec![LTy::new(
                inner.as_ref().clone(),
                scrut_lty.tags.clone(),
            )]),
            ("Ok", Ty::Result { ok_ty, .. }) => Some(vec![LTy::new(
                ok_ty.as_ref().clone(),
                scrut_lty.tags.clone(),
            )]),
            ("Error", Ty::Result { err_ty, .. }) => Some(vec![LTy::new(
                err_ty.as_ref().clone(),
                scrut_lty.tags.clone(),
            )]),
            ("Err", Ty::Result { .. }) => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`Result` error variant is `Error(...)`, not `Err(...)`",
                    )
                    .with_span(span),
                );
                None
            }
            (_, Ty::Data(dname)) => {
                let found = self
                    .enums
                    .get(dname)
                    .and_then(|d| d.ctors.iter().find(|c| c.name == cname));
                if let Some(c) = found {
                    if !self.enum_fields_visible(dname, cname) {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::ResolveError,
                                format!("constructor `{cname}` is not exposed outside its defining module"),
                            )
                            .with_span(span),
                        );
                        return None;
                    }
                    Some(
                        c.fields
                            .iter()
                            .map(|f| LTy::new(f.ty.clone(), f.tags.union(&scrut_lty.tags)))
                            .collect(),
                    )
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("unknown constructor `{cname}` for scrutinee type `{dname}`"),
                        )
                        .with_span(span),
                    );
                    None
                }
            }
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!("constructor `{cname}` does not match scrutinee type"),
                    )
                    .with_span(span),
                );
                None
            }
        }
    }

    fn case_pattern_is_catchall(pat: &ExecPattern) -> bool {
        match pat {
            ExecPattern::Wildcard | ExecPattern::Bind(_) => true,
            ExecPattern::Tuple(xs) => xs.iter().all(Self::case_pattern_is_catchall),
            _ => false,
        }
    }

    fn case_ctor_is_exhaustive(pat: &ExecPattern, ctor: &str) -> bool {
        match pat {
            ExecPattern::Ctor { ctor: c, args } if c == ctor => {
                args.iter().all(Self::case_pattern_is_catchall)
            }
            _ => false,
        }
    }

    fn check_case_exhaustiveness(&mut self, patterns: &[ExecPattern], scrut_ty: &Ty, span: Span) {
        if patterns.iter().any(Self::case_pattern_is_catchall) {
            return;
        }
        let mut missing: Vec<String> = Vec::new();
        match scrut_ty {
            Ty::Bool => {
                if !patterns
                    .iter()
                    .any(|p| matches!(p, ExecPattern::Lit(Literal::Bool(true))))
                {
                    missing.push("true".to_string());
                }
                if !patterns
                    .iter()
                    .any(|p| matches!(p, ExecPattern::Lit(Literal::Bool(false))))
                {
                    missing.push("false".to_string());
                }
            }
            Ty::Option(_) => {
                if !patterns
                    .iter()
                    .any(|p| Self::case_ctor_is_exhaustive(p, "None"))
                {
                    missing.push("None".to_string());
                }
                if !patterns
                    .iter()
                    .any(|p| Self::case_ctor_is_exhaustive(p, "Some"))
                {
                    missing.push("Some(_)".to_string());
                }
            }
            Ty::Result { .. } => {
                if !patterns
                    .iter()
                    .any(|p| Self::case_ctor_is_exhaustive(p, "Ok"))
                {
                    missing.push("Ok(_)".to_string());
                }
                if !patterns
                    .iter()
                    .any(|p| Self::case_ctor_is_exhaustive(p, "Error"))
                {
                    missing.push("Error(_)".to_string());
                }
            }
            Ty::Data(dname) => {
                if let Some(decl) = self.enums.get(dname) {
                    missing.extend(
                        decl.ctors
                            .iter()
                            .filter(|c| {
                                !patterns
                                    .iter()
                                    .any(|p| Self::case_ctor_is_exhaustive(p, &c.name))
                            })
                            .map(|c| {
                                if c.fields.is_empty() {
                                    c.name.clone()
                                } else {
                                    format!("{}(..)", c.name)
                                }
                            }),
                    );
                }
            }
            _ => {
                missing.push("_ wildcard".to_string());
            }
        }
        if !missing.is_empty() {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::ExhaustivenessError,
                    format!("non-exhaustive `case`: missing {}", missing.join(", ")),
                )
                .with_span(span),
            );
        }
    }

    fn case_arm_types_compatible(want: &Ty, got: &Ty) -> bool {
        want == got
            || matches!((want, got), (Ty::Option(inner), other) if inner.as_ref() == other)
            || matches!((want, got), (other, Ty::Option(inner)) if inner.as_ref() == other)
            || matches!((want, got), (Ty::Option(w), Ty::Option(g)) if w.as_ref() == g.as_ref())
            || matches!(want, Ty::Option(inner) if matches!(inner.as_ref(), Ty::Unit))
            || matches!(got, Ty::Option(inner) if matches!(inner.as_ref(), Ty::Unit))
    }

    fn case_unified_arm_type(want: &Ty, got: &Ty) -> Ty {
        match (want, got) {
            (Ty::Option(inner), other) if inner.as_ref() == other => want.clone(),
            (other, Ty::Option(inner)) if inner.as_ref() == other => got.clone(),
            (Ty::Option(inner), other) if matches!(inner.as_ref(), Ty::Unit) => {
                Ty::Option(Box::new(other.clone()))
            }
            (other, Ty::Option(inner)) if matches!(inner.as_ref(), Ty::Unit) => {
                Ty::Option(Box::new(other.clone()))
            }
            _ => want.clone(),
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "table literal inference resolves column types, nullability, and dynamic cells"
    )]
    fn check_table_lit(
        &mut self,
        headers: &[ast::SpannedName],
        rows: &[Vec<Expr>],
        span: Span,
        env: &HashMap<Ident, VarBinding>,
        expected: Option<&Ty>,
        pc: &TagSet,
        scope: LocalScopeKind,
        ret_ctx: Option<(&str, Option<&Ty>)>,
    ) -> (ExecExpr, LTy) {
        let exp_tt = match expected {
            Some(Ty::Table(tt)) => Some(tt),
            _ => None,
        };
        let ncols = headers.len();
        let mut col_tys: Vec<Option<ScalarTy>> = vec![None; ncols];
        let mut col_has_none: Vec<bool> = vec![false; ncols];
        let mut col_tags: Vec<TagSet> = vec![TagSet::empty(); ncols];
        let mut init_row_tags = TagSet::empty();

        if let Some(ett) = exp_tt {
            init_row_tags = ett.row_tags.clone();
            for (ci, h) in headers.iter().enumerate() {
                if let Some(cs) = ett.find_col(&h.name) {
                    col_tys[ci] = Some(cs.ty.clone());
                    col_tags[ci] = col_tags[ci].union(&cs.tags);
                }
            }
        }

        // First pass: type-check every cell expression and determine unified column ScalarTy.
        let mut cell_exprs: Vec<Vec<(ExecExpr, LTy)>> = Vec::with_capacity(rows.len());
        let mut all_const_lits = true;

        for row in rows {
            if row.len() != ncols {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!(
                            "table literal row has {} cells, expected {ncols}",
                            row.len()
                        ),
                    )
                    .with_span(span),
                );
                continue;
            }
            let mut r_out = Vec::with_capacity(ncols);
            for (ci, cell) in row.iter().enumerate() {
                let hint = col_tys[ci].as_ref().map(|st| match st {
                    ScalarTy::Option(inner) => inner.to_ty(),
                    other => other.to_ty(),
                });
                let (cex, clty) = self.check_expr(cell, env, hint.as_ref(), pc, scope, ret_ctx);
                if !matches!(cex, ExecExpr::Lit(_)) {
                    all_const_lits = false;
                }
                col_tags[ci] = col_tags[ci].union(&self.whole_value_tags(&clty));
                if matches!(cell.kind, ExprKind::None) {
                    col_has_none[ci] = true;
                } else if let Some(st) = clty.ty.to_scalar_ty() {
                    let base_st = match &st {
                        ScalarTy::Option(inner) => {
                            col_has_none[ci] = true;
                            inner.as_ref().clone()
                        }
                        other => other.clone(),
                    };
                    if col_tys[ci].is_none() {
                        col_tys[ci] = Some(base_st);
                    }
                }
                r_out.push((cex, clty));
            }
            cell_exprs.push(r_out);
        }

        let mut cols = Vec::with_capacity(ncols);
        for (ci, h) in headers.iter().enumerate() {
            let mut ty = col_tys[ci].clone().unwrap_or_else(|| {
                if col_has_none[ci] {
                    ScalarTy::Unit
                } else {
                    ScalarTy::Text
                }
            });
            if col_has_none[ci] {
                ty = ensure_option_scalar(&ty);
            }
            cols.push(ColSpec {
                name: h.name.clone(),
                ty,
                tags: col_tags[ci].clone(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            });
        }

        let tt = TableTy {
            cols: cols.clone(),
            row_tags: init_row_tags,
            order_tags: TagSet::empty(),
            grouped_by: None,
            summarized: false,
            distinct_by: None,
        };

        // If all cells are constant literals AND no column needs Option wrapping of a literal,
        // emit a pure Core IR v0.1 `TableLit`!
        let needs_dynamic =
            !all_const_lits || cols.iter().any(|c| c.ty.is_option()) && !rows.is_empty();
        if !needs_dynamic {
            let mut lit_rows = Vec::with_capacity(cell_exprs.len());
            for r in cell_exprs {
                let mut cells = Vec::with_capacity(ncols);
                for (cex, _) in r {
                    if let Some(l) = cex.into_lit() {
                        cells.push(l);
                    }
                }
                lit_rows.push(RowLit { cells });
            }
            return (
                ExecExpr::TableLit {
                    schema: tt.clone(),
                    rows: lit_rows,
                },
                LTy::public(Ty::Table(tt)),
            );
        }

        // Dynamic table builder (wraps non-null cells in `SomeVal` for `T?` columns and evaluates expressions).
        let mut flat_args = Vec::with_capacity(cell_exprs.len() * ncols);
        for r in cell_exprs {
            for (ci, (mut cex, clty)) in r.into_iter().enumerate() {
                if let ScalarTy::Option(inner) = &cols[ci].ty {
                    if matches!(cex, ExecExpr::Lit(Literal::NoneLit(_))) {
                        cex = ExecExpr::Lit(Literal::NoneLit(inner.to_ty()));
                    } else if !clty.ty.is_option() {
                        cex = ExecExpr::Prim {
                            op: ExecPrimOp::Core(PrimOp::SomeVal(inner.to_ty())),
                            args: vec![cex],
                        };
                    }
                }
                flat_args.push(cex);
            }
        }
        (
            ExecExpr::Prim {
                op: ExecPrimOp::TableBuildDynamic(tt.clone()),
                args: flat_args,
            },
            LTy::public(Ty::Table(tt)),
        )
    }

    // -----------------------------------------------------------------------
    // Row Expression Checking (inside `where`, `derive`, `summarize`, `schema where`)
    // -----------------------------------------------------------------------

    #[expect(
        clippy::too_many_arguments,
        reason = "handles built-in row method calls and schema-where shorthands"
    )]
    fn check_row_method_call(
        &mut self,
        re: ExecRowExpr,
        rty: Ty,
        rtags: TagSet,
        member: &str,
        args: &[CallArg],
        call_span: Span,
        recv_span: Span,
        cols: &[ColSpec],
        outer_env: &HashMap<Ident, VarBinding>,
        allow_dot_self: bool,
    ) -> Option<(ExecRowExpr, Ty, TagSet)> {
        if args.is_empty()
            && rty == Ty::Text
            && let Some((op, out_ty)) = text_prop_op(member)
        {
            return Some((
                ExecRowExpr::Prim { op, args: vec![re] },
                out_ty,
                text_prop_tags(member, rtags),
            ));
        }
        if args.is_empty()
            && matches!(member, "ceil" | "floor" | "trunc" | "to_int")
            && let Some((op, out_ty)) = numeric_prop_op(&rty, member)
        {
            return Some((ExecRowExpr::Prim { op, args: vec![re] }, out_ty, rtags));
        }
        if let Some(op) = scalar_stdlib_method(&rty, member) {
            return Some(self.check_row_scalar_stdlib_call(
                op,
                Some((re, rtags)),
                member,
                args,
                call_span,
                cols,
                outer_env,
                allow_dot_self,
            ));
        }
        match member {
            "json_get" | "json_text" => {
                if rty != Ty::Text {
                    self.check_scalar_stdlib_arg_type(&rty, &Ty::Text, recv_span);
                }
                let Some(arg_e) = extract_one_arg(args, "path") else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`.{member}` needs one Text path"),
                        )
                        .with_span(call_span),
                    );
                    return Some((
                        ExecRowExpr::Lit(Literal::Unit),
                        Ty::Option(Box::new(Ty::Text)),
                        rtags,
                    ));
                };
                let (are, aty, atags) =
                    self.check_row_expr(arg_e, cols, outer_env, Some(&Ty::Text), allow_dot_self);
                self.check_scalar_stdlib_arg_type(&aty, &Ty::Text, arg_e.span);
                Some((
                    ExecRowExpr::Prim {
                        op: ExecPrimOp::JsonGet,
                        args: vec![re, are],
                    },
                    Ty::Option(Box::new(Ty::Text)),
                    rtags.union(&atags),
                ))
            }
            "regex_extract" => {
                if args.len() == 2
                    && let (CallArg::Positional(pat_e), CallArg::Positional(grp_e)) =
                        (&args[0], &args[1])
                {
                    let (pre, _, ptags) = self.check_row_expr(
                        pat_e,
                        cols,
                        outer_env,
                        Some(&Ty::Text),
                        allow_dot_self,
                    );
                    let (gre, _, gtags) =
                        self.check_row_expr(grp_e, cols, outer_env, Some(&Ty::Int), allow_dot_self);
                    return Some((
                        ExecRowExpr::Prim {
                            op: ExecPrimOp::RegexExtract,
                            args: vec![re, pre, gre],
                        },
                        Ty::Option(Box::new(Ty::Text)),
                        rtags.union(&ptags).union(&gtags),
                    ));
                }
                Some((
                    ExecRowExpr::Lit(Literal::Unit),
                    Ty::Option(Box::new(Ty::Text)),
                    rtags,
                ))
            }
            "regex_replace" => {
                if args.len() == 2
                    && let (CallArg::Positional(pat_e), CallArg::Positional(rep_e)) =
                        (&args[0], &args[1])
                {
                    let (pre, _, ptags) = self.check_row_expr(
                        pat_e,
                        cols,
                        outer_env,
                        Some(&Ty::Text),
                        allow_dot_self,
                    );
                    let (rre, _, rep_tags) = self.check_row_expr(
                        rep_e,
                        cols,
                        outer_env,
                        Some(&Ty::Text),
                        allow_dot_self,
                    );
                    return Some((
                        ExecRowExpr::Prim {
                            op: ExecPrimOp::RegexReplace,
                            args: vec![re, pre, rre],
                        },
                        Ty::Text,
                        rtags.union(&ptags).union(&rep_tags),
                    ));
                }
                Some((
                    ExecRowExpr::Lit(Literal::Text(String::new())),
                    Ty::Text,
                    rtags,
                ))
            }
            "contains?" | "starts_with?" | "ends_with?" | "matches?" => {
                if rty != Ty::Text {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`.{member}` requires a `Text` receiver, found `{rty:?}`"),
                        )
                        .with_span(recv_span),
                    );
                    return Some((ExecRowExpr::Lit(Literal::Bool(false)), Ty::Bool, rtags));
                }
                let (key, op) = match member {
                    "contains?" => ("sub", ExecPrimOp::Core(PrimOp::ContainsText)),
                    "starts_with?" => ("prefix", ExecPrimOp::StartsWithText),
                    "matches?" => ("pattern", ExecPrimOp::RegexMatch),
                    _ => ("suffix", ExecPrimOp::EndsWithText),
                };
                let Some(arg_e) = extract_one_arg(args, key) else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`Text.{member}` expects 1 `Text` argument (`{key}:`)"),
                        )
                        .with_span(call_span),
                    );
                    return Some((ExecRowExpr::Lit(Literal::Bool(false)), Ty::Bool, rtags));
                };
                let (are, aty, atags) =
                    self.check_row_expr(arg_e, cols, outer_env, Some(&Ty::Text), allow_dot_self);
                if aty != Ty::Text {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`Text.{member}` expects a `Text` argument, found `{aty:?}`"),
                        )
                        .with_span(arg_e.span),
                    );
                }
                Some((
                    ExecRowExpr::Prim {
                        op,
                        args: vec![re, are],
                    },
                    Ty::Bool,
                    rtags.union(&atags),
                ))
            }
            "slice" => {
                if rty != Ty::Text {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`.slice` requires a `Text` receiver, found `{rty:?}`"),
                        )
                        .with_span(recv_span),
                    );
                    return Some((
                        ExecRowExpr::Lit(Literal::Text(String::new())),
                        Ty::Text,
                        rtags,
                    ));
                }
                let Some((start_e, len_e)) = extract_two_args(args, "start", "len") else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`Text.slice` expects `(start: Int, len: Int)`",
                        )
                        .with_span(call_span),
                    );
                    return Some((
                        ExecRowExpr::Lit(Literal::Text(String::new())),
                        Ty::Text,
                        rtags,
                    ));
                };
                let (sre, sty, stags) =
                    self.check_row_expr(start_e, cols, outer_env, Some(&Ty::Int), allow_dot_self);
                let (lre, lty, ltags) =
                    self.check_row_expr(len_e, cols, outer_env, Some(&Ty::Int), allow_dot_self);
                if sty != Ty::Int {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`Text.slice` `start` must be `Int`, found `{sty:?}`"),
                        )
                        .with_span(start_e.span),
                    );
                }
                if lty != Ty::Int {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`Text.slice` `len` must be `Int`, found `{lty:?}`"),
                        )
                        .with_span(len_e.span),
                    );
                }
                Some((
                    ExecRowExpr::Prim {
                        op: ExecPrimOp::SliceText,
                        args: vec![re, sre, lre],
                    },
                    Ty::Text,
                    rtags.union(&stags).union(&ltags),
                ))
            }
            "in?" => {
                let Some(base_ty) = in_list_base_ty(&rty).cloned() else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`.in?(list)` is not supported on receiver type `{rty:?}`"),
                        )
                        .with_span(recv_span),
                    );
                    return Some((ExecRowExpr::Lit(Literal::Bool(false)), Ty::Bool, rtags));
                };
                let Some(list_e) = extract_one_arg(args, "list") else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`.in?(list)` requires 1 `List` argument",
                        )
                        .with_span(call_span),
                    );
                    return Some((ExecRowExpr::Lit(Literal::Bool(false)), Ty::Bool, rtags));
                };
                let exp_list_ty = Ty::List(Box::new(LTy::public(base_ty.clone())));
                let (lre, lty, ltags) = self.check_row_expr(
                    list_e,
                    cols,
                    outer_env,
                    Some(&exp_list_ty),
                    allow_dot_self,
                );
                match &lty {
                    Ty::List(el) if el.ty == base_ty || is_unresolved_list(&lty) => {}
                    other => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!("`.in?` expects `List({base_ty:?})`, found `{other:?}`"),
                            )
                            .with_span(list_e.span),
                        );
                    }
                }
                Some((
                    ExecRowExpr::Prim {
                        op: ExecPrimOp::InList,
                        args: vec![re, lre],
                    },
                    Ty::Bool,
                    rtags.union(&ltags),
                ))
            }
            "clamp" => {
                let Some(op) = clamp_op_for_ty(&rty) else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!(
                                "`.clamp` requires `Int`, `Float`, or `Decimal`, found `{rty:?}`"
                            ),
                        )
                        .with_span(recv_span),
                    );
                    return Some((re, rty, rtags));
                };
                let Some((lo_e, hi_e)) = extract_two_args(args, "lo", "hi") else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`.clamp` expects `(lo, hi)` bounds of the same numeric type",
                        )
                        .with_span(call_span),
                    );
                    return Some((re, rty, rtags));
                };
                let (lo_re, lo_ty, lo_tags) =
                    self.check_row_expr(lo_e, cols, outer_env, Some(&rty), allow_dot_self);
                let (hi_re, hi_ty, hi_tags) =
                    self.check_row_expr(hi_e, cols, outer_env, Some(&rty), allow_dot_self);
                if lo_ty != rty || hi_ty != rty {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`.clamp(lo, hi)` bounds must match receiver type `{rty:?}`"),
                        )
                        .with_span(call_span),
                    );
                }
                Some((
                    ExecRowExpr::Prim {
                        op,
                        args: vec![re, lo_re, hi_re],
                    },
                    rty,
                    rtags.union(&lo_tags).union(&hi_tags),
                ))
            }
            "round_to" => {
                if rty != Ty::Float {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`.round_to` requires a `Float` receiver, found `{rty:?}`"),
                        )
                        .with_span(recv_span),
                    );
                    return Some((re, rty, rtags));
                }
                let (step_opt, half_even) = self.parse_round_to_args(args, call_span);
                let Some(step_e) = step_opt else {
                    return Some((re, Ty::Float, rtags));
                };
                let (sre, sty, stags) =
                    self.check_row_expr(step_e, cols, outer_env, Some(&Ty::Float), allow_dot_self);
                if sty != Ty::Float {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`Float.round_to` `step` must be `Float`, found `{sty:?}`"),
                        )
                        .with_span(step_e.span),
                    );
                }
                let pop = if half_even {
                    ExecPrimOp::RoundToFloatEven
                } else {
                    ExecPrimOp::RoundToFloat
                };
                Some((
                    ExecRowExpr::Prim {
                        op: pop,
                        args: vec![re, sre],
                    },
                    Ty::Float,
                    rtags.union(&stags),
                ))
            }
            "round" => {
                if !matches!(rty, Ty::Float | Ty::Decimal) {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`.round` requires `Float` or `Decimal`, found `{rty:?}`"),
                        )
                        .with_span(recv_span),
                    );
                    return Some((re, rty, rtags));
                }
                let (places_opt, half_even) = self.parse_round_args(args, call_span);
                let (are, _, atags) = if let Some(a0) = places_opt {
                    let (e, ty, tg) =
                        self.check_row_expr(a0, cols, outer_env, Some(&Ty::Int), allow_dot_self);
                    if ty != Ty::Int {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!("`.round` places must be `Int`, found `{ty:?}`"),
                            )
                            .with_span(a0.span),
                        );
                    }
                    (e, ty, tg)
                } else {
                    (
                        ExecRowExpr::Lit(Literal::int(0i64)),
                        Ty::Int,
                        TagSet::empty(),
                    )
                };
                let pop = match (rty == Ty::Decimal, half_even) {
                    (false, false) => ExecPrimOp::RoundFloat,
                    (false, true) => ExecPrimOp::RoundFloatEven,
                    (true, false) => ExecPrimOp::RoundDecimal,
                    (true, true) => ExecPrimOp::RoundDecimalEven,
                };
                Some((
                    ExecRowExpr::Prim {
                        op: pop,
                        args: vec![re, are],
                    },
                    rty,
                    rtags.union(&atags),
                ))
            }
            "in_tz" | "date_in_tz" => {
                let Some(CallArg::Positional(a0)) = args.first() else {
                    return None;
                };
                if rty != Ty::Timestamp {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`.{member}` requires a `Timestamp` receiver"),
                        )
                        .with_span(recv_span),
                    );
                }
                let (are, aty, atags) =
                    self.check_row_expr(a0, cols, outer_env, Some(&Ty::Text), allow_dot_self);
                if aty != Ty::Text {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("`.{member}` expects a `Text` IANA timezone name"),
                        )
                        .with_span(a0.span),
                    );
                }
                let (op, out_ty) = if member == "in_tz" {
                    (ExecPrimOp::InTz, Ty::Text)
                } else {
                    (ExecPrimOp::DateInTz, Ty::Date)
                };
                Some((
                    ExecRowExpr::Prim {
                        op,
                        args: vec![re, are],
                    },
                    out_ty,
                    rtags.union(&atags),
                ))
            }
            "add_days" => {
                if let Some(a0) = extract_one_arg(args, "days") {
                    return Some(self.check_row_date_add_days(
                        re,
                        rty,
                        rtags,
                        recv_span,
                        a0,
                        cols,
                        outer_env,
                        allow_dot_self,
                    ));
                }
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`Date.add_days` expects 1 `Int` argument",
                    )
                    .with_span(call_span),
                );
                Some((re, rty, rtags))
            }
            "at_midnight_in_tz" => {
                if let Some(a0) = extract_one_arg(args, "tz") {
                    return Some(self.check_row_date_midnight_tz(
                        re,
                        rty,
                        rtags,
                        recv_span,
                        a0,
                        cols,
                        outer_env,
                        allow_dot_self,
                    ));
                }
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`Date.at_midnight_in_tz` expects a `Text` IANA timezone name",
                    )
                    .with_span(call_span),
                );
                Some((
                    ExecRowExpr::Lit(Literal::timestamp(0i64)),
                    Ty::Timestamp,
                    rtags,
                ))
            }
            "predict" if rty == Ty::LinearModel => {
                let Some(CallArg::Positional(a0)) = args.first() else {
                    return None;
                };
                let (are, aty, atags) =
                    self.check_row_expr(a0, cols, outer_env, Some(&Ty::Float), allow_dot_self);
                if !matches!(aty, Ty::Int | Ty::Float | Ty::Decimal) {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            "`LinearModel.predict` argument must be `Int`, `Float`, or `Decimal`",
                        )
                        .with_span(a0.span),
                    );
                }
                Some((
                    ExecRowExpr::Prim {
                        op: ExecPrimOp::LinearModelPredict,
                        args: vec![re, are],
                    },
                    Ty::Float,
                    rtags.union(&atags),
                ))
            }
            _ => None,
        }
    }

    fn check_row_expr(
        &mut self,
        expr: &Expr,
        cols: &[ColSpec],
        outer_env: &HashMap<Ident, VarBinding>,
        expected: Option<&Ty>,
        allow_dot_self: bool,
    ) -> (ExecRowExpr, Ty, TagSet) {
        match &expr.kind {
            ExprKind::Int(raw) => {
                let (e, lty) = self.check_int_lit(raw, expected, expr.span);
                let lit = e.into_lit().unwrap_or_else(|| Literal::int(0i64));
                (ExecRowExpr::Lit(lit), lty.ty, TagSet::empty())
            }
            ExprKind::Decimal(raw) => {
                let (e, lty) = self.check_decimal_lit(raw, expected, expr.span);
                let lit = e.into_lit().unwrap_or(Literal::Decimal(BigInt::ZERO));
                (ExecRowExpr::Lit(lit), lty.ty, TagSet::empty())
            }
            ExprKind::Date(raw) => {
                let d = parse_iso_date(raw).unwrap_or(0);
                (
                    ExecRowExpr::Lit(Literal::date(d)),
                    Ty::Date,
                    TagSet::empty(),
                )
            }
            ExprKind::Timestamp(raw) => {
                let ts = parse_iso_timestamp(raw).unwrap_or(0);
                (
                    ExecRowExpr::Lit(Literal::timestamp(ts)),
                    Ty::Timestamp,
                    TagSet::empty(),
                )
            }
            ExprKind::Text { value, .. } => (
                ExecRowExpr::Lit(Literal::Text(value.clone())),
                Ty::Text,
                TagSet::empty(),
            ),
            ExprKind::InterpText { parts, .. } => {
                let mut acc: Option<ExecRowExpr> = None;
                let mut tags = TagSet::empty();
                for part in parts {
                    let piece = match part {
                        ast::InterpPart::Literal { value, .. } => {
                            if value.is_empty() {
                                continue;
                            }
                            ExecRowExpr::Lit(Literal::Text(value.clone()))
                        }
                        ast::InterpPart::Expr(ex) => {
                            let (re, rty, rtags) =
                                self.check_row_expr(ex, cols, outer_env, None, allow_dot_self);
                            tags = tags.union(&rtags);
                            if rty == Ty::Text {
                                re
                            } else {
                                ExecRowExpr::Prim {
                                    op: ExecPrimOp::ValToText,
                                    args: vec![re],
                                }
                            }
                        }
                    };
                    acc = Some(match acc {
                        None => piece,
                        Some(prev) => ExecRowExpr::Prim {
                            op: ExecPrimOp::Core(PrimOp::ConcatText),
                            args: vec![prev, piece],
                        },
                    });
                }
                (
                    acc.unwrap_or_else(|| ExecRowExpr::Lit(Literal::Text(String::new()))),
                    Ty::Text,
                    tags,
                )
            }
            ExprKind::Atom(a) => (
                ExecRowExpr::Lit(Literal::Text(format!(":{a}"))),
                Ty::Text,
                TagSet::empty(),
            ),
            ExprKind::Bool(b) => (
                ExecRowExpr::Lit(Literal::Bool(*b)),
                Ty::Bool,
                TagSet::empty(),
            ),
            ExprKind::None => {
                let inner = match expected {
                    Some(Ty::Option(t)) => t.as_ref().clone(),
                    _ => Ty::Unit,
                };
                (
                    ExecRowExpr::Lit(Literal::NoneLit(inner.clone())),
                    Ty::Option(Box::new(inner)),
                    TagSet::empty(),
                )
            }
            ExprKind::List(elems) => {
                let exp_elem = match expected {
                    Some(Ty::List(el)) => Some(el.as_ref().clone()),
                    _ => None,
                };
                if elems.is_empty() {
                    let elem_lty = exp_elem.unwrap_or_else(|| {
                        LTy::public(Ty::Data(TY_UNRESOLVED_LIST_ELEM.to_string()))
                    });
                    return (
                        ExecRowExpr::Prim {
                            op: ExecPrimOp::Core(PrimOp::ListLit(elem_lty.clone())),
                            args: Vec::new(),
                        },
                        Ty::List(Box::new(elem_lty)),
                        TagSet::empty(),
                    );
                }
                let mut res = Vec::with_capacity(elems.len());
                let mut inferred_elem: Option<LTy> = exp_elem;
                let mut tags = TagSet::empty();
                for e in elems {
                    let hint = inferred_elem.as_ref().map(|l| &l.ty);
                    let (ere, ety, etags) =
                        self.check_row_expr(e, cols, outer_env, hint, allow_dot_self);
                    tags = tags.union(&etags);
                    inferred_elem = Some(match inferred_elem {
                        None => LTy::new(ety, etags),
                        Some(prev) => {
                            if prev.ty != ety {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::TypeError,
                                        format!(
                                            "list elements must share type `{:?}`, found `{:?}`",
                                            prev.ty, ety
                                        ),
                                    )
                                    .with_span(e.span),
                                );
                            }
                            LTy::new(prev.ty, prev.tags.union(&etags))
                        }
                    });
                    res.push(ere);
                }
                let el = inferred_elem.unwrap_or_else(|| LTy::public(Ty::Unit));
                (
                    ExecRowExpr::Prim {
                        op: ExecPrimOp::Core(PrimOp::ListLit(el.clone())),
                        args: res,
                    },
                    Ty::List(Box::new(el)),
                    tags,
                )
            }
            ExprKind::DotSelf => {
                if allow_dot_self && let Some(sc) = cols.iter().find(|c| c.name == "__self") {
                    return (
                        ExecRowExpr::Col("__self".to_string()),
                        sc.ty.to_ty(),
                        sc.tags.clone(),
                    );
                }
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`.` is only valid inside a `schema where` or `promise` clause",
                    )
                    .with_span(expr.span),
                );
                (ExecRowExpr::Lit(Literal::Unit), Ty::Unit, TagSet::empty())
            }
            ExprKind::DotField(m) => {
                // Inside `schema where`, `.empty?` means `.__self.empty?`!
                if allow_dot_self
                    && let Some(sc) = cols.iter().find(|c| c.name == "__self")
                    && let Some((re, ty)) = row_property(
                        ExecRowExpr::Col("__self".to_string()),
                        &sc.ty.to_ty(),
                        &m.name,
                    )
                {
                    return (re, ty, sc.tags.clone());
                }
                if let Some(c) = cols.iter().find(|c| c.name == m.name) {
                    (
                        ExecRowExpr::Col(c.name.clone()),
                        c.ty.to_ty(),
                        c.tags.clone(),
                    )
                } else {
                    self.unknown_column(
                        format!("unknown column `.{}` in row expression", m.name),
                        &m.name,
                        cols,
                        m.span,
                    );
                    (ExecRowExpr::Lit(Literal::Unit), Ty::Unit, TagSet::empty())
                }
            }
            ExprKind::Ident(name) => {
                if let Some(b) = outer_env.get(name) {
                    (
                        ExecRowExpr::OuterVar(name.clone()),
                        b.lty.ty.clone(),
                        self.whole_value_tags(&b.lty),
                    )
                } else if let Some(const_name) = self.resolve_scoped_const_name(name)
                    && let Some(c) = self.consts.get(&const_name)
                {
                    (
                        ExecRowExpr::ConstRef(const_name.clone()),
                        c.lty.ty.clone(),
                        self.whole_value_tags(&c.lty),
                    )
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::ResolveError,
                            format!("unknown variable `{name}` in row expression (use `.{name}` for a column)"),
                        )
                        .with_span(expr.span),
                    );
                    (ExecRowExpr::Lit(Literal::Unit), Ty::Unit, TagSet::empty())
                }
            }
            ExprKind::Paren(inner) => {
                self.check_row_expr(inner, cols, outer_env, expected, allow_dot_self)
            }
            ExprKind::Unary { op, expr: inner } => {
                let (re, rty, rtags) =
                    self.check_row_expr(inner, cols, outer_env, expected, allow_dot_self);
                let (pop, out_ty) = match op {
                    UnaryOp::Not => (ExecPrimOp::Core(PrimOp::NotBool), Ty::Bool),
                    UnaryOp::Neg => match rty {
                        Ty::Decimal => (ExecPrimOp::Core(PrimOp::NegDec), Ty::Decimal),
                        Ty::Float => (ExecPrimOp::NegFloat, Ty::Float),
                        _ => (ExecPrimOp::Core(PrimOp::NegInt), Ty::Int),
                    },
                    UnaryOp::Try => {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`try` is not allowed inside a pure row expression",
                            )
                            .with_span(expr.span),
                        );
                        return (re, rty, rtags);
                    }
                };
                (
                    ExecRowExpr::Prim {
                        op: pop,
                        args: vec![re],
                    },
                    out_ty,
                    rtags,
                )
            }
            ExprKind::Binary { op, lhs, rhs } => {
                if *op == BinOp::Is {
                    let (lre, lty, ltags) =
                        self.check_row_expr(lhs, cols, outer_env, None, allow_dot_self);
                    let rhs_name = match &rhs.kind {
                        ExprKind::None => Some("None".to_string()),
                        ExprKind::CapName(n) | ExprKind::Ident(n) => Some(n.clone()),
                        _ => None,
                    };
                    let Some(name) = rhs_name else {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "right side of `is` must be a type or variant name",
                            )
                            .with_span(rhs.span),
                        );
                        return (ExecRowExpr::Lit(Literal::Bool(false)), Ty::Bool, ltags);
                    };
                    let variant = match (name.as_str(), &lty) {
                        ("None" | "Some", Ty::Option(_)) => Some(name.clone()),
                        ("Ok" | "Error", Ty::Result { .. }) => Some(name.clone()),
                        (_, Ty::Data(dname))
                            if self
                                .enums
                                .get(dname)
                                .is_some_and(|d| d.ctors.iter().any(|c| c.name == name)) =>
                        {
                            Some(name.clone())
                        }
                        _ => None,
                    };
                    if let Some(variant) = variant {
                        return (
                            ExecRowExpr::Prim {
                                op: ExecPrimOp::IsVariant(variant),
                                args: vec![lre],
                            },
                            Ty::Bool,
                            ltags,
                        );
                    }
                    let type_matches = match name.as_str() {
                        "Int" => matches!(lty, Ty::Int),
                        "Decimal" => matches!(lty, Ty::Decimal),
                        "Float" => matches!(lty, Ty::Float),
                        "Text" => matches!(lty, Ty::Text),
                        "Bool" => matches!(lty, Ty::Bool),
                        "Date" => matches!(lty, Ty::Date),
                        "Timestamp" => matches!(lty, Ty::Timestamp),
                        "Duration" => matches!(lty, Ty::Duration),
                        "Bytes" => matches!(lty, Ty::Bytes),
                        "List" => matches!(lty, Ty::List(_)),
                        "Map" => matches!(lty, Ty::Map { .. }),
                        "Table" => matches!(lty, Ty::Table(_)),
                        "Option" => matches!(lty, Ty::Option(_)),
                        "Result" => matches!(lty, Ty::Result { .. }),
                        other => matches!(&lty, Ty::Data(dname) if dname == other),
                    };
                    let known_type = matches!(
                        name.as_str(),
                        "Int"
                            | "Decimal"
                            | "Float"
                            | "Text"
                            | "Bool"
                            | "Date"
                            | "Timestamp"
                            | "Duration"
                            | "Bytes"
                            | "List"
                            | "Map"
                            | "Table"
                            | "Option"
                            | "Result"
                    ) || self.enums.contains_key(&name)
                        || self.structs.contains_key(&name)
                        || self.schemas.contains_key(&name);
                    if !known_type {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!("unknown type or variant `{name}` on right side of `is`"),
                            )
                            .with_span(rhs.span),
                        );
                    }
                    return (
                        ExecRowExpr::Lit(Literal::Bool(type_matches)),
                        Ty::Bool,
                        ltags,
                    );
                }
                if *op == BinOp::Coalesce {
                    let (lre, lty, ltags) =
                        self.check_row_expr(lhs, cols, outer_env, None, allow_dot_self);
                    let inner = match &lty {
                        Ty::Option(t) => t.as_ref().clone(),
                        other => other.clone(),
                    };
                    let (rre, _, rtags) =
                        self.check_row_expr(rhs, cols, outer_env, Some(&inner), allow_dot_self);
                    return (
                        ExecRowExpr::Coalesce {
                            opt_expr: Box::new(lre),
                            default_expr: Box::new(rre),
                        },
                        inner,
                        ltags.union(&rtags),
                    );
                }

                // Iteratively flatten long left-associative binary row expressions in O(1) stack.
                let mut chain: Vec<(BinOp, &Expr)> = Vec::new();
                chain.push((*op, rhs.as_ref()));
                let mut base = lhs.as_ref();
                while let ExprKind::Binary {
                    op: lop,
                    lhs: llhs,
                    rhs: lrhs,
                } = &base.kind
                {
                    if *lop == BinOp::Coalesce {
                        break;
                    }
                    chain.push((*lop, lrhs.as_ref()));
                    base = llhs.as_ref();
                }

                let (mut lre, mut lty, mut ltags) =
                    self.check_row_expr(base, cols, outer_env, None, allow_dot_self);
                let mut lhs_lit_expr: Option<&Expr> = Some(base);

                while let Some((cur_op, cur_rhs)) = chain.pop() {
                    let rhs_hint = match &lty {
                        Ty::Option(inner)
                            if matches!(cur_op, BinOp::Eq | BinOp::Ne)
                                && !matches!(cur_rhs.kind, ExprKind::None) =>
                        {
                            Some(inner.as_ref())
                        }
                        t => Some(t),
                    };
                    let (mut rre, mut rty, rtags) =
                        self.check_row_expr(cur_rhs, cols, outer_env, rhs_hint, allow_dot_self);

                    if lty != rty {
                        let lhs_target = match (&rty, cur_op) {
                            (Ty::Option(inner), BinOp::Eq | BinOp::Ne) => inner.as_ref(),
                            (other, _) => other,
                        };
                        let rhs_target = match (&lty, cur_op) {
                            (Ty::Option(inner), BinOp::Eq | BinOp::Ne) => inner.as_ref(),
                            (other, _) => other,
                        };
                        if let Some(le) = lhs_lit_expr
                            && matches!(lty, Ty::Decimal)
                            && matches!(lhs_target, Ty::Float)
                            && is_numeric_lit(le)
                        {
                            let (e, l) = self.check_decimal_from_expr(le, &Ty::Float);
                            if let Some(lit) = e.into_lit() {
                                lre = ExecRowExpr::Lit(lit);
                                lty = l.ty;
                            }
                        } else if let Some(le) = lhs_lit_expr
                            && matches!(lty, Ty::Int)
                            && matches!(lhs_target, Ty::Decimal | Ty::Float)
                            && is_numeric_lit(le)
                        {
                            let (e, l) = self.check_decimal_from_expr(le, lhs_target);
                            if let Some(lit) = e.into_lit() {
                                lre = ExecRowExpr::Lit(lit);
                                lty = l.ty;
                            }
                        } else if matches!(rty, Ty::Int | Ty::Decimal)
                            && matches!(rhs_target, Ty::Float)
                            && is_numeric_lit(cur_rhs)
                        {
                            let (e, l) = self.check_decimal_from_expr(cur_rhs, &Ty::Float);
                            if let Some(lit) = e.into_lit() {
                                rre = ExecRowExpr::Lit(lit);
                                rty = l.ty;
                            }
                        } else if matches!(rty, Ty::Int)
                            && matches!(rhs_target, Ty::Decimal)
                            && is_numeric_lit(cur_rhs)
                        {
                            let (e, l) = self.check_decimal_from_expr(cur_rhs, &Ty::Decimal);
                            if let Some(lit) = e.into_lit() {
                                rre = ExecRowExpr::Lit(lit);
                                rty = l.ty;
                            }
                        }
                    }

                    if matches!(cur_op, BinOp::Eq | BinOp::Ne) {
                        // Refine untyped `none` (`Option(Unit)`) against concrete `Option(T)` on either side.
                        if matches!(&lty, Ty::Option(li) if matches!(li.as_ref(), Ty::Unit))
                            && matches!(&lre, ExecRowExpr::Lit(Literal::NoneLit(Ty::Unit)))
                            && let Ty::Option(ri) = &rty
                            && !matches!(ri.as_ref(), Ty::Unit)
                        {
                            lre = ExecRowExpr::Lit(Literal::NoneLit(ri.as_ref().clone()));
                            lty = rty.clone();
                        } else if matches!(&rty, Ty::Option(ri) if matches!(ri.as_ref(), Ty::Unit))
                            && matches!(&rre, ExecRowExpr::Lit(Literal::NoneLit(Ty::Unit)))
                            && let Ty::Option(li) = &lty
                            && !matches!(li.as_ref(), Ty::Unit)
                        {
                            rre = ExecRowExpr::Lit(Literal::NoneLit(li.as_ref().clone()));
                            rty = lty.clone();
                        }

                        // Coerce `Option(T) == T` or `T == Option(T)` cleanly inside row expressions.
                        if let Ty::Option(inner) = &lty
                            && **inner == rty
                        {
                            rre = ExecRowExpr::Prim {
                                op: ExecPrimOp::Core(PrimOp::SomeVal(rty.clone())),
                                args: vec![rre],
                            };
                            rty = lty.clone();
                        } else if let Ty::Option(inner) = &rty
                            && **inner == lty
                        {
                            lre = ExecRowExpr::Prim {
                                op: ExecPrimOp::Core(PrimOp::SomeVal(lty.clone())),
                                args: vec![lre],
                            };
                            lty = rty.clone();
                        }
                    }
                    self.check_binary_operands(
                        cur_op,
                        &lty,
                        &rty,
                        lhs_lit_expr,
                        cur_rhs,
                        cur_rhs.span,
                    );
                    let tags = ltags.union(&rtags);
                    let arithmetic_valid = match cur_op {
                        BinOp::Add => matches!(
                            (&lty, &rty),
                            (Ty::Int, Ty::Int)
                                | (Ty::Decimal, Ty::Decimal)
                                | (Ty::Float, Ty::Float)
                                | (Ty::Text, Ty::Text)
                                | (Ty::Option(_), Ty::Text)
                                | (Ty::Text, Ty::Option(_))
                                | (Ty::Date, Ty::Duration)
                                | (Ty::Timestamp, Ty::Duration)
                        ),
                        BinOp::Sub => matches!(
                            (&lty, &rty),
                            (Ty::Int, Ty::Int)
                                | (Ty::Decimal, Ty::Decimal)
                                | (Ty::Float, Ty::Float)
                                | (Ty::Date, Ty::Date)
                                | (Ty::Timestamp, Ty::Timestamp)
                        ),
                        BinOp::Mul | BinOp::Div => matches!(
                            (&lty, &rty),
                            (Ty::Int, Ty::Int)
                                | (Ty::Decimal, Ty::Decimal)
                                | (Ty::Float, Ty::Float)
                        ),
                        BinOp::Mod => matches!((&lty, &rty), (Ty::Int, Ty::Int)),
                        _ => true,
                    };
                    if !arithmetic_valid {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                format!(
                                    "invalid operand types for `{}` in row expression: {:?} and {:?}",
                                    cur_op.as_str(), lty, rty
                                ),
                            )
                            .with_span(cur_rhs.span),
                        );
                    }
                    let (pop, out_ty) = match cur_op {
                        BinOp::And => (ExecPrimOp::Core(PrimOp::AndBool), Ty::Bool),
                        BinOp::Or => (ExecPrimOp::Core(PrimOp::OrBool), Ty::Bool),
                        BinOp::Eq => (ExecPrimOp::Core(PrimOp::Eq), Ty::Bool),
                        BinOp::Ne => (ExecPrimOp::Core(PrimOp::Ne), Ty::Bool),
                        BinOp::Lt => (ExecPrimOp::Core(PrimOp::Lt), Ty::Bool),
                        BinOp::Le => (ExecPrimOp::Core(PrimOp::Le), Ty::Bool),
                        BinOp::Gt => (ExecPrimOp::Core(PrimOp::Gt), Ty::Bool),
                        BinOp::Ge => (ExecPrimOp::Core(PrimOp::Ge), Ty::Bool),
                        BinOp::Add => match (&lty, &rty) {
                            (Ty::Decimal, Ty::Decimal) => {
                                (ExecPrimOp::Core(PrimOp::AddDec), Ty::Decimal)
                            }
                            (Ty::Float, Ty::Float) => (ExecPrimOp::AddFloat, Ty::Float),
                            (Ty::Text, Ty::Text) => {
                                (ExecPrimOp::Core(PrimOp::ConcatText), Ty::Text)
                            }
                            (Ty::Option(inner), Ty::Text) if matches!(inner.as_ref(), Ty::Text) => {
                                (ExecPrimOp::Core(PrimOp::ConcatText), Ty::Text)
                            }
                            (Ty::Text, Ty::Option(inner)) if matches!(inner.as_ref(), Ty::Text) => {
                                (ExecPrimOp::Core(PrimOp::ConcatText), Ty::Text)
                            }
                            (Ty::Date, Ty::Duration) => (
                                scalar_stdlib_prim(ScalarStdlibOp::DateAddDuration),
                                Ty::Date,
                            ),
                            (Ty::Timestamp, Ty::Duration) => {
                                (ExecPrimOp::Core(PrimOp::AddDuration), Ty::Timestamp)
                            }
                            _ => (ExecPrimOp::Core(PrimOp::AddInt), Ty::Int),
                        },
                        BinOp::Sub => match (&lty, &rty) {
                            (Ty::Decimal, Ty::Decimal) => {
                                (ExecPrimOp::Core(PrimOp::SubDec), Ty::Decimal)
                            }
                            (Ty::Float, Ty::Float) => (ExecPrimOp::SubFloat, Ty::Float),
                            (Ty::Date, Ty::Date) => {
                                (scalar_stdlib_prim(ScalarStdlibOp::DateDiff), Ty::Duration)
                            }
                            (Ty::Timestamp, Ty::Timestamp) => {
                                (ExecPrimOp::Core(PrimOp::DiffTimestamp), Ty::Duration)
                            }
                            _ => (ExecPrimOp::Core(PrimOp::SubInt), Ty::Int),
                        },
                        BinOp::Mul => match (&lty, &rty) {
                            (Ty::Decimal, Ty::Decimal) => {
                                (ExecPrimOp::Core(PrimOp::MulDec), Ty::Decimal)
                            }
                            (Ty::Float, Ty::Float) => (ExecPrimOp::MulFloat, Ty::Float),
                            _ => (ExecPrimOp::Core(PrimOp::MulInt), Ty::Int),
                        },
                        BinOp::Div => match (&lty, &rty) {
                            (Ty::Decimal, Ty::Decimal) => {
                                (ExecPrimOp::Core(PrimOp::DivDec), Ty::Decimal)
                            }
                            (Ty::Float, Ty::Float) => (ExecPrimOp::DivFloat, Ty::Float),
                            _ => (ExecPrimOp::Core(PrimOp::DivInt), Ty::Int),
                        },
                        BinOp::Mod => (ExecPrimOp::Core(PrimOp::ModInt), Ty::Int),
                        _ => (ExecPrimOp::Core(PrimOp::Eq), Ty::Bool),
                    };
                    lre = ExecRowExpr::Prim {
                        op: pop,
                        args: vec![lre, rre],
                    };
                    lty = out_ty;
                    ltags = tags;
                    lhs_lit_expr = None;
                }
                (lre, lty, ltags)
            }
            ExprKind::Field { receiver, member } => {
                // Duration literals inside row expressions (`5.minutes`).
                if let Some(us) = eval_const_duration_micros(expr) {
                    return (
                        ExecRowExpr::Lit(Literal::duration(us)),
                        Ty::Duration,
                        TagSet::empty(),
                    );
                }
                let (re, rty, rtags) =
                    self.check_row_expr(receiver, cols, outer_env, None, allow_dot_self);
                if let Some((out_re, out_ty)) = row_property(re, &rty, &member.name) {
                    (out_re, out_ty, rtags)
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("unknown row property `.{}`", member.name),
                        )
                        .with_span(expr.span),
                    );
                    (ExecRowExpr::Lit(Literal::Unit), Ty::Unit, rtags)
                }
            }
            ExprKind::Call { callee, args } => {
                // Shorthand `.contains?("@")`, `.starts_with?(...)`, `.in?(...)`, etc. in `schema where`!
                if allow_dot_self
                    && let ExprKind::DotField(m) = &callee.kind
                    && let Some(sc) = cols.iter().find(|c| c.name == "__self")
                    && let Some(out) = self.check_row_method_call(
                        ExecRowExpr::Col("__self".to_string()),
                        sc.ty.to_ty(),
                        sc.tags.clone(),
                        &m.name,
                        args,
                        expr.span,
                        callee.span,
                        cols,
                        outer_env,
                        allow_dot_self,
                    )
                {
                    return out;
                }
                // Method calls inside row expressions (`.lower`, `.slice`, `.starts_with?`, `.in?`, `.clamp`, etc.).
                if let ExprKind::Field { receiver, member } = &callee.kind {
                    if let Some(ns) = extract_cap_path(receiver) {
                        let imported = self.scoped_namespace(&ns);
                        let namespace = imported.as_deref().unwrap_or(&ns);
                        if imported.as_deref() == Some("Math")
                            && let Some(result) = self.check_row_math(
                                &member.name,
                                args,
                                expr.span,
                                cols,
                                outer_env,
                                allow_dot_self,
                            )
                        {
                            return result;
                        }
                        if let Some(op) = scalar_stdlib_namespace(namespace, &member.name) {
                            if imported.is_none() {
                                self.diags.push(
                                    Diagnostic::error(
                                        DiagCode::ResolveError,
                                        format!("namespace `{ns}` requires an explicit `use`"),
                                    )
                                    .with_span(receiver.span),
                                );
                                return (
                                    ExecRowExpr::Lit(Literal::Unit),
                                    Ty::Unit,
                                    TagSet::empty(),
                                );
                            }
                            return self.check_row_scalar_stdlib_call(
                                op,
                                None,
                                &member.name,
                                args,
                                expr.span,
                                cols,
                                outer_env,
                                allow_dot_self,
                            );
                        }
                    }
                    let (re, rty, rtags) =
                        self.check_row_expr(receiver, cols, outer_env, None, allow_dot_self);
                    if let Some(out) = self.check_row_method_call(
                        re,
                        rty,
                        rtags,
                        &member.name,
                        args,
                        expr.span,
                        receiver.span,
                        cols,
                        outer_env,
                        allow_dot_self,
                    ) {
                        return out;
                    }
                }
                // Free row functions (`date_trunc`, `months_between`, or pure user `fn`).
                if let ExprKind::Ident(fname) = &callee.kind {
                    if fname == "date_trunc"
                        && let [CallArg::Positional(a), CallArg::Positional(b)] = args.as_slice()
                    {
                        let (ea, ta, tga) =
                            self.check_row_expr(a, cols, outer_env, None, allow_dot_self);
                        if let ExprKind::Atom(unit) = &b.kind {
                            let op = if unit == "month" && ta == Ty::Date {
                                ExecPrimOp::Core(PrimOp::DateTruncMonth)
                            } else {
                                ExecPrimOp::DateTruncUnit(unit.clone())
                            };
                            return (ExecRowExpr::Prim { op, args: vec![ea] }, ta, tga);
                        }
                        let (eb, _, tgb) = self.check_row_expr(
                            b,
                            cols,
                            outer_env,
                            Some(&Ty::Duration),
                            allow_dot_self,
                        );
                        return (
                            ExecRowExpr::Prim {
                                op: ExecPrimOp::DateTruncDuration,
                                args: vec![ea, eb],
                            },
                            ta,
                            tga.union(&tgb),
                        );
                    }
                    if (fname == "months_between" || fname == "days_between")
                        && let [CallArg::Positional(a), CallArg::Positional(b)] = args.as_slice()
                    {
                        let (ea, ta, tga) = self.check_row_expr(
                            a,
                            cols,
                            outer_env,
                            Some(&Ty::Date),
                            allow_dot_self,
                        );
                        if ta != Ty::Date {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!("`{fname}` expects `Date` as first argument"),
                                )
                                .with_span(a.span),
                            );
                        }
                        let (eb, tb, tgb) = self.check_row_expr(
                            b,
                            cols,
                            outer_env,
                            Some(&Ty::Date),
                            allow_dot_self,
                        );
                        if tb != Ty::Date {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!("`{fname}` expects `Date` as second argument"),
                                )
                                .with_span(b.span),
                            );
                        }
                        let op = if fname == "months_between" {
                            ExecPrimOp::MonthsBetween
                        } else {
                            ExecPrimOp::DaysBetween
                        };
                        return (
                            ExecRowExpr::Prim {
                                op,
                                args: vec![ea, eb],
                            },
                            Ty::Int,
                            tga.union(&tgb),
                        );
                    }
                    if fname == "add_days"
                        && let (Some(CallArg::Positional(d)), Some(days_e)) = (
                            args.first(),
                            extract_one_arg(&args[1.min(args.len())..], "days"),
                        )
                    {
                        let (re, rty, rtags) = self.check_row_expr(
                            d,
                            cols,
                            outer_env,
                            Some(&Ty::Date),
                            allow_dot_self,
                        );
                        return self.check_row_date_add_days(
                            re,
                            rty,
                            rtags,
                            d.span,
                            days_e,
                            cols,
                            outer_env,
                            allow_dot_self,
                        );
                    }
                    if fname == "at_midnight_in_tz"
                        && let (Some(CallArg::Positional(d)), Some(tz_e)) = (
                            args.first(),
                            extract_one_arg(&args[1.min(args.len())..], "tz"),
                        )
                    {
                        let (re, rty, rtags) = self.check_row_expr(
                            d,
                            cols,
                            outer_env,
                            Some(&Ty::Date),
                            allow_dot_self,
                        );
                        return self.check_row_date_midnight_tz(
                            re,
                            rty,
                            rtags,
                            d.span,
                            tz_e,
                            cols,
                            outer_env,
                            allow_dot_self,
                        );
                    }
                    if (fname == "in_tz" || fname == "date_in_tz")
                        && let [CallArg::Positional(a), CallArg::Positional(z)] = args.as_slice()
                    {
                        let (ea, ta, tga) = self.check_row_expr(
                            a,
                            cols,
                            outer_env,
                            Some(&Ty::Timestamp),
                            allow_dot_self,
                        );
                        if ta != Ty::Timestamp {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!("`{fname}` expects `Timestamp` as first argument"),
                                )
                                .with_span(a.span),
                            );
                        }
                        let (ez, tz, tgz) = self.check_row_expr(
                            z,
                            cols,
                            outer_env,
                            Some(&Ty::Text),
                            allow_dot_self,
                        );
                        if tz != Ty::Text {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!("`{fname}` expects a `Text` IANA timezone name"),
                                )
                                .with_span(z.span),
                            );
                        }
                        let (op, out_ty) = if fname == "in_tz" {
                            (ExecPrimOp::InTz, Ty::Text)
                        } else {
                            (ExecPrimOp::DateInTz, Ty::Date)
                        };
                        return (
                            ExecRowExpr::Prim {
                                op,
                                args: vec![ea, ez],
                            },
                            out_ty,
                            tga.union(&tgz),
                        );
                    }
                    if let Some(resolved_fname) = self.resolve_scoped_fn_name(fname)
                        && let Some(sig) = self.fn_sigs.get(&resolved_fname).cloned()
                    {
                        if !sig.is_pure {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::CapabilityError,
                                    format!("impure function `{fname}` cannot be called inside a pure table pipeline"),
                                )
                                .with_span(expr.span),
                            );
                        }
                        let ret_lty = self
                            .ensure_fn_checked(&resolved_fname)
                            .or(sig.ret)
                            .unwrap_or_else(|| LTy::public(Ty::Unit));
                        if args.len() != sig.params.len() {
                            self.diags.push(
                                Diagnostic::error(
                                    DiagCode::TypeError,
                                    format!(
                                        "pure function `{fname}` expects {} argument(s), found {}",
                                        sig.params.len(),
                                        args.len()
                                    ),
                                )
                                .with_span(expr.span),
                            );
                        }
                        let mut rargs = Vec::with_capacity(args.len());
                        let mut tags = self.whole_value_tags(&ret_lty);
                        for (i, arg) in args.iter().enumerate() {
                            let e = match arg {
                                CallArg::Positional(e) | CallArg::Named { value: e, .. } => e,
                            };
                            let hint = sig.params.get(i).map(|(_, l)| &l.ty);
                            let (are, aty, atags) =
                                self.check_row_expr(e, cols, outer_env, hint, allow_dot_self);
                            if let Some((pn, pl)) = sig.params.get(i) {
                                let compatible = pl.ty == aty
                                    || matches!(&pl.ty, Ty::Option(inner) if inner.as_ref() == &aty)
                                    || matches!((&pl.ty, &aty), (Ty::Option(w), Ty::Option(g)) if w.as_ref() == g.as_ref());
                                if !compatible {
                                    self.diags.push(
                                        Diagnostic::error(
                                            DiagCode::TypeError,
                                            format!(
                                                "pure function `{fname}` argument `{pn}` expects {:?}, found {:?}",
                                                pl.ty, aty
                                            ),
                                        )
                                        .with_span(e.span),
                                    );
                                }
                            }
                            tags = tags.union(&atags);
                            rargs.push(are);
                        }
                        return (
                            ExecRowExpr::CallPure {
                                fn_name: resolved_fname.clone(),
                                args: rargs,
                            },
                            ret_lty.ty,
                            tags,
                        );
                    }
                }
                let mut diag = match &callee.kind {
                    ExprKind::Ident(fname) => Diagnostic::error(
                        DiagCode::TypeError,
                        format!("unsupported call `{fname}(...)` in row expression"),
                    ),
                    _ => {
                        Diagnostic::error(DiagCode::TypeError, "unsupported call in row expression")
                    }
                }
                .with_span(expr.span);
                if let ExprKind::Ident(fname) = &callee.kind {
                    match fname.as_str() {
                        "pseudonymize" => {
                            diag = diag.with_hint(
                                "`pseudonymize` is a table pipeline verb, not a row function; use `|> pseudonymize(.col, key: secret)` instead of calling it inside `derive(...)`",
                            );
                        }
                        "redact" => {
                            diag = diag.with_hint(
                                "`redact` is a table pipeline verb, not a row function; use `|> redact(.col)` instead of calling it inside `derive(...)`",
                            );
                        }
                        "coarsen" => {
                            diag = diag.with_hint(
                                "`coarsen` is a `derive(...)` column declassifier, not a general row expression; write `|> derive(out = coarsen(.col, allow: [...], other: \"...\"))`",
                            );
                        }
                        "dedupe_by" => {
                            diag = diag.with_hint(
                                "`dedupe_by` is a table pipeline verb, not a row function; use `|> dedupe_by(.k, order_by: [desc(.ts)], keep: :first)` instead",
                            );
                        }
                        "suppress_small_groups" => {
                            diag = diag.with_hint(
                                "`suppress_small_groups` is a table pipeline verb, not a row function; pipe it directly after `summarize(...)` as `|> suppress_small_groups(min: k, distinct_by: .id)`",
                            );
                        }
                        "suppress_small_cells" => {
                            diag = diag.with_hint(
                                "`suppress_small_cells` is a table pipeline verb, not a row function; use `|> suppress_small_cells(by: [...], min: k)` instead",
                            );
                        }
                        "shuffle" => {
                            diag = diag.with_hint(
                                "`shuffle` is a table pipeline verb, not a row function; use `|> shuffle(seed: 42)` instead",
                            );
                        }
                        _ => {}
                    }
                }
                self.diags.push(diag);
                (ExecRowExpr::Lit(Literal::Unit), Ty::Unit, TagSet::empty())
            }
            ExprKind::IfInline {
                cond,
                then_expr,
                else_ifs,
                else_expr,
            } => self.check_row_if_inline(
                cond,
                then_expr,
                else_ifs,
                else_expr,
                cols,
                outer_env,
                expected,
                allow_dot_self,
            ),
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "unsupported construct in pure row expression",
                    )
                    .with_span(expr.span),
                );
                (ExecRowExpr::Lit(Literal::Unit), Ty::Unit, TagSet::empty())
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "iterative row-level inline if handles arbitrarily long else-if chains in O(1) stack"
    )]
    fn check_row_if_inline(
        &mut self,
        cond: &Expr,
        then_expr: &Expr,
        else_ifs: &[(Expr, Expr)],
        else_expr: &Expr,
        cols: &[ColSpec],
        outer_env: &HashMap<Ident, VarBinding>,
        expected: Option<&Ty>,
        allow_dot_self: bool,
    ) -> (ExecRowExpr, Ty, TagSet) {
        let mut arms: Vec<(ExecRowExpr, ExecRowExpr, Ty)> = Vec::with_capacity(1 + else_ifs.len());
        let (c0, _, ct0) =
            self.check_row_expr(cond, cols, outer_env, Some(&Ty::Bool), allow_dot_self);
        let (t0, tty, tt0) =
            self.check_row_expr(then_expr, cols, outer_env, expected, allow_dot_self);
        let mut tags = ct0.union(&tt0);
        arms.push((c0, t0, tty.clone()));
        let hint = expected.or_else(|| {
            if matches!(&tty, Ty::Option(inner) if **inner == Ty::Unit) {
                None
            } else {
                Some(&tty)
            }
        });
        for (ec, et) in else_ifs {
            let (cre, _, ctags) =
                self.check_row_expr(ec, cols, outer_env, Some(&Ty::Bool), allow_dot_self);
            let (tre, tre_ty, ttags) =
                self.check_row_expr(et, cols, outer_env, hint, allow_dot_self);
            tags = tags.union(&ctags).union(&ttags);
            arms.push((cre, tre, tre_ty));
        }
        let (mut acc, else_ty, etags) =
            self.check_row_expr(else_expr, cols, outer_env, hint, allow_dot_self);
        tags = tags.union(&etags);

        let any_opt = matches!(tty, Ty::Option(_))
            || arms.iter().any(|(_, _, t)| matches!(t, Ty::Option(_)))
            || matches!(else_ty, Ty::Option(_));
        let concrete_non_opt = std::iter::once(&tty)
            .chain(arms.iter().map(|(_, _, t)| t))
            .chain(std::iter::once(&else_ty))
            .find_map(|t| match t {
                Ty::Option(inner) if **inner != Ty::Unit => Some((**inner).clone()),
                Ty::Option(_) => None,
                other => Some(other.clone()),
            });

        let wrap_opt_branch = |br: ExecRowExpr, br_ty: &Ty, inner: &Ty| -> ExecRowExpr {
            if *br_ty == *inner {
                ExecRowExpr::Prim {
                    op: ExecPrimOp::Core(PrimOp::SomeVal(inner.clone())),
                    args: vec![br],
                }
            } else if matches!(br, ExecRowExpr::Lit(Literal::NoneLit(_))) {
                ExecRowExpr::Lit(Literal::NoneLit(inner.clone()))
            } else {
                br
            }
        };

        let out_ty = if any_opt && let Some(ref inner) = concrete_non_opt {
            acc = wrap_opt_branch(acc, &else_ty, inner);
            while let Some((cre, tre, tre_ty)) = arms.pop() {
                let wrapped = wrap_opt_branch(tre, &tre_ty, inner);
                acc = ExecRowExpr::IfE {
                    cond: Box::new(cre),
                    then_br: Box::new(wrapped),
                    else_br: Box::new(acc),
                };
            }
            Ty::Option(Box::new(inner.clone()))
        } else {
            while let Some((cre, tre, _)) = arms.pop() {
                acc = ExecRowExpr::IfE {
                    cond: Box::new(cre),
                    then_br: Box::new(tre),
                    else_br: Box::new(acc),
                };
            }
            tty
        };
        (acc, out_ty, tags)
    }

    // -----------------------------------------------------------------------
    // Subtyping, Boundary Coercion & Privacy Enforcement
    // -----------------------------------------------------------------------

    fn coerce_expr(
        &mut self,
        expr: ExecExpr,
        actual: &LTy,
        expected: &LTy,
        span: Span,
        context: &str,
    ) -> ExecExpr {
        // Table structural subtyping & boundary coercion:
        // - Width subtyping: `src_tt` may carry extra columns; every column required by `dst_tt`
        //   must be present with compatible scalar type (`T <: T?`, literal `Decimal -> Float`)
        //   and `sc.tags ⊆ dc.tags`.
        // A sensitive schema.lock can introduce arbitrary SQL row sensitivity.
        // It must survive typed boundaries, even when a column has the same tag.
        if let (Ty::Table(src_tt), Ty::Table(dst_tt)) = (&actual.ty, &expected.ty) {
            let allowed_table_tags = dst_tt.total_tags().union(&expected.tags);
            let allowed_outer = dst_tt.row_tags.union(&expected.tags);
            let allowed_rows = if !src_tt.row_tags.is_empty()
                && self
                    .schema_lock
                    .is_some_and(SchemaLockFile::has_sensitive_columns)
            {
                &allowed_outer
            } else {
                &allowed_table_tags
            };
            if !actual.tags.is_subset(&allowed_outer) {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::PrivacyError,
                        format!(
                            "{context}: table sensitivity tags {:?} exceed target {:?}",
                            actual.tags.elems(),
                            allowed_outer.elems()
                        ),
                    )
                    .with_span(span),
                );
            }
            if !src_tt.row_tags.is_subset(allowed_rows) {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::PrivacyError,
                        format!(
                            "{context}: table carries row sensitivity tags {:?} not permitted by expected schema {:?}",
                            src_tt.row_tags.elems(),
                            allowed_rows.elems()
                        ),
                    )
                    .with_span(span),
                );
            }
            if !src_tt.order_tags.is_subset(&allowed_table_tags) {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::PrivacyError,
                        format!(
                            "{context}: table carries order sensitivity tags {:?} not permitted by expected schema {:?}",
                            src_tt.order_tags.elems(),
                            allowed_table_tags.elems()
                        ),
                    )
                    .with_span(span),
                );
            }
            let is_empty_lit =
                matches!(expr, ExecExpr::TableLit { ref rows, .. } if rows.is_empty());
            let exact_layout_match = src_tt.cols.len() == dst_tt.cols.len()
                && src_tt
                    .cols
                    .iter()
                    .zip(&dst_tt.cols)
                    .all(|(s, d)| s.name == d.name && s.ty == d.ty);
            let mut needs_coerce = !exact_layout_match;
            for dc in &dst_tt.cols {
                let Some(sc) = src_tt.find_col(&dc.name) else {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("{context}: table is missing required column `{}`", dc.name),
                        )
                        .with_span(span),
                    );
                    continue;
                };
                let ty_compat = scalar_ty_coercible(&sc.ty, &dc.ty) || is_empty_lit;
                if !ty_compat {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("{context}: incompatible type for column `{}`", dc.name),
                        )
                        .with_span(span),
                    );
                }
                let allowed_col_tags = dc.tags.union(&expected.tags);
                if !sc.tags.is_subset(&allowed_col_tags) {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::PrivacyError,
                            format!(
                                "{context}: column `{}` carries sensitivity tags {:?} not allowed by target {:?}",
                                dc.name,
                                sc.tags.elems(),
                                allowed_col_tags.elems()
                            ),
                        )
                        .with_span(span),
                    );
                }
            }
            if needs_coerce {
                return ExecExpr::Prim {
                    op: ExecPrimOp::TableCoerce(dst_tt.clone()),
                    args: vec![expr],
                };
            }
            needs_coerce = false;
            let _ = needs_coerce;
            return expr;
        }

        // Enforce sensitivity tag non-laundering on outer labels and recursively inside containers.
        let allowed_outer = expected.tags.clone();
        if !actual.tags.is_subset(&allowed_outer) {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::PrivacyError,
                    format!(
                        "{context}: sensitivity tags {:?} exceed target {:?}",
                        actual.tags.elems(),
                        allowed_outer.elems()
                    ),
                )
                .with_span(span),
            );
        }
        self.check_container_tags(
            &actual.ty,
            &expected.ty,
            &actual.tags,
            &allowed_outer,
            span,
            context,
        );

        if let (
            Ty::Fn {
                params: src,
                ret: src_ret,
                ..
            },
            Ty::Fn {
                params: dst,
                pc,
                ret: dst_ret,
            },
        ) = (&actual.ty, &expected.ty)
            && actual.ty != expected.ty
            && self.types_compat_no_diag(&actual.ty, &expected.ty)
        {
            let captured = self.fresh("coerced_fn");
            let params: Vec<_> = dst
                .iter()
                .map(|ty| (self.fresh("fn_arg"), ty.clone()))
                .collect();
            let args = params
                .iter()
                .zip(src)
                .map(|((name, from), to)| {
                    self.coerce_expr(
                        ExecExpr::Var(name.clone()),
                        &from.add_tags(pc),
                        to,
                        span,
                        context,
                    )
                })
                .collect();
            let body = self.coerce_expr(
                ExecExpr::App {
                    fn_expr: Box::new(ExecExpr::Var(captured.clone())),
                    args,
                },
                &src_ret.add_tags(&pc.union(&actual.tags)),
                dst_ret,
                span,
                context,
            );
            return ExecExpr::LetE {
                name: captured,
                lty: actual.clone(),
                bound: Box::new(expr),
                body: Box::new(ExecExpr::Lam {
                    params,
                    pc: pc.clone(),
                    ret: dst_ret.as_ref().clone(),
                    body: Arc::new(body),
                }),
            };
        }

        // Spec-only `Secret.fake(...)` coercion to a named `Secret("...")` parameter.
        if let (Ty::FakeSecret, Ty::Secret(dst_name)) = (&actual.ty, &expected.ty) {
            if let ExecExpr::Host {
                op: ExecHostOp::Core(HostOp::FakeSecret(_)),
                ref args,
            } = expr
            {
                return ExecExpr::Host {
                    op: ExecHostOp::Core(HostOp::FakeSecret(dst_name.clone())),
                    args: args.clone(),
                };
            }
            return ExecExpr::Prim {
                op: ExecPrimOp::RebindFakeSecret(dst_name.clone()),
                args: vec![expr],
            };
        }

        // Spec-only `Https.fake(...)` / `LocalHttp.fake(...)` / `LocalSocket.fake(...)` coercions.
        if let (
            Ty::HttpsAllow {
                host: src_host,
                allows: src_allows,
            },
            Ty::HttpsAllow {
                host: dst_host,
                allows: dst_allows,
            },
        ) = (&actual.ty, &expected.ty)
            && src_host == dst_host
            && src_allows.contains(TAG_FAKE_NET_DEFAULT)
        {
            if let ExecExpr::Host {
                op: ExecHostOp::FakeHttps { ref host, .. },
                ref args,
            } = expr
            {
                return ExecExpr::Host {
                    op: ExecHostOp::FakeHttps {
                        host: host.clone(),
                        allows: dst_allows.clone(),
                    },
                    args: args.clone(),
                };
            }
            return ExecExpr::Host {
                op: ExecHostOp::RebindFakeHttps {
                    host: src_host.clone(),
                    allows: dst_allows.clone(),
                },
                args: vec![expr],
            };
        }
        if let (
            Ty::LocalHttpAllow {
                target: src_tgt,
                allows: src_allows,
            },
            Ty::LocalHttpAllow {
                target: dst_tgt,
                allows: dst_allows,
            },
        ) = (&actual.ty, &expected.ty)
            && src_tgt == dst_tgt
            && src_allows.contains(TAG_FAKE_NET_DEFAULT)
        {
            if let ExecExpr::Host {
                op: ExecHostOp::FakeLocalHttp { ref target, .. },
                ref args,
            } = expr
            {
                return ExecExpr::Host {
                    op: ExecHostOp::FakeLocalHttp {
                        target: target.clone(),
                        allows: dst_allows.clone(),
                    },
                    args: args.clone(),
                };
            }
            return ExecExpr::Host {
                op: ExecHostOp::RebindFakeLocalHttp {
                    target: src_tgt.clone(),
                    allows: dst_allows.clone(),
                },
                args: vec![expr],
            };
        }
        if let (
            Ty::LocalSocketAllow {
                target: src_tgt,
                allows: src_allows,
            },
            Ty::LocalSocketAllow {
                target: dst_tgt,
                allows: dst_allows,
            },
        ) = (&actual.ty, &expected.ty)
            && src_tgt == dst_tgt
            && src_allows.contains(TAG_FAKE_NET_DEFAULT)
        {
            if let ExecExpr::Host {
                op: ExecHostOp::FakeLocalSocket { ref target, .. },
                ref args,
            } = expr
            {
                return ExecExpr::Host {
                    op: ExecHostOp::FakeLocalSocket {
                        target: target.clone(),
                        allows: dst_allows.clone(),
                    },
                    args: args.clone(),
                };
            }
            return ExecExpr::Host {
                op: ExecHostOp::RebindFakeLocalSocket {
                    target: src_tgt.clone(),
                    allows: dst_allows.clone(),
                },
                args: vec![expr],
            };
        }

        // Polymorphic empty literal coercions (`[]`, `{}`, `none`) and `T <: Option(T)` promotion.
        if let Ty::List(d_el) = &expected.ty
            && matches!(
                expr,
                ExecExpr::Prim {
                    op: ExecPrimOp::Core(PrimOp::ListLit(_)),
                    ref args
                } if args.is_empty()
            )
            && is_unresolved_list(&actual.ty)
        {
            return ExecExpr::Prim {
                op: ExecPrimOp::Core(PrimOp::ListLit(d_el.as_ref().clone())),
                args: Vec::new(),
            };
        }
        if let (Ty::Map { val: src_val, .. }, Ty::Map { key, val }) = (&actual.ty, &expected.ty)
            && is_unresolved_empty(&src_val.ty)
        {
            return if matches!(&expr, ExecExpr::Prim {
                op: ExecPrimOp::Core(PrimOp::MapLit { .. }), args
            } if args.is_empty())
            {
                ExecExpr::Prim {
                    op: ExecPrimOp::Core(PrimOp::MapLit {
                        key_lty: key.as_ref().clone(),
                        val_lty: val.as_ref().clone(),
                    }),
                    args: Vec::new(),
                }
            } else {
                surface_type_coerce(expr)
            };
        }
        if let Ty::Option(inner) = &expected.ty {
            if matches!(&actual.ty, Ty::Option(a_in) if is_unresolved_empty(a_in)) {
                return if matches!(expr, ExecExpr::Lit(Literal::NoneLit(_))) {
                    ExecExpr::Lit(Literal::NoneLit(inner.as_ref().clone()))
                } else {
                    surface_type_coerce(expr)
                };
            }
            if self.types_compat_no_diag(&actual.ty, inner) {
                let promoted = ExecExpr::Prim {
                    op: ExecPrimOp::Core(PrimOp::SomeVal(actual.ty.clone())),
                    args: vec![expr],
                };
                return if actual.ty == **inner {
                    promoted
                } else {
                    surface_type_coerce(promoted)
                };
            }
        }

        // Structural type mismatch check (suppress only cascading Unit noise after an earlier error).
        if self.types_compat_no_diag(&actual.ty, &expected.ty) {
            // Core v0.1 accepts widening the outer label, not labels inside a type.
            if actual.ty != expected.ty {
                return surface_type_coerce(expr);
            }
        } else if !((actual.ty == Ty::Unit || expected.ty == Ty::Unit) && !self.diags.is_empty()) {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    format!(
                        "{context}: expected `{:?}`, found `{:?}`",
                        expected.ty, actual.ty
                    ),
                )
                .with_span(span),
            );
        }

        expr
    }

    fn check_container_tags(
        &mut self,
        actual_ty: &Ty,
        expected_ty: &Ty,
        amb_src: &TagSet,
        amb_dst: &TagSet,
        span: Span,
        context: &str,
    ) {
        let emit = |diags: &mut Vec<Diagnostic>, src_tags: &TagSet, dst_tags: &TagSet| {
            if !src_tags.is_subset(dst_tags) {
                diags.push(
                    Diagnostic::error(
                        DiagCode::PrivacyError,
                        format!(
                            "{context}: sensitivity tags {:?} exceed target {:?}",
                            src_tags.elems(),
                            dst_tags.elems()
                        ),
                    )
                    .with_span(span),
                );
            }
        };
        match (actual_ty, expected_ty) {
            (
                Ty::Fn {
                    params: src,
                    pc: src_pc,
                    ret: src_ret,
                },
                Ty::Fn {
                    params: dst,
                    pc: dst_pc,
                    ret: dst_ret,
                },
            ) => {
                emit(&mut self.diags, &dst_pc.union(amb_src), src_pc);
                for (s, d) in src.iter().zip(dst) {
                    emit(&mut self.diags, &d.tags, &s.tags);
                    self.check_container_tags(&d.ty, &s.ty, &d.tags, &s.tags, span, context);
                }
                emit(&mut self.diags, &src_ret.tags, &dst_ret.tags);
                self.check_container_tags(
                    &src_ret.ty,
                    &dst_ret.ty,
                    &src_ret.tags,
                    &dst_ret.tags,
                    span,
                    context,
                );
            }
            (Ty::List(s_el), Ty::List(d_el)) if !matches!(&s_el.ty, Ty::Data(n) if n == TY_UNRESOLVED_LIST_ELEM) =>
            {
                let next_s = s_el.tags.union(amb_src);
                let next_d = d_el.tags.union(amb_dst);
                emit(&mut self.diags, &next_s, &next_d);
                self.check_container_tags(&s_el.ty, &d_el.ty, &next_s, &next_d, span, context);
            }
            (Ty::Map { key: sk, val: sv }, Ty::Map { key: dk, val: dv }) => {
                let sk_tags = sk.tags.union(amb_src);
                let dk_tags = dk.tags.union(amb_dst);
                emit(&mut self.diags, &sk_tags, &dk_tags);
                self.check_container_tags(&sk.ty, &dk.ty, &sk_tags, &dk_tags, span, context);
                let sv_tags = sv.tags.union(amb_src);
                let dv_tags = dv.tags.union(amb_dst);
                emit(&mut self.diags, &sv_tags, &dv_tags);
                self.check_container_tags(&sv.ty, &dv.ty, &sv_tags, &dv_tags, span, context);
            }
            (Ty::Tuple(ss), Ty::Tuple(ds)) if ss.len() == ds.len() => {
                for (s, d) in ss.iter().zip(ds) {
                    let next_s = s.tags.union(amb_src);
                    let next_d = d.tags.union(amb_dst);
                    emit(&mut self.diags, &next_s, &next_d);
                    self.check_container_tags(&s.ty, &d.ty, &next_s, &next_d, span, context);
                }
            }
            (Ty::Option(si), Ty::Option(di)) => {
                self.check_container_tags(si, di, amb_src, amb_dst, span, context);
            }
            (inner_ty, Ty::Option(di)) => {
                self.check_container_tags(inner_ty, di, amb_src, amb_dst, span, context);
            }
            (
                Ty::Result {
                    ok_ty: so,
                    err_ty: se,
                },
                Ty::Result {
                    ok_ty: do_,
                    err_ty: de,
                },
            ) => {
                self.check_container_tags(so, do_, amb_src, amb_dst, span, context);
                self.check_container_tags(se, de, amb_src, amb_dst, span, context);
            }
            (Ty::DynamicTable(st), Ty::DynamicTable(dt))
            | (Ty::Chart(st), Ty::Chart(dt))
            | (Ty::Report(st), Ty::Report(dt))
            | (Ty::Profile(st), Ty::Profile(dt)) => {
                emit(&mut self.diags, &st.union(amb_src), &dt.union(amb_dst));
            }
            (Ty::Table(st), Ty::Table(dt)) => {
                emit(
                    &mut self.diags,
                    &st.row_tags.union(amb_src),
                    &dt.row_tags.union(amb_dst),
                );
                emit(
                    &mut self.diags,
                    &st.order_tags.union(amb_src),
                    &dt.order_tags.union(&dt.row_tags).union(amb_dst),
                );
                for sc in &st.cols {
                    if let Some(dc) = dt.find_col(&sc.name) {
                        emit(
                            &mut self.diags,
                            &sc.tags.union(amb_src),
                            &dc.tags.union(amb_dst),
                        );
                    }
                }
            }
            _ => {}
        }
    }

    fn types_compat_no_diag(&self, actual: &Ty, expected: &Ty) -> bool {
        if actual == expected {
            return true;
        }
        match (actual, expected) {
            (
                Ty::Fn {
                    params: src,
                    ret: src_ret,
                    ..
                },
                Ty::Fn {
                    params: dst,
                    ret: dst_ret,
                    ..
                },
            ) => {
                src.len() == dst.len()
                    && src
                        .iter()
                        .zip(dst)
                        .all(|(s, d)| self.types_compat_no_diag(&d.ty, &s.ty))
                    && self.types_compat_no_diag(&src_ret.ty, &dst_ret.ty)
            }
            (Ty::Option(a), Ty::Option(b)) => self.types_compat_no_diag(a, b),
            (
                Ty::Result {
                    ok_ty: ao,
                    err_ty: ae,
                },
                Ty::Result {
                    ok_ty: bo,
                    err_ty: be,
                },
            ) => self.types_compat_no_diag(ao, bo) && self.types_compat_no_diag(ae, be),
            (Ty::Tuple(sa), Ty::Tuple(sb)) if sa.len() == sb.len() => sa
                .iter()
                .zip(sb)
                .all(|(x, y)| self.types_compat_no_diag(&x.ty, &y.ty)),
            (Ty::List(ea), Ty::List(eb)) => {
                is_unresolved_list(actual)
                    || is_unresolved_list(expected)
                    || self.types_compat_no_diag(&ea.ty, &eb.ty)
            }
            (Ty::Map { key: ka, val: va }, Ty::Map { key: kb, val: vb }) => {
                self.types_compat_no_diag(&ka.ty, &kb.ty)
                    && self.types_compat_no_diag(&va.ty, &vb.ty)
            }
            (Ty::DynamicTable(_), Ty::DynamicTable(_))
            | (Ty::Chart(_), Ty::Chart(_))
            | (Ty::Report(_), Ty::Report(_))
            | (Ty::Profile(_), Ty::Profile(_)) => true,
            (
                Ty::HttpsAllow {
                    host: ha,
                    allows: aa,
                },
                Ty::HttpsAllow { host: hb, .. },
            ) if ha == hb && aa.contains(TAG_FAKE_NET_DEFAULT) => true,
            (
                Ty::LocalHttpAllow {
                    target: ta,
                    allows: aa,
                },
                Ty::LocalHttpAllow { target: tb, .. },
            ) if ta == tb && aa.contains(TAG_FAKE_NET_DEFAULT) => true,
            (
                Ty::LocalSocketAllow {
                    target: ta,
                    allows: aa,
                },
                Ty::LocalSocketAllow { target: tb, .. },
            ) if ta == tb && aa.contains(TAG_FAKE_NET_DEFAULT) => true,
            (Ty::Table(ta), Ty::Table(tb)) => {
                ta.cols.len() == tb.cols.len()
                    && ta
                        .cols
                        .iter()
                        .zip(&tb.cols)
                        .all(|(x, y)| x.name == y.name && x.ty == y.ty)
            }
            _ => false,
        }
    }

    fn whole_value_tags(&self, lty: &LTy) -> TagSet {
        lty.effective_tags()
            .union(&self.data_field_tags(&lty.ty, &mut HashSet::new()))
    }

    fn data_field_tags(&self, ty: &Ty, seen: &mut HashSet<Ident>) -> TagSet {
        match ty {
            Ty::Data(name) if seen.insert(name.clone()) => {
                if let Some(tt) = self.table_row_schemas.get(name) {
                    return tt.total_tags();
                }
                let fields: Vec<&LTy> = match (self.structs.get(name), self.enums.get(name)) {
                    (Some(layout), _) => layout.field_ltys.iter().collect(),
                    (None, Some(decl)) => decl.ctors.iter().flat_map(|c| &c.fields).collect(),
                    (None, None) => Vec::new(),
                };
                TagSet::union_owned(
                    fields
                        .into_iter()
                        .map(|f| f.effective_tags().union(&self.data_field_tags(&f.ty, seen))),
                )
            }
            Ty::Option(inner) => self.data_field_tags(inner, seen),
            Ty::Result { ok_ty, err_ty } => self
                .data_field_tags(ok_ty, seen)
                .union(&self.data_field_tags(err_ty, seen)),
            Ty::Tuple(elems) => {
                TagSet::union_owned(elems.iter().map(|e| self.data_field_tags(&e.ty, seen)))
            }
            Ty::List(elem) => self.data_field_tags(&elem.ty, seen),
            Ty::Map { key, val } => self
                .data_field_tags(&key.ty, seen)
                .union(&self.data_field_tags(&val.ty, seen)),
            _ => TagSet::empty(),
        }
    }

    fn require_spec_scope(&mut self, scope: LocalScopeKind, span: Span, what: &str) {
        if !matches!(scope, LocalScopeKind::Spec) {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::CapabilityError,
                    format!("{what} is a test double and may only be used inside `test`, `examples`, or `promise` blocks"),
                )
                .with_span(span),
            );
        }
    }
}

#[derive(Clone, Copy)]
enum BlockTail<'a> {
    Value,
    StateTuple(&'a [Ident]),
    ValueAndState(&'a [Ident]),
}

fn build_var_tuple(names: &[Ident]) -> ExecExpr {
    ExecExpr::Tuple(names.iter().map(|n| ExecExpr::Var(n.clone())).collect())
}

fn build_val_and_var_tuple(val: ExecExpr, names: &[Ident]) -> ExecExpr {
    let mut elems = Vec::with_capacity(1 + names.len());
    elems.push(val);
    elems.extend(names.iter().map(|n| ExecExpr::Var(n.clone())));
    ExecExpr::Tuple(elems)
}

fn wrap_guard_expr(jmp: ExecExpr, guard: Option<ExecExpr>) -> ExecExpr {
    match guard {
        Some(gex) => ExecExpr::IfE {
            cond: Box::new(gex),
            then_br: Box::new(jmp),
            else_br: Box::new(ExecExpr::Lit(Literal::Unit)),
        },
        None => jmp,
    }
}

fn merge_loop_mut_vars(
    working: &mut HashMap<Ident, VarBinding>,
    body: &HashMap<Ident, VarBinding>,
    state_names: &[Ident],
) -> bool {
    let mut changed = false;
    for name in state_names {
        if let (Some(wb), Some(bb)) = (working.get_mut(name), body.get(name)) {
            let merged = merge_state_lty(&wb.lty, &bb.lty);
            if merged != wb.lty {
                wb.lty = merged;
                changed = true;
            }
        }
    }
    changed
}

fn commit_loop_mut_vars(
    outer: &mut HashMap<Ident, VarBinding>,
    working: &HashMap<Ident, VarBinding>,
    state_names: &[Ident],
) -> Vec<(Ident, LTy)> {
    let mut state_vars = Vec::with_capacity(state_names.len());
    for name in state_names {
        if let (Some(ob), Some(wb)) = (outer.get_mut(name), working.get(name)) {
            ob.lty = wb.lty.clone();
            state_vars.push((name.clone(), ob.lty.clone()));
        }
    }
    state_vars
}

fn merge_branch_mut_vars(
    outer: &mut HashMap<Ident, VarBinding>,
    written: &[Ident],
    branch_envs: &[HashMap<Ident, VarBinding>],
    branch_pc: &TagSet,
) {
    for name in written {
        let Some(ob) = outer.get_mut(name) else {
            continue;
        };
        ob.lty.tags = ob.lty.tags.union(branch_pc);
        for benv in branch_envs {
            if let Some(bb) = benv.get(name) {
                ob.lty = merge_state_lty(&ob.lty, &bb.lty);
            }
        }
    }
}

fn collect_mutated_outer_vars_if(
    then_body: &[Stmt],
    else_ifs: &[ast::ElseIfBranch],
    else_body: Option<&ast::ElseBranch>,
    env: &HashMap<Ident, VarBinding>,
) -> Vec<Ident> {
    let mut work: Vec<&[Stmt]> = Vec::new();
    work.push(then_body);
    for ei in else_ifs {
        work.push(&ei.body);
    }
    if let Some(eb) = else_body {
        work.push(&eb.body);
    }
    collect_mutated_outer_vars_work(work, env)
}

fn collect_mutated_outer_vars_case(
    lines: &[ast::CaseLine],
    env: &HashMap<Ident, VarBinding>,
) -> Vec<Ident> {
    let mut work: Vec<&[Stmt]> = Vec::new();
    for line in lines {
        if let ast::CaseLine::Stmt(st) = line {
            work.push(std::slice::from_ref(st));
        }
    }
    collect_mutated_outer_vars_work(work, env)
}

fn collect_mutated_outer_vars_work(
    mut stmt_slices: Vec<&[Stmt]>,
    env: &HashMap<Ident, VarBinding>,
) -> Vec<Ident> {
    let mut found: HashSet<Ident> = HashSet::new();
    let mut expr_stack: Vec<&Expr> = Vec::new();

    while let Some(stmts) = stmt_slices.pop() {
        for st in stmts {
            match &st.kind {
                StmtKind::Assign { lhs, rhs } => {
                    record_assign_lhs(lhs, env, &mut found);
                    expr_stack.push(rhs);
                }
                StmtKind::Var { value, .. } => expr_stack.push(value),
                StmtKind::Expr(e) | StmtKind::Assert(e) => expr_stack.push(e),
                StmtKind::Return { value, guard } => {
                    if let Some(v) = value {
                        expr_stack.push(v);
                    }
                    if let Some(g) = guard {
                        expr_stack.push(g);
                    }
                }
                StmtKind::Break { guard } | StmtKind::Continue { guard } => {
                    if let Some(g) = guard {
                        expr_stack.push(g);
                    }
                }
                StmtKind::Stop(Some(e)) => expr_stack.push(e),
                StmtKind::Stop(None) => {}
                StmtKind::For { iter, body, .. } => {
                    expr_stack.push(iter);
                    stmt_slices.push(body);
                }
                StmtKind::While { cond, body } => {
                    expr_stack.push(cond);
                    stmt_slices.push(body);
                }
            }
        }
        while let Some(ex) = expr_stack.pop() {
            match &ex.kind {
                ExprKind::IfBlock {
                    then_body,
                    else_ifs,
                    else_body,
                    ..
                } => {
                    stmt_slices.push(then_body);
                    for ei in else_ifs {
                        stmt_slices.push(&ei.body);
                    }
                    if let Some(eb) = else_body {
                        stmt_slices.push(&eb.body);
                    }
                }
                ExprKind::Case { lines, .. } => {
                    for line in lines {
                        if let ast::CaseLine::Stmt(st) = line {
                            stmt_slices.push(std::slice::from_ref(st));
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let mut out: Vec<Ident> = found.into_iter().collect();
    out.sort();
    out
}

fn record_assign_lhs(lhs: &Expr, env: &HashMap<Ident, VarBinding>, found: &mut HashSet<Ident>) {
    match &lhs.kind {
        ExprKind::Ident(name) => {
            if env.get(name).is_some_and(|b| b.mutable) {
                found.insert(name.clone());
            }
        }
        ExprKind::Tuple(elems) => {
            for el in elems {
                record_assign_lhs(el, env, found);
            }
        }
        _ => {}
    }
}

fn list_lookup_type(elem: &Ty) -> Ty {
    match elem {
        Ty::Option(_) => elem.clone(),
        other => Ty::Option(Box::new(other.clone())),
    }
}

fn table_has_columns(actual: &TableTy, required: &TableTy) -> bool {
    required.cols.iter().all(|col| {
        actual
            .find_col(&col.name)
            .is_some_and(|provided| provided.ty == col.ty)
    })
}

fn taint_return_with_pc(mut ret_lty: LTy, arg_tags: &TagSet, pc: &TagSet) -> LTy {
    let extra = arg_tags.union(pc);
    if extra.is_empty() {
        return ret_lty;
    }
    if let Ty::Table(ref mut tt) = ret_lty.ty {
        tt.row_tags = tt.row_tags.union(pc);
        tt.order_tags = tt.order_tags.union(pc);
        ret_lty.tags = ret_lty.tags.union(pc);
    } else {
        ret_lty.tags = ret_lty.tags.union(&extra);
    }
    ret_lty
}

fn block_ends_diverging(stmts: &[Stmt]) -> bool {
    stmts.last().is_some_and(|s| {
        matches!(
            s.kind,
            StmtKind::Return { guard: None, .. } | StmtKind::Stop(_)
        )
    })
}

fn compute_merged_var_ltys(
    outer: &HashMap<Ident, VarBinding>,
    state_vars: &[Ident],
    branch_envs: &[HashMap<Ident, VarBinding>],
    branch_pc: &TagSet,
) -> Vec<LTy> {
    state_vars
        .iter()
        .map(|name| {
            let mut lty = outer
                .get(name)
                .map_or_else(|| LTy::public(Ty::Unit), |b| b.lty.clone());
            lty.tags = lty.tags.union(branch_pc);
            for benv in branch_envs {
                if let Some(bb) = benv.get(name) {
                    lty = merge_state_lty(&lty, &bb.lty);
                }
            }
            lty
        })
        .collect()
}

fn merge_state_lty(a: &LTy, b: &LTy) -> LTy {
    let ty = if is_unresolved_list(&a.ty) && matches!(b.ty, Ty::List(_)) {
        b.ty.clone()
    } else {
        union_ty_tags(&a.ty, &b.ty)
    };
    LTy::new(ty, a.tags.union(&b.tags))
}

/// Iteratively check whether `expr` contains any `ExecExpr::Jump` node.
fn expr_has_any_jump(expr: &ExecExpr) -> bool {
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            ExecExpr::Jump { .. } => return true,
            ExecExpr::LetE { bound, body, .. }
            | ExecExpr::Join {
                rhs: bound, body, ..
            } => {
                stack.push(bound);
                stack.push(body);
            }
            ExecExpr::IfE {
                cond,
                then_br,
                else_br,
            } => {
                stack.push(cond);
                stack.push(then_br);
                stack.push(else_br);
            }
            ExecExpr::CaseE { scrut, arms } => {
                stack.push(scrut);
                for a in arms {
                    stack.push(&a.body);
                }
            }
            ExecExpr::ForLoop {
                iter_expr,
                body,
                after,
                ..
            } => {
                stack.push(iter_expr);
                stack.push(body);
                stack.push(after);
            }
            ExecExpr::WhileLoop {
                cond, body, after, ..
            } => {
                stack.push(cond);
                stack.push(body);
                stack.push(after);
            }
            ExecExpr::App { fn_expr, args } => {
                stack.push(fn_expr);
                stack.extend(args.iter());
            }
            ExecExpr::Call { args, .. }
            | ExecExpr::Tuple(args)
            | ExecExpr::Ctor { args, .. }
            | ExecExpr::Prim { args, .. }
            | ExecExpr::Host { args, .. } => stack.extend(args.iter()),
            ExecExpr::Proj { tup: e, .. }
            | ExecExpr::Assert { cond: e, .. }
            | ExecExpr::Fail(e) => stack.push(e),
            ExecExpr::Stop {
                detail: Some(e), ..
            } => stack.push(e),
            _ => {}
        }
    }
    false
}

/// Iteratively rewrite all non-diverging tail leaves of `expr` into `Jump(cont_lbl, [leaf])`
/// so conditional early exits lower into strict tail-position Core IR `Join` continuations.
fn rewrite_tail_to_jump(expr: &mut ExecExpr, cont_lbl: &str) {
    let mut stack: Vec<&mut ExecExpr> = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            ExecExpr::Jump { .. } | ExecExpr::Stop { .. } | ExecExpr::Fail(_) => {}
            ExecExpr::IfE {
                then_br, else_br, ..
            } => {
                stack.push(then_br.as_mut());
                stack.push(else_br.as_mut());
            }
            ExecExpr::CaseE { arms, .. } => {
                for a in arms {
                    stack.push(&mut a.body);
                }
            }
            ExecExpr::LetE { body, .. } => {
                stack.push(body.as_mut());
            }
            ExecExpr::Join { rhs, body, .. } => {
                stack.push(rhs.as_mut());
                stack.push(body.as_mut());
            }
            ExecExpr::ForLoop { after, .. } | ExecExpr::WhileLoop { after, .. } => {
                stack.push(after.as_mut());
            }
            other => {
                let leaf = std::mem::replace(other, ExecExpr::Lit(Literal::Unit));
                *other = ExecExpr::Jump {
                    label: cont_lbl.to_string(),
                    args: vec![leaf],
                };
            }
        }
    }
}

/// Iteratively collect outer mutable `var` names referenced or assigned inside a lambda body.
fn collect_captured_mut_vars_lambda(
    body: &ast::LambdaBody,
    env: &HashMap<Ident, VarBinding>,
    shadowed: &HashSet<Ident>,
) -> Vec<Ident> {
    let mut found: HashSet<Ident> = HashSet::new();
    let mut expr_stack: Vec<&Expr> = Vec::new();
    let mut stmt_slices: Vec<&[Stmt]> = Vec::new();
    match body {
        ast::LambdaBody::Expr(e) => expr_stack.push(e.as_ref()),
        ast::LambdaBody::Block(stmts) => stmt_slices.push(stmts.as_slice()),
    }

    loop {
        while let Some(stmts) = stmt_slices.pop() {
            for st in stmts {
                match &st.kind {
                    StmtKind::Var { value, .. } => expr_stack.push(value),
                    StmtKind::Assign { lhs, rhs } => {
                        expr_stack.push(lhs);
                        expr_stack.push(rhs);
                    }
                    StmtKind::Assert(e) | StmtKind::Expr(e) => expr_stack.push(e),
                    StmtKind::Return { value, guard } => {
                        if let Some(v) = value {
                            expr_stack.push(v);
                        }
                        if let Some(g) = guard {
                            expr_stack.push(g);
                        }
                    }
                    StmtKind::Break { guard } | StmtKind::Continue { guard } => {
                        if let Some(g) = guard {
                            expr_stack.push(g);
                        }
                    }
                    StmtKind::Stop(Some(e)) => expr_stack.push(e),
                    StmtKind::Stop(None) => {}
                    StmtKind::For { iter, body, .. } => {
                        expr_stack.push(iter);
                        stmt_slices.push(body);
                    }
                    StmtKind::While { cond, body } => {
                        expr_stack.push(cond);
                        stmt_slices.push(body);
                    }
                }
            }
        }
        let Some(ex) = expr_stack.pop() else {
            break;
        };
        match &ex.kind {
            ExprKind::Ident(name) => {
                if !shadowed.contains(name) && env.get(name).is_some_and(|b| b.mutable) {
                    found.insert(name.clone());
                }
            }
            ExprKind::Paren(e) | ExprKind::Unary { expr: e, .. } => expr_stack.push(e),
            ExprKind::Binary { lhs, rhs, .. } => {
                expr_stack.push(lhs);
                expr_stack.push(rhs);
            }
            ExprKind::Field { receiver, .. } => expr_stack.push(receiver),
            ExprKind::Index { target, index } => {
                expr_stack.push(target);
                expr_stack.push(index);
            }
            ExprKind::Tuple(xs) | ExprKind::List(xs) => expr_stack.extend(xs.iter()),
            ExprKind::Map(pairs) => {
                for (k, v) in pairs {
                    expr_stack.push(k);
                    expr_stack.push(v);
                }
            }
            ExprKind::InterpText { parts, .. } => {
                for p in parts {
                    if let ast::InterpPart::Expr(e) = p {
                        expr_stack.push(e);
                    }
                }
            }
            ExprKind::Call { callee, args } => {
                expr_stack.push(callee);
                for a in args {
                    match a {
                        CallArg::Positional(e) | CallArg::Named { value: e, .. } => {
                            expr_stack.push(e);
                        }
                    }
                }
            }
            ExprKind::IfInline {
                cond,
                then_expr,
                else_ifs,
                else_expr,
            } => {
                expr_stack.push(cond);
                expr_stack.push(then_expr);
                for (c, t) in else_ifs {
                    expr_stack.push(c);
                    expr_stack.push(t);
                }
                expr_stack.push(else_expr);
            }
            ExprKind::IfBlock {
                cond,
                then_body,
                else_ifs,
                else_body,
            } => {
                expr_stack.push(cond);
                stmt_slices.push(then_body);
                for ei in else_ifs {
                    expr_stack.push(&ei.cond);
                    stmt_slices.push(&ei.body);
                }
                if let Some(eb) = else_body {
                    stmt_slices.push(&eb.body);
                }
            }
            ExprKind::Case { scrut, lines } => {
                expr_stack.push(scrut);
                for line in lines {
                    match line {
                        ast::CaseLine::ArmHeader { .. } => {}
                        ast::CaseLine::ArmInline { expr, .. } => expr_stack.push(expr),
                        ast::CaseLine::Stmt(st) => stmt_slices.push(std::slice::from_ref(st)),
                    }
                }
            }
            ExprKind::Lambda { body: inner, .. } => match inner {
                ast::LambdaBody::Expr(e) => expr_stack.push(e),
                ast::LambdaBody::Block(ss) => stmt_slices.push(ss),
            },
            ExprKind::TableLit { rows, .. } => {
                for r in rows {
                    expr_stack.extend(r.iter());
                }
            }
            _ => {}
        }
    }

    let mut out: Vec<Ident> = found.into_iter().collect();
    out.sort();
    out
}

enum BlockStep {
    Bind(Ident, LTy, ExecExpr),
    Effect(LTy, ExecExpr),
    Final(ExecExpr),
    Loop(Box<LoopStep>),
}

enum LoopStep {
    For {
        item_var: Ident,
        iter_expr: ExecExpr,
        state_vars: Vec<(Ident, LTy)>,
        body: ExecExpr,
    },
    While {
        cond: ExecExpr,
        state_vars: Vec<(Ident, LTy)>,
        body: ExecExpr,
    },
}

fn expr_jumps_to(expr: &ExecExpr, label: &str) -> bool {
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            ExecExpr::Jump { label: l, args } => {
                if l == label {
                    return true;
                }
                stack.extend(args.iter());
            }
            ExecExpr::LetE { bound, body, .. }
            | ExecExpr::Join {
                rhs: bound, body, ..
            } => {
                stack.push(bound);
                stack.push(body);
            }
            ExecExpr::IfE {
                cond,
                then_br,
                else_br,
            } => {
                stack.push(cond);
                stack.push(then_br);
                stack.push(else_br);
            }
            ExecExpr::CaseE { scrut, arms } => {
                stack.push(scrut);
                for a in arms {
                    stack.push(&a.body);
                }
            }
            ExecExpr::ForLoop {
                iter_expr,
                body,
                after,
                ..
            } => {
                stack.push(iter_expr);
                stack.push(body);
                stack.push(after);
            }
            ExecExpr::WhileLoop {
                cond, body, after, ..
            } => {
                stack.push(cond);
                stack.push(body);
                stack.push(after);
            }
            ExecExpr::App { fn_expr, args } => {
                stack.push(fn_expr);
                stack.extend(args.iter());
            }
            ExecExpr::Call { args, .. }
            | ExecExpr::Tuple(args)
            | ExecExpr::Ctor { args, .. }
            | ExecExpr::Prim { args, .. }
            | ExecExpr::Host { args, .. } => {
                stack.extend(args.iter());
            }
            ExecExpr::Proj { tup: e, .. }
            | ExecExpr::Assert { cond: e, .. }
            | ExecExpr::Fail(e) => stack.push(e),
            ExecExpr::Stop {
                detail: Some(e), ..
            } => stack.push(e),
            _ => {}
        }
    }
    false
}

fn scalar_ty_coercible(src: &ScalarTy, dst: &ScalarTy) -> bool {
    if src == dst {
        return true;
    }
    match (src, dst) {
        (ScalarTy::Option(s), ScalarTy::Option(_)) if matches!(s.as_ref(), ScalarTy::Unit) => true,
        (ScalarTy::Option(s), ScalarTy::Option(d)) => scalar_ty_coercible(s, d),
        (s, ScalarTy::Option(d)) => scalar_ty_coercible(s, d),
        (ScalarTy::Int, ScalarTy::Decimal | ScalarTy::Float)
        | (ScalarTy::Decimal, ScalarTy::Float) => true,
        _ => false,
    }
}

fn expr_to_plan(expr: ExecExpr) -> ExecPlan {
    expr.into_plan()
}

fn upsert_col(cols: &mut Vec<ColSpec>, spec: ColSpec) {
    if let Some(existing) = cols.iter_mut().find(|c| c.name == spec.name) {
        *existing = spec;
    } else {
        cols.push(spec);
    }
}

fn unsummarize(tt: &mut TableTy) {
    if tt.summarized {
        clear_table_grouping(tt);
    }
}

fn clear_table_grouping(tt: &mut TableTy) {
    for c in &mut tt.cols {
        c.agg_kind = AggKind::Raw;
    }
    tt.grouped_by = None;
    tt.summarized = false;
    tt.distinct_by = None;
}

fn preserve_unconsumed_grouping(
    plan: ExecPlan,
    out_tt: &mut TableTy,
    renames: &[(Ident, Ident)],
) -> ExecPlan {
    let Some(old_keys) = out_tt.grouped_by.take() else {
        return plan;
    };
    let mut active_keys: Vec<Ident> = Vec::new();
    for k in &old_keys {
        let mapped = renames
            .iter()
            .find(|(old_n, _)| old_n == k)
            .map_or(k, |(_, new_n)| new_n);
        if out_tt.find_col(mapped).is_some() && !active_keys.contains(mapped) {
            active_keys.push(mapped.clone());
        }
    }
    if active_keys.is_empty() {
        clear_table_grouping(out_tt);
        return plan;
    }
    for c in &mut out_tt.cols {
        c.agg_kind = if active_keys.contains(&c.name) {
            AggKind::GroupKey
        } else {
            AggKind::Raw
        };
    }
    let key_tags = TagSet::union_list(
        active_keys
            .iter()
            .filter_map(|k| out_tt.find_col(k).map(|c| &c.tags)),
    );
    out_tt.row_tags = out_tt.row_tags.union(&key_tags);
    out_tt.grouped_by = Some(active_keys.clone());

    // When `Filter` wraps an immediate `GroupBy` with identical keys, commute them to
    // `GroupBy(Filter(X, pred), keys)` so SQL pushdown pushes both `WHERE` and `GROUP BY`.
    let mut inner_plan = plan;
    if active_keys == old_keys
        && let ExecPlan::Filter { input, .. } = &mut inner_plan
        && let ExecPlan::GroupBy {
            input: gb_in,
            keys: gb_keys,
        } = input.as_mut()
        && *gb_keys == old_keys
    {
        let dummy = Box::new(ExecPlan::SourceExpr(Box::new(ExecExpr::Lit(Literal::Unit))));
        *input = std::mem::replace(gb_in, dummy);
    }
    ExecPlan::GroupBy {
        input: Box::new(inner_plan),
        keys: active_keys,
    }
}

fn distribute_tags_into_container_ty(ty: &Ty, tags: &TagSet) -> Ty {
    if tags.is_empty() {
        return ty.clone();
    }
    match ty {
        Ty::List(el) => Ty::List(Box::new(LTy::new(
            distribute_tags_into_container_ty(&el.ty, tags),
            el.tags.union(tags),
        ))),
        Ty::Map { key, val } => Ty::Map {
            key: Box::new(LTy::new(
                distribute_tags_into_container_ty(&key.ty, tags),
                key.tags.union(tags),
            )),
            val: Box::new(LTy::new(
                distribute_tags_into_container_ty(&val.ty, tags),
                val.tags.union(tags),
            )),
        },
        Ty::Tuple(elems) => Ty::Tuple(
            elems
                .iter()
                .map(|e| {
                    LTy::new(
                        distribute_tags_into_container_ty(&e.ty, tags),
                        e.tags.union(tags),
                    )
                })
                .collect(),
        ),
        Ty::Option(inner) => Ty::Option(Box::new(distribute_tags_into_container_ty(inner, tags))),
        Ty::Result { ok_ty, err_ty } => Ty::Result {
            ok_ty: Box::new(distribute_tags_into_container_ty(ok_ty, tags)),
            err_ty: Box::new(distribute_tags_into_container_ty(err_ty, tags)),
        },
        Ty::DynamicTable(ts) => Ty::DynamicTable(ts.union(tags)),
        Ty::Chart(ts) => Ty::Chart(ts.union(tags)),
        Ty::Report(ts) => Ty::Report(ts.union(tags)),
        Ty::Profile(ts) => Ty::Profile(ts.union(tags)),
        other => other.clone(),
    }
}

fn strip_tags_from_ty(ty: &Ty, allows: &TagSet) -> Ty {
    match ty {
        Ty::Table(tt) => {
            let mut cleared_tt = tt.clone();
            for col in &mut cleared_tt.cols {
                col.tags = col.tags.diff(allows);
            }
            cleared_tt.row_tags = cleared_tt.row_tags.diff(allows);
            cleared_tt.order_tags = cleared_tt.order_tags.diff(allows);
            Ty::Table(cleared_tt)
        }
        Ty::List(el) => Ty::List(Box::new(LTy::new(
            strip_tags_from_ty(&el.ty, allows),
            el.tags.diff(allows),
        ))),
        Ty::Map { key, val } => Ty::Map {
            key: Box::new(LTy::new(
                strip_tags_from_ty(&key.ty, allows),
                key.tags.diff(allows),
            )),
            val: Box::new(LTy::new(
                strip_tags_from_ty(&val.ty, allows),
                val.tags.diff(allows),
            )),
        },
        Ty::Tuple(elems) => Ty::Tuple(
            elems
                .iter()
                .map(|e| LTy::new(strip_tags_from_ty(&e.ty, allows), e.tags.diff(allows)))
                .collect(),
        ),
        Ty::Option(inner) => Ty::Option(Box::new(strip_tags_from_ty(inner, allows))),
        Ty::Result { ok_ty, err_ty } => Ty::Result {
            ok_ty: Box::new(strip_tags_from_ty(ok_ty, allows)),
            err_ty: Box::new(strip_tags_from_ty(err_ty, allows)),
        },
        Ty::DynamicTable(ts) => Ty::DynamicTable(ts.diff(allows)),
        Ty::Chart(ts) => Ty::Chart(ts.diff(allows)),
        Ty::Report(ts) => Ty::Report(ts.diff(allows)),
        Ty::Profile(ts) => Ty::Profile(ts.diff(allows)),
        other => other.clone(),
    }
}

fn collection_op(namespace: &str, method: &str) -> Option<(ExtPrimOp, usize)> {
    use ExtPrimOp::*;
    Some(match (namespace, method) {
        ("Map", "size") => (MapSize, 0),
        ("Map", "has") => (MapHas, 1),
        ("Map", "keys") => (MapKeys, 0),
        ("Map", "values") => (MapValues, 0),
        ("Map", "insert") => (MapInsert, 2),
        ("Map", "remove") => (MapRemove, 1),
        ("Map", "merge") => (MapMerge, 1),
        ("List", "reverse") => (ListReverse, 0),
        ("List", "slice") => (ListSlice, 2),
        ("List", "sort") => (ListSort, 0),
        _ => return None,
    })
}

fn collection_method(ty: &Ty, method: &str) -> Option<(ExtPrimOp, usize)> {
    let namespace = match ty {
        Ty::Map { .. } => "Map",
        Ty::List(_) => "List",
        _ => return None,
    };
    collection_op(namespace, method)
}

fn union_ty_tags(a: &Ty, b: &Ty) -> Ty {
    if a == b {
        return a.clone();
    }
    match (a, b) {
        (Ty::Option(sa), Ty::Option(sb)) => Ty::Option(Box::new(union_ty_tags(sa, sb))),
        (
            Ty::Result {
                ok_ty: ao,
                err_ty: ae,
            },
            Ty::Result {
                ok_ty: bo,
                err_ty: be,
            },
        ) => Ty::Result {
            ok_ty: Box::new(union_ty_tags(ao, bo)),
            err_ty: Box::new(union_ty_tags(ae, be)),
        },
        (Ty::Tuple(sa), Ty::Tuple(sb)) if sa.len() == sb.len() => Ty::Tuple(
            sa.iter()
                .zip(sb)
                .map(|(x, y)| LTy::new(union_ty_tags(&x.ty, &y.ty), x.tags.union(&y.tags)))
                .collect(),
        ),
        (Ty::List(ea), Ty::List(eb)) => Ty::List(Box::new(LTy::new(
            union_ty_tags(&ea.ty, &eb.ty),
            ea.tags.union(&eb.tags),
        ))),
        (Ty::Map { key: ka, val: va }, Ty::Map { key: kb, val: vb }) => Ty::Map {
            key: Box::new(LTy::new(
                union_ty_tags(&ka.ty, &kb.ty),
                ka.tags.union(&kb.tags),
            )),
            val: Box::new(LTy::new(
                union_ty_tags(&va.ty, &vb.ty),
                va.tags.union(&vb.tags),
            )),
        },
        (Ty::DynamicTable(sa), Ty::DynamicTable(sb)) => Ty::DynamicTable(sa.union(sb)),
        (Ty::Chart(sa), Ty::Chart(sb)) => Ty::Chart(sa.union(sb)),
        (Ty::Report(sa), Ty::Report(sb)) => Ty::Report(sa.union(sb)),
        (Ty::Profile(sa), Ty::Profile(sb)) => Ty::Profile(sa.union(sb)),
        (Ty::Table(ta), Ty::Table(tb)) if ta.cols.len() == tb.cols.len() => {
            let cols = ta
                .cols
                .iter()
                .zip(&tb.cols)
                .map(|(ca, cb)| ColSpec {
                    tags: ca.tags.union(&cb.tags),
                    bucketed: ca.bucketed && cb.bucketed,
                    agg_kind: if ca.agg_kind == cb.agg_kind {
                        ca.agg_kind
                    } else {
                        AggKind::Raw
                    },
                    ..ca.clone()
                })
                .collect();
            Ty::Table(TableTy {
                cols,
                row_tags: ta.row_tags.union(&tb.row_tags),
                order_tags: ta.order_tags.union(&tb.order_tags),
                grouped_by: if ta.grouped_by == tb.grouped_by {
                    ta.grouped_by.clone()
                } else {
                    None
                },
                summarized: ta.summarized && tb.summarized && ta.grouped_by == tb.grouped_by,
                distinct_by: if ta.distinct_by == tb.distinct_by {
                    ta.distinct_by.clone()
                } else {
                    None
                },
            })
        }
        _ => a.clone(),
    }
}

fn is_quarantine_bad_row_table(tt: &TableTy) -> bool {
    tt.cols.len() == 5
        && tt.cols[0].name == "line"
        && tt.cols[0].ty == ScalarTy::Int
        && tt.cols[1].name == "column"
        && tt.cols[1].ty == ScalarTy::Text
        && tt.cols[2].name == "error_kind"
        && tt.cols[2].ty == ScalarTy::Text
        && tt.cols[3].name == "raw_value"
        && tt.cols[3].ty == ScalarTy::Text
        && tt.cols[4].name == "raw_line"
        && tt.cols[4].ty == ScalarTy::Text
}

fn for_target_binds(target: &ast::ForTarget, ident: &str) -> bool {
    match target {
        ast::ForTarget::Name(n) => n.name == ident,
        ast::ForTarget::Wildcard(_) => false,
        ast::ForTarget::Tuple(parts, _) => parts.iter().any(|p| for_target_binds(p, ident)),
    }
}

fn assign_lhs_binds(lhs: &Expr, ident: &str) -> bool {
    match &lhs.kind {
        ExprKind::Ident(n) => n == ident,
        ExprKind::Tuple(parts) => parts.iter().any(|p| assign_lhs_binds(p, ident)),
        _ => false,
    }
}

fn stmts_reference_ident(stmts: &[&Stmt], ident: &str) -> bool {
    for st in stmts {
        match &st.kind {
            StmtKind::Var { name, value, .. } => {
                if expr_references_ident(value, ident) {
                    return true;
                }
                if name.name == ident {
                    return false;
                }
            }
            StmtKind::Assign { lhs, rhs } => {
                if expr_references_ident(rhs, ident) {
                    return true;
                }
                if assign_lhs_binds(lhs, ident) {
                    return false;
                }
            }
            StmtKind::Assert(e) | StmtKind::Expr(e) => {
                if expr_references_ident(e, ident) {
                    return true;
                }
            }
            StmtKind::Return { value, guard } => {
                if value
                    .as_ref()
                    .is_some_and(|e| expr_references_ident(e, ident))
                    || guard
                        .as_ref()
                        .is_some_and(|e| expr_references_ident(e, ident))
                {
                    return true;
                }
            }
            StmtKind::Break { guard } | StmtKind::Continue { guard } => {
                if guard
                    .as_ref()
                    .is_some_and(|e| expr_references_ident(e, ident))
                {
                    return true;
                }
            }
            StmtKind::Stop(opt) => {
                if opt
                    .as_ref()
                    .is_some_and(|e| expr_references_ident(e, ident))
                {
                    return true;
                }
            }
            StmtKind::For { target, iter, body } => {
                if expr_references_ident(iter, ident) {
                    return true;
                }
                if !for_target_binds(target, ident) && stmt_slice_references_ident(body, ident) {
                    return true;
                }
            }
            StmtKind::While { cond, body } => {
                if expr_references_ident(cond, ident) || stmt_slice_references_ident(body, ident) {
                    return true;
                }
            }
        }
    }
    false
}

fn stmt_slice_references_ident(stmts: &[Stmt], ident: &str) -> bool {
    let refs: Vec<&Stmt> = stmts.iter().collect();
    stmts_reference_ident(&refs, ident)
}

fn expr_references_ident(expr: &Expr, ident: &str) -> bool {
    match &expr.kind {
        ExprKind::Ident(n) => n == ident,
        ExprKind::Int(_)
        | ExprKind::Decimal(_)
        | ExprKind::Date(_)
        | ExprKind::Timestamp(_)
        | ExprKind::Text { .. }
        | ExprKind::Atom(_)
        | ExprKind::Bool(_)
        | ExprKind::None
        | ExprKind::CapName(_)
        | ExprKind::Underscore
        | ExprKind::DotField(_)
        | ExprKind::DotSelf => false,
        ExprKind::InterpText { parts, .. } => parts.iter().any(|p| match p {
            ast::InterpPart::Literal { .. } => false,
            ast::InterpPart::Expr(e) => expr_references_ident(e, ident),
        }),
        ExprKind::Paren(inner)
        | ExprKind::Unary { expr: inner, .. }
        | ExprKind::Field {
            receiver: inner, ..
        } => expr_references_ident(inner, ident),
        ExprKind::Binary { lhs, rhs, .. }
        | ExprKind::Index {
            target: lhs,
            index: rhs,
        } => expr_references_ident(lhs, ident) || expr_references_ident(rhs, ident),
        ExprKind::Tuple(xs) | ExprKind::List(xs) => {
            xs.iter().any(|x| expr_references_ident(x, ident))
        }
        ExprKind::Map(pairs) => pairs
            .iter()
            .any(|(k, v)| expr_references_ident(k, ident) || expr_references_ident(v, ident)),
        ExprKind::Call { callee, args } => {
            expr_references_ident(callee, ident)
                || args.iter().any(|a| match a {
                    CallArg::Positional(e) | CallArg::Named { value: e, .. } => {
                        expr_references_ident(e, ident)
                    }
                })
        }
        ExprKind::IfInline {
            cond,
            then_expr,
            else_ifs,
            else_expr,
        } => {
            expr_references_ident(cond, ident)
                || expr_references_ident(then_expr, ident)
                || else_ifs.iter().any(|(c, t)| {
                    expr_references_ident(c, ident) || expr_references_ident(t, ident)
                })
                || expr_references_ident(else_expr, ident)
        }
        ExprKind::IfBlock {
            cond,
            then_body,
            else_ifs,
            else_body,
        } => {
            expr_references_ident(cond, ident)
                || stmt_slice_references_ident(then_body, ident)
                || else_ifs.iter().any(|b| {
                    expr_references_ident(&b.cond, ident)
                        || stmt_slice_references_ident(&b.body, ident)
                })
                || else_body
                    .as_ref()
                    .is_some_and(|b| stmt_slice_references_ident(&b.body, ident))
        }
        ExprKind::Case { scrut, lines } => {
            if expr_references_ident(scrut, ident) {
                return true;
            }
            let mut arm_stmts: Vec<&Stmt> = Vec::new();
            for line in lines {
                match line {
                    ast::CaseLine::ArmHeader { .. } => {
                        if stmts_reference_ident(&arm_stmts, ident) {
                            return true;
                        }
                        arm_stmts.clear();
                    }
                    ast::CaseLine::ArmInline { expr, .. } => {
                        if stmts_reference_ident(&arm_stmts, ident) {
                            return true;
                        }
                        arm_stmts.clear();
                        if expr_references_ident(expr, ident) {
                            return true;
                        }
                    }
                    ast::CaseLine::Stmt(st) => arm_stmts.push(st),
                }
            }
            stmts_reference_ident(&arm_stmts, ident)
        }
        ExprKind::Lambda { params, body, .. } => {
            let shadowed = params.iter().any(|p| match p {
                ast::LambdaParam::Name(n) => n.name == ident,
                ast::LambdaParam::Typed(p) => p.name.name == ident,
                ast::LambdaParam::Wildcard(_) => false,
            });
            if shadowed {
                return false;
            }
            match body {
                ast::LambdaBody::Expr(e) => expr_references_ident(e, ident),
                ast::LambdaBody::Block(stmts) => stmt_slice_references_ident(stmts, ident),
            }
        }
        ExprKind::TableLit { rows, .. } => rows
            .iter()
            .any(|row| row.iter().any(|c| expr_references_ident(c, ident))),
    }
}

fn is_capability_ty(ty: &Ty) -> bool {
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
            | Ty::FakeSecret
            | Ty::Declassify(_)
    )
}

fn is_unresolved_list(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::List(el) if matches!(&el.ty, Ty::Data(n) if n == TY_UNRESOLVED_LIST_ELEM)
    )
}

fn is_unresolved_empty(ty: &Ty) -> bool {
    matches!(ty, Ty::Data(name) if name == TY_UNRESOLVED_EMPTY)
}

fn check_none_literal(expected: Option<&Ty>) -> (ExecExpr, LTy) {
    let (literal_ty, inner) = match expected {
        Some(Ty::Option(ty)) => (ty.as_ref().clone(), ty.clone()),
        _ => (Ty::Unit, Box::new(Ty::Data(TY_UNRESOLVED_EMPTY.into()))),
    };
    (
        ExecExpr::Lit(Literal::NoneLit(literal_ty)),
        LTy::public(Ty::Option(inner)),
    )
}

fn surface_type_coerce(expr: ExecExpr) -> ExecExpr {
    ExecExpr::Prim {
        op: ExecPrimOp::SurfaceTypeCoerce,
        args: vec![expr],
    }
}

fn option_inner(ty: &Ty) -> &Ty {
    match ty {
        Ty::Option(inner) => inner.as_ref(),
        other => other,
    }
}

fn comparison_hint(
    op: BinOp,
    lty: &Ty,
    rty: &Ty,
    lhs: Option<&Expr>,
    rhs: &Expr,
) -> Option<String> {
    if matches!(op, BinOp::And | BinOp::Or) {
        let operand = if *lty == Ty::Bool { rty } else { lty };
        return Some(format!(
            "compare the `{operand:?}` operand with a value to get a `Bool`"
        ));
    }
    let quoted = |e: &Expr| match &e.kind {
        ExprKind::Text { value, .. } => Some(value.clone()),
        _ => None,
    };
    let literal = match (lhs.and_then(quoted), quoted(rhs)) {
        (Some(text), None) => Some((text, option_inner(rty))),
        (None, Some(text)) => Some((text, option_inner(lty))),
        _ => None,
    };
    if let Some((text, target)) = literal {
        let unquoted = match target {
            Ty::Timestamp if parse_iso_date(&text).is_ok() => format!("{text}T00:00:00Z"),
            Ty::Timestamp if parse_iso_timestamp(&text).is_ok() => text,
            Ty::Date if parse_iso_date(&text).is_ok() => text,
            Ty::Int if !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit()) => text,
            _ => return None,
        };
        return Some(format!(
            "write the `{target:?}` literal without quotes: `{unquoted}`"
        ));
    }
    match (option_inner(lty), option_inner(rty)) {
        (Ty::Date, Ty::Timestamp) | (Ty::Timestamp, Ty::Date) => Some(
            "convert the `Timestamp` operand to a `Date` in a named time zone first, \
             for example `.date_in_tz(\"UTC\")`"
                .to_string(),
        ),
        (l, r) if l == r && lty != rty => Some(format!(
            "give the `Option({l:?})` operand a default with `??` before comparing"
        )),
        _ => None,
    }
}

fn is_numeric_lit(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Int(_) | ExprKind::Decimal(_) => true,
        ExprKind::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => is_numeric_lit(inner),
        _ => false,
    }
}

fn eval_const_duration_micros(expr: &Expr) -> Option<i64> {
    if let ExprKind::Field { receiver, member } = &expr.kind
        && let ExprKind::Int(raw) = &receiver.kind
    {
        let n: i64 = raw.replace('_', "").parse().ok()?;
        let mult = match member.name.as_str() {
            "seconds" => MICROS_PER_SECOND,
            "minutes" => MICROS_PER_MINUTE,
            "hours" => MICROS_PER_HOUR,
            "days" => MICROS_PER_DAY,
            _ => return None,
        };
        return n.checked_mul(mult);
    }
    None
}

fn row_property(re: ExecRowExpr, ty: &Ty, prop: &str) -> Option<(ExecRowExpr, Ty)> {
    if *ty == Ty::Int {
        let mult = match prop {
            "seconds" => Some(MICROS_PER_SECOND),
            "minutes" => Some(MICROS_PER_MINUTE),
            "hours" => Some(MICROS_PER_HOUR),
            "days" => Some(MICROS_PER_DAY),
            _ => None,
        };
        if let Some(m) = mult {
            return Some((
                ExecRowExpr::Prim {
                    op: ExecPrimOp::MakeDuration,
                    args: vec![re, ExecRowExpr::Lit(Literal::int(m))],
                },
                Ty::Duration,
            ));
        }
    }
    if let (Ty::Text, Some((op, out_ty))) = (ty, text_prop_op(prop)) {
        return Some((ExecRowExpr::Prim { op, args: vec![re] }, out_ty));
    }
    if let Some((op, out_ty)) = temporal_prop_op(ty, prop) {
        return Some((ExecRowExpr::Prim { op, args: vec![re] }, out_ty));
    }
    if let Some((op, out_ty)) = numeric_prop_op(ty, prop) {
        return Some((ExecRowExpr::Prim { op, args: vec![re] }, out_ty));
    }
    match (ty, prop) {
        (Ty::Option(_), "some?") => Some((
            ExecRowExpr::Prim {
                op: ExecPrimOp::Core(PrimOp::IsSome),
                args: vec![re],
            },
            Ty::Bool,
        )),
        (Ty::Option(_), "none?") => Some((
            ExecRowExpr::Prim {
                op: ExecPrimOp::Core(PrimOp::IsNone),
                args: vec![re],
            },
            Ty::Bool,
        )),
        _ => None,
    }
}

fn named_dot_col(args: &[CallArg], key: &str) -> Option<Ident> {
    args.iter().find_map(|a| match a {
        CallArg::Named { name, value, .. } if name.name == key => {
            if let ExprKind::DotField(m) = &value.kind {
                Some(m.name.clone())
            } else {
                None
            }
        }
        _ => None,
    })
}

fn named_cap_arg(args: &[CallArg], key: &str) -> Option<Ident> {
    named_expr_arg(args, key).and_then(extract_cap_path)
}

fn named_expr_arg<'a>(args: &'a [CallArg], key: &str) -> Option<&'a Expr> {
    args.iter().find_map(|a| match a {
        CallArg::Named { name, value, .. } if name.name == key => Some(value),
        _ => None,
    })
}

fn extract_cap_path(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::CapName(name) => Some(name.clone()),
        ExprKind::Field { receiver, member } => {
            if member
                .name
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_uppercase())
            {
                let prefix = extract_cap_path(receiver)?;
                Some(format!("{prefix}.{}", member.name))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn stats_col_tags(tlty: &LTy, cols: &[&str]) -> TagSet {
    let mut tags = tlty.tags.clone();
    if let Ty::Table(tt) = &tlty.ty {
        tags = tags.union(&tt.row_tags).union(&tt.order_tags);
        for c in cols {
            if let Some(cs) = tt.find_col(c) {
                tags = tags.union(&cs.tags);
            }
        }
    }
    tags
}

fn unify_pivot_scalar(a: &ScalarTy, b: &ScalarTy) -> Option<ScalarTy> {
    if a == b {
        return Some(a.clone());
    }
    match (a, b) {
        (ScalarTy::Option(ia), ScalarTy::Option(ib)) => {
            unify_pivot_scalar(ia, ib).map(|u| ScalarTy::Option(Box::new(u)))
        }
        (ScalarTy::Option(ia), other) => {
            unify_pivot_scalar(ia, other).map(|u| ScalarTy::Option(Box::new(u)))
        }
        (other, ScalarTy::Option(ib)) => {
            unify_pivot_scalar(other, ib).map(|u| ScalarTy::Option(Box::new(u)))
        }
        (ScalarTy::Int, ScalarTy::Decimal) | (ScalarTy::Decimal, ScalarTy::Int) => {
            Some(ScalarTy::Decimal)
        }
        (ScalarTy::Int | ScalarTy::Decimal, ScalarTy::Float)
        | (ScalarTy::Float, ScalarTy::Int | ScalarTy::Decimal) => Some(ScalarTy::Float),
        _ => None,
    }
}

fn sanitize_ident(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .take(48)
        .collect()
}

/// Rewrite standalone `.` and bare table-aggregate calls (`sum(.col)`, `mean(.col)`, `count()`)
/// inside a `promise` expression to refer to `self_var`.
fn rewrite_promise_self(expr: &Expr, self_var: &str, is_table: bool) -> Expr {
    let sp = expr.span;
    match &expr.kind {
        ExprKind::DotSelf => Expr {
            kind: ExprKind::Ident(self_var.to_string()),
            span: sp,
        },
        ExprKind::Call { callee, args } if is_table => {
            if let ExprKind::Ident(fname) = &callee.kind
                && matches!(fname.as_str(), "sum" | "mean" | "stddev" | "count")
            {
                return Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Field {
                                receiver: Box::new(Expr {
                                    kind: ExprKind::Ident(self_var.to_string()),
                                    span: sp,
                                }),
                                member: ast::SpannedName::new(fname.clone(), callee.span),
                            },
                            span: callee.span,
                        }),
                        args: args.clone(),
                    },
                    span: sp,
                };
            }
            Expr {
                kind: ExprKind::Call {
                    callee: Box::new(rewrite_promise_self(callee, self_var, is_table)),
                    args: args
                        .iter()
                        .map(|a| match a {
                            CallArg::Positional(e) => {
                                CallArg::Positional(rewrite_promise_self(e, self_var, is_table))
                            }
                            CallArg::Named { name, value, span } => CallArg::Named {
                                name: name.clone(),
                                value: rewrite_promise_self(value, self_var, is_table),
                                span: *span,
                            },
                        })
                        .collect(),
                },
                span: sp,
            }
        }
        ExprKind::Binary { op, lhs, rhs } => Expr {
            kind: ExprKind::Binary {
                op: *op,
                lhs: Box::new(rewrite_promise_self(lhs, self_var, is_table)),
                rhs: Box::new(rewrite_promise_self(rhs, self_var, is_table)),
            },
            span: sp,
        },
        ExprKind::Unary { op, expr: inner } => Expr {
            kind: ExprKind::Unary {
                op: *op,
                expr: Box::new(rewrite_promise_self(inner, self_var, is_table)),
            },
            span: sp,
        },
        ExprKind::Paren(inner) => Expr {
            kind: ExprKind::Paren(Box::new(rewrite_promise_self(inner, self_var, is_table))),
            span: sp,
        },
        _ => expr.clone(),
    }
}

fn numeric_prop_op(ty: &Ty, prop: &str) -> Option<(ExecPrimOp, Ty)> {
    match (ty, prop) {
        (Ty::Int, "to_decimal") => Some((ExecPrimOp::Core(PrimOp::IntToDec), Ty::Decimal)),
        (Ty::Int, "to_float") => Some((ExecPrimOp::IntToFloat, Ty::Float)),
        (Ty::Int, "abs") => Some((ExecPrimOp::AbsInt, Ty::Int)),
        (Ty::Float, "abs") => Some((ExecPrimOp::AbsFloat, Ty::Float)),
        (Ty::Float, "ceil") => Some((ExecPrimOp::CeilFloat, Ty::Int)),
        (Ty::Float, "floor") => Some((ExecPrimOp::FloorFloat, Ty::Int)),
        (Ty::Float, "trunc" | "to_int") => Some((ExecPrimOp::TruncFloat, Ty::Int)),
        (Ty::Decimal, "abs") => Some((ExecPrimOp::AbsDecimal, Ty::Decimal)),
        (Ty::Decimal, "to_float") => Some((ExecPrimOp::DecToFloat, Ty::Float)),
        (Ty::Decimal, "ceil") => Some((ExecPrimOp::CeilDecimal, Ty::Int)),
        (Ty::Decimal, "floor") => Some((ExecPrimOp::FloorDecimal, Ty::Int)),
        (Ty::Decimal, "trunc" | "to_int") => Some((ExecPrimOp::TruncDecimal, Ty::Int)),
        _ => None,
    }
}

const AGG_FN_NAMES: &[&str] = &[
    "count",
    "count_if",
    "arg_min",
    "arg_max",
    "count_distinct",
    "sum",
    "mean",
    "avg",
    "median",
    "stddev",
    "variance",
    "percentile",
    "min",
    "max",
    "first",
    "last",
    "string_agg",
];

fn is_direct_agg_call(expr: &Expr) -> bool {
    matches!(
        &expr.kind,
        ExprKind::Call { callee, .. }
            if matches!(&callee.kind, ExprKind::Ident(n) if AGG_FN_NAMES.contains(&n.as_str()))
    )
}

impl Checker<'_> {
    fn parse_round_mode_atom(&mut self, value: &Expr) -> bool {
        match &value.kind {
            ExprKind::Atom(a) if a == "half_away" => false,
            ExprKind::Atom(a) if a == "half_even" => true,
            ExprKind::Atom(other) => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        format!(
                            "unknown rounding mode `:{other}` (expected `:half_away` or `:half_even`)"
                        ),
                    )
                    .with_span(value.span),
                );
                false
            }
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        DiagCode::TypeError,
                        "`mode:` must be `:half_away` or `:half_even`",
                    )
                    .with_span(value.span),
                );
                false
            }
        }
    }

    fn parse_round_args<'a>(
        &mut self,
        args: &'a [CallArg],
        call_span: Span,
    ) -> (Option<&'a Expr>, bool) {
        let mut places: Option<&'a Expr> = None;
        let mut half_even = false;
        let mut seen_mode = false;
        for arg in args {
            match arg {
                CallArg::Positional(e) => {
                    if places.is_some() {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`.round` accepts at most 1 positional `Int` argument and optional `mode:`",
                            )
                            .with_span(e.span),
                        );
                    } else {
                        places = Some(e);
                    }
                }
                CallArg::Named { name, value, span } if name.name == "mode" => {
                    if seen_mode {
                        self.diags.push(
                            Diagnostic::error(DiagCode::TypeError, "duplicate `mode:` argument")
                                .with_span(*span),
                        );
                    }
                    seen_mode = true;
                    half_even = self.parse_round_mode_atom(value);
                }
                CallArg::Named { name, span, .. } => {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("unexpected named argument `{}:` in `.round`", name.name),
                        )
                        .with_span(*span),
                    );
                }
            }
        }
        let _ = call_span;
        (places, half_even)
    }

    fn parse_round_to_args<'a>(
        &mut self,
        args: &'a [CallArg],
        call_span: Span,
    ) -> (Option<&'a Expr>, bool) {
        let mut step: Option<&'a Expr> = None;
        let mut half_even = false;
        let mut seen_mode = false;
        for arg in args {
            match arg {
                CallArg::Positional(e) => {
                    if step.is_some() {
                        self.diags.push(
                            Diagnostic::error(
                                DiagCode::TypeError,
                                "`Float.round_to` accepts 1 `step` argument and optional `mode:`",
                            )
                            .with_span(e.span),
                        );
                    } else {
                        step = Some(e);
                    }
                }
                CallArg::Named { name, value, span } if name.name == "step" => {
                    if step.is_some() {
                        self.diags.push(
                            Diagnostic::error(DiagCode::TypeError, "duplicate `step:` argument")
                                .with_span(*span),
                        );
                    } else {
                        step = Some(value);
                    }
                }
                CallArg::Named { name, value, span } if name.name == "mode" => {
                    if seen_mode {
                        self.diags.push(
                            Diagnostic::error(DiagCode::TypeError, "duplicate `mode:` argument")
                                .with_span(*span),
                        );
                    }
                    seen_mode = true;
                    half_even = self.parse_round_mode_atom(value);
                }
                CallArg::Named { name, span, .. } => {
                    self.diags.push(
                        Diagnostic::error(
                            DiagCode::TypeError,
                            format!("unexpected named argument `{}:` in `.round_to`", name.name),
                        )
                        .with_span(*span),
                    );
                }
            }
        }
        if step.is_none() {
            self.diags.push(
                Diagnostic::error(
                    DiagCode::TypeError,
                    "`Float.round_to` expects 1 `Float` argument (`step:`) and optional `mode:`",
                )
                .with_span(call_span),
            );
        }
        (step, half_even)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "recursively extracts nested aggregate calls inside summarize post-expressions"
    )]
    fn extract_post_agg_calls(
        &mut self,
        expr: &Expr,
        in_tt: &TableTy,
        base_ctx: &TagSet,
        env: &HashMap<Ident, VarBinding>,
        agg_items: &mut Vec<ExecAggItem>,
        distinct_key: &mut Option<Ident>,
        extracted_specs: &mut Vec<ColSpec>,
        post_drops: &mut Vec<Ident>,
    ) -> Expr {
        if is_direct_agg_call(expr) {
            let tmp_col = self.fresh("agg");
            if let Some((item, spec, dk)) =
                self.check_agg_call(&tmp_col, expr, in_tt, base_ctx, env)
            {
                if distinct_key.is_none() {
                    *distinct_key = dk;
                }
                agg_items.push(item);
                extracted_specs.push(spec);
                post_drops.push(tmp_col.clone());
            }
            return Expr {
                kind: ExprKind::DotField(ast::SpannedName::new(tmp_col, expr.span)),
                span: expr.span,
            };
        }
        let sp = expr.span;
        let kind = match &expr.kind {
            ExprKind::Call { callee, args } => ExprKind::Call {
                callee: Box::new(self.extract_post_agg_calls(
                    callee,
                    in_tt,
                    base_ctx,
                    env,
                    agg_items,
                    distinct_key,
                    extracted_specs,
                    post_drops,
                )),
                args: args
                    .iter()
                    .map(|a| match a {
                        CallArg::Positional(e) => CallArg::Positional(self.extract_post_agg_calls(
                            e,
                            in_tt,
                            base_ctx,
                            env,
                            agg_items,
                            distinct_key,
                            extracted_specs,
                            post_drops,
                        )),
                        CallArg::Named { name, value, span } => CallArg::Named {
                            name: name.clone(),
                            value: self.extract_post_agg_calls(
                                value,
                                in_tt,
                                base_ctx,
                                env,
                                agg_items,
                                distinct_key,
                                extracted_specs,
                                post_drops,
                            ),
                            span: *span,
                        },
                    })
                    .collect(),
            },
            ExprKind::Field { receiver, member } => ExprKind::Field {
                receiver: Box::new(self.extract_post_agg_calls(
                    receiver,
                    in_tt,
                    base_ctx,
                    env,
                    agg_items,
                    distinct_key,
                    extracted_specs,
                    post_drops,
                )),
                member: member.clone(),
            },
            ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
                op: *op,
                expr: Box::new(self.extract_post_agg_calls(
                    inner,
                    in_tt,
                    base_ctx,
                    env,
                    agg_items,
                    distinct_key,
                    extracted_specs,
                    post_drops,
                )),
            },
            ExprKind::Binary { op, lhs, rhs } => ExprKind::Binary {
                op: *op,
                lhs: Box::new(self.extract_post_agg_calls(
                    lhs,
                    in_tt,
                    base_ctx,
                    env,
                    agg_items,
                    distinct_key,
                    extracted_specs,
                    post_drops,
                )),
                rhs: Box::new(self.extract_post_agg_calls(
                    rhs,
                    in_tt,
                    base_ctx,
                    env,
                    agg_items,
                    distinct_key,
                    extracted_specs,
                    post_drops,
                )),
            },
            ExprKind::Paren(inner) => ExprKind::Paren(Box::new(self.extract_post_agg_calls(
                inner,
                in_tt,
                base_ctx,
                env,
                agg_items,
                distinct_key,
                extracted_specs,
                post_drops,
            ))),
            ExprKind::Tuple(elems) => ExprKind::Tuple(
                elems
                    .iter()
                    .map(|e| {
                        self.extract_post_agg_calls(
                            e,
                            in_tt,
                            base_ctx,
                            env,
                            agg_items,
                            distinct_key,
                            extracted_specs,
                            post_drops,
                        )
                    })
                    .collect(),
            ),
            ExprKind::List(elems) => ExprKind::List(
                elems
                    .iter()
                    .map(|e| {
                        self.extract_post_agg_calls(
                            e,
                            in_tt,
                            base_ctx,
                            env,
                            agg_items,
                            distinct_key,
                            extracted_specs,
                            post_drops,
                        )
                    })
                    .collect(),
            ),
            ExprKind::Map(entries) => ExprKind::Map(
                entries
                    .iter()
                    .map(|(k, v)| {
                        (
                            self.extract_post_agg_calls(
                                k,
                                in_tt,
                                base_ctx,
                                env,
                                agg_items,
                                distinct_key,
                                extracted_specs,
                                post_drops,
                            ),
                            self.extract_post_agg_calls(
                                v,
                                in_tt,
                                base_ctx,
                                env,
                                agg_items,
                                distinct_key,
                                extracted_specs,
                                post_drops,
                            ),
                        )
                    })
                    .collect(),
            ),
            ExprKind::Index { target, index } => ExprKind::Index {
                target: Box::new(self.extract_post_agg_calls(
                    target,
                    in_tt,
                    base_ctx,
                    env,
                    agg_items,
                    distinct_key,
                    extracted_specs,
                    post_drops,
                )),
                index: Box::new(self.extract_post_agg_calls(
                    index,
                    in_tt,
                    base_ctx,
                    env,
                    agg_items,
                    distinct_key,
                    extracted_specs,
                    post_drops,
                )),
            },
            ExprKind::InterpText { parts, multiline } => ExprKind::InterpText {
                parts: parts
                    .iter()
                    .map(|p| match p {
                        ast::InterpPart::Literal { value, raw } => ast::InterpPart::Literal {
                            value: value.clone(),
                            raw: raw.clone(),
                        },
                        ast::InterpPart::Expr(ex) => {
                            ast::InterpPart::Expr(self.extract_post_agg_calls(
                                ex,
                                in_tt,
                                base_ctx,
                                env,
                                agg_items,
                                distinct_key,
                                extracted_specs,
                                post_drops,
                            ))
                        }
                    })
                    .collect(),
                multiline: *multiline,
            },
            ExprKind::IfInline {
                cond,
                then_expr,
                else_ifs,
                else_expr,
            } => ExprKind::IfInline {
                cond: Box::new(self.extract_post_agg_calls(
                    cond,
                    in_tt,
                    base_ctx,
                    env,
                    agg_items,
                    distinct_key,
                    extracted_specs,
                    post_drops,
                )),
                then_expr: Box::new(self.extract_post_agg_calls(
                    then_expr,
                    in_tt,
                    base_ctx,
                    env,
                    agg_items,
                    distinct_key,
                    extracted_specs,
                    post_drops,
                )),
                else_ifs: else_ifs
                    .iter()
                    .map(|(ec, et)| {
                        (
                            self.extract_post_agg_calls(
                                ec,
                                in_tt,
                                base_ctx,
                                env,
                                agg_items,
                                distinct_key,
                                extracted_specs,
                                post_drops,
                            ),
                            self.extract_post_agg_calls(
                                et,
                                in_tt,
                                base_ctx,
                                env,
                                agg_items,
                                distinct_key,
                                extracted_specs,
                                post_drops,
                            ),
                        )
                    })
                    .collect(),
                else_expr: Box::new(self.extract_post_agg_calls(
                    else_expr,
                    in_tt,
                    base_ctx,
                    env,
                    agg_items,
                    distinct_key,
                    extracted_specs,
                    post_drops,
                )),
            },
            ExprKind::Int(_)
            | ExprKind::Decimal(_)
            | ExprKind::Date(_)
            | ExprKind::Timestamp(_)
            | ExprKind::Text { .. }
            | ExprKind::Atom(_)
            | ExprKind::Bool(_)
            | ExprKind::None
            | ExprKind::Ident(_)
            | ExprKind::CapName(_)
            | ExprKind::Underscore
            | ExprKind::DotField(_)
            | ExprKind::DotSelf
            | ExprKind::IfBlock { .. }
            | ExprKind::Case { .. }
            | ExprKind::Lambda { .. }
            | ExprKind::TableLit { .. } => expr.kind.clone(),
        };
        Expr { kind, span: sp }
    }
}

fn scalar_stdlib_prim(op: ScalarStdlibOp) -> ExecPrimOp {
    ExecPrimOp::Core(PrimOp::Ext(Box::new(ExtPrimOp::ScalarStdlib(op))))
}

fn math_extremum(method: &str, left: &str, right: &str) -> ExecExpr {
    let left = ExecExpr::Var(left.to_owned());
    let right = ExecExpr::Var(right.to_owned());
    ExecExpr::IfE {
        cond: Box::new(ExecExpr::Prim {
            op: ExecPrimOp::Core(if method == "min" {
                PrimOp::Le
            } else {
                PrimOp::Ge
            }),
            args: vec![left.clone(), right.clone()],
        }),
        then_br: Box::new(left),
        else_br: Box::new(right),
    }
}

fn math_float_op(method: &str) -> Option<(ExtPrimOp, usize)> {
    Some(match method {
        "sqrt" => (ExtPrimOp::MathSqrt, 1),
        "pow" => (ExtPrimOp::MathPow, 2),
        "exp" => (ExtPrimOp::MathExp, 1),
        "ln" => (ExtPrimOp::MathLn, 1),
        "log10" => (ExtPrimOp::MathLog10, 1),
        _ => return None,
    })
}

fn scalar_stdlib_namespace(namespace: &str, member: &str) -> Option<ScalarStdlibOp> {
    use ScalarStdlibOp::*;

    match (namespace, member) {
        ("Text", "split") => Some(TextSplit),
        ("Text", "lines") => Some(TextLines),
        ("Text", "replace") => Some(TextReplace),
        ("Text", "index_of") => Some(TextIndexOf),
        ("Text", "pad_left") => Some(TextPadLeft),
        ("Text", "pad_right") => Some(TextPadRight),
        ("Date", "parse") => Some(DateParse),
        ("Date", "format") => Some(DateFormat),
        ("Date", "month") => Some(DateMonth),
        ("Date", "day") => Some(DateDay),
        ("Timestamp", "parse") => Some(TimestampParse),
        ("Timestamp", "format") => Some(TimestampFormat),
        ("Timestamp", "epoch_seconds") => Some(TimestampEpochSeconds),
        _ => None,
    }
}

fn scalar_stdlib_method(ty: &Ty, member: &str) -> Option<ScalarStdlibOp> {
    use ScalarStdlibOp::*;

    match (ty, member) {
        (Ty::Text, "json_int") => Some(JsonInt),
        (Ty::Text, "json_decimal") => Some(JsonDecimal),
        (Ty::Text, "json_float") => Some(JsonFloat),
        (Ty::Text, "json_bool") => Some(JsonBool),
        (Ty::Text, _) => scalar_stdlib_namespace("Text", member),
        (Ty::Date, "format") => Some(DateFormat),
        (Ty::Timestamp, "format") => Some(TimestampFormat),
        _ => None,
    }
}

fn temporal_prop_op(ty: &Ty, prop: &str) -> Option<(ExecPrimOp, Ty)> {
    let op = match (ty, prop) {
        (Ty::Date, "year") => ExecPrimOp::DateYear,
        (Ty::Date, "month") => scalar_stdlib_prim(ScalarStdlibOp::DateMonth),
        (Ty::Date, "day") => scalar_stdlib_prim(ScalarStdlibOp::DateDay),
        (Ty::Timestamp, "epoch_seconds") => {
            scalar_stdlib_prim(ScalarStdlibOp::TimestampEpochSeconds)
        }
        _ => return None,
    };
    Some((op, Ty::Int))
}

fn metric_scalar_type(ty: &Ty) -> bool {
    match ty {
        Ty::Data(_) => false,
        Ty::Option(inner) => metric_scalar_type(inner),
        ty => ty.to_scalar_ty().is_some(),
    }
}

fn text_prop_tags(prop: &str, tags: TagSet) -> TagSet {
    if matches!(
        prop,
        "empty?"
            | "len"
            | "try_parse_date"
            | "try_parse_int"
            | "try_parse_decimal"
            | "try_parse_float"
    ) {
        tags.remove("untrusted")
    } else {
        tags
    }
}

fn text_prop_op(prop: &str) -> Option<(ExecPrimOp, Ty)> {
    match prop {
        "empty?" => Some((ExecPrimOp::Core(PrimOp::EmptyText), Ty::Bool)),
        "len" => Some((ExecPrimOp::TextLen, Ty::Int)),
        "lines" => {
            let op = ScalarStdlibOp::TextLines;
            Some((scalar_stdlib_prim(op), op.signature().1))
        }
        "trim" => Some((ExecPrimOp::Core(PrimOp::TrimText), Ty::Text)),
        "ascii_lowercase" => Some((ExecPrimOp::Core(PrimOp::LowerAsciiText), Ty::Text)),
        "lower" => Some((ExecPrimOp::LowerText, Ty::Text)),
        "upper" => Some((ExecPrimOp::UpperText, Ty::Text)),
        "try_parse_date" => Some((ExecPrimOp::TryParseDate, Ty::Option(Box::new(Ty::Date)))),
        "try_parse_int" => Some((ExecPrimOp::TryParseInt, Ty::Option(Box::new(Ty::Int)))),
        "try_parse_decimal" => Some((
            ExecPrimOp::TryParseDecimal,
            Ty::Option(Box::new(Ty::Decimal)),
        )),
        "try_parse_float" => Some((ExecPrimOp::TryParseFloat, Ty::Option(Box::new(Ty::Float)))),
        _ => None,
    }
}

fn extract_one_arg<'a>(args: &'a [CallArg], key: &str) -> Option<&'a Expr> {
    if args.len() != 1 {
        return None;
    }
    match &args[0] {
        CallArg::Positional(e) => Some(e),
        CallArg::Named { name, value, .. } if name.name == key => Some(value),
        _ => None,
    }
}

fn extract_two_args<'a>(args: &'a [CallArg], k0: &str, k1: &str) -> Option<(&'a Expr, &'a Expr)> {
    if args.len() != 2 {
        return None;
    }
    match (&args[0], &args[1]) {
        (CallArg::Positional(a), CallArg::Positional(b)) => Some((a, b)),
        (
            CallArg::Named {
                name: n0,
                value: v0,
                ..
            },
            CallArg::Named {
                name: n1,
                value: v1,
                ..
            },
        ) => {
            if n0.name == k0 && n1.name == k1 {
                Some((v0, v1))
            } else if n0.name == k1 && n1.name == k0 {
                Some((v1, v0))
            } else {
                None
            }
        }
        (
            CallArg::Positional(a),
            CallArg::Named {
                name: n1, value: b, ..
            },
        ) if n1.name == k1 => Some((a, b)),
        _ => None,
    }
}

fn in_list_base_ty(ty: &Ty) -> Option<&Ty> {
    let base = match ty {
        Ty::Option(inner) => inner.as_ref(),
        other => other,
    };
    matches!(
        base,
        Ty::Text
            | Ty::Int
            | Ty::Decimal
            | Ty::Float
            | Ty::Date
            | Ty::Timestamp
            | Ty::Duration
            | Ty::Bool
    )
    .then_some(base)
}

fn clamp_op_for_ty(ty: &Ty) -> Option<ExecPrimOp> {
    match ty {
        Ty::Int => Some(ExecPrimOp::ClampInt),
        Ty::Float => Some(ExecPrimOp::ClampFloat),
        Ty::Decimal => Some(ExecPrimOp::ClampDecimal),
        _ => None,
    }
}
