//! Execution IR (`ExecProgram`) wrapping Dana Core IR v0.1 plus Phase 2 surface runtime
//! extensions, with lossless `try_to_core_program` conversion for pure Core IR v0.1 programs.

use std::collections::HashMap;
use std::sync::Arc;

use crate::core::bigint::BigInt;
use crate::core::syntax::*;

/// Selects whether `pseudonymize` uses the Lean Core IR v0.1 deterministic token (`fnv1a64`)
/// or the production keyed HMAC-SHA256 construction.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum PseudonymizeMode {
    #[default]
    CoreV01Fnv1a,
    HmacSha256,
}

/// Struct field-name layout metadata used for field projection on `Val::Ctor`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructLayout {
    pub name: Ident,
    pub field_names: Vec<Ident>,
    pub field_ltys: Vec<LTy>,
}

/// Schema with optional compiled per-column `where` constraint predicates.
#[derive(Clone, Debug)]
pub struct CompiledSchema {
    pub decl: SchemaDecl,
    /// Parallel to `decl.schema.cols`; each `Some(re)` evaluates against a single-column row
    /// binding `.` (column name `"__self"`) to the non-null cell value and returns `Bool`.
    pub constraints: Vec<Option<ExecRowExpr>>,
}

/// Primitive operations: either a pure Core IR v0.1 [`PrimOp`] or a Phase 2 runtime extension.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExecPrimOp {
    Core(PrimOp),
    // Float scalar arithmetic & math
    AddFloat,
    SubFloat,
    MulFloat,
    DivFloat,
    NegFloat,
    AbsFloat,
    AbsDecimal,
    AbsInt,
    RoundFloat,
    RoundFloatEven,
    RoundDecimal,
    RoundDecimalEven,
    CeilFloat,
    FloorFloat,
    TruncFloat,
    CeilDecimal,
    FloorDecimal,
    TruncDecimal,
    IntToFloat,
    DecToFloat,
    // Formatting / string interpolation conversions
    ValToText,
    // Text transforms & predicates (v0.5)
    LowerText,
    UpperText,
    TextLen,
    SliceText,
    StartsWithText,
    EndsWithText,
    RegexMatch,
    RegexExtract,
    RegexReplace,
    JsonGet,
    // Safe text parsing (Text -> T?)
    TryParseDate,
    TryParseInt,
    TryParseDecimal,
    TryParseFloat,
    // Membership predicate
    InList,
    IsVariant(Ident),
    // Numeric clamping and step rounding
    ClampInt,
    ClampFloat,
    ClampDecimal,
    RoundToFloat,
    RoundToFloatEven,
    // Temporal ops
    DateTruncUnit(String),
    DateTruncDuration,
    MonthsBetween,
    InTz,
    DateInTz,
    AddDays,
    DaysBetween,
    DateYear,
    AtMidnightInTz,
    MakeDuration,
    // Collection & Table surface helpers
    ListFirst,
    ListFirstBang,
    TableEmpty,
    TableFirstBang,
    TableRowsToList,
    TableColSum(Ident),
    TableColMean(Ident),
    TableColStddev(Ident),
    TableBuildDynamic(TableTy),
    /// Coerce a table literal/value into a target `TableTy` (promoting `T` -> `Option(T)` and tags).
    TableCoerce(TableTy),
    /// Rebind a spec-only `Secret.fake(...)` capability handle to the expected named `Secret` type.
    RebindFakeSecret(Ident),
    /// Access named field on `Val::Ctor`, `Val::LinearModel`, `Val::StatTest`, or `TableRow` map/tuple.
    RecordField {
        type_name: Ident,
        field_name: Ident,
        field_idx: usize,
    },
    /// Two-sample Welch t-test across two tables (`Stats.t_test(a, b, column: .col)`).
    StatsWelchTTest {
        col: Ident,
    },
    /// Spearman rank correlation (`Stats.corr(tbl, x: .a, y: .b, method: :spearman)`).
    StatsCorrSpearman {
        col_x: Ident,
        col_y: Ident,
    },
    /// OLS linear regression prediction (`model.predict(x)` -> `Float`).
    LinearModelPredict,
    /// Pearson chi-square test of independence (`Stats.chi_square(tbl, x: .a, y: .b)`).
    StatsChiSquareIndependence {
        col_x: Ident,
        col_y: Ident,
    },
    /// Pearson chi-square goodness-of-fit test (`Stats.chi_square(tbl, observed: .o, expected: .e)`).
    StatsChiSquareGof {
        observed: Ident,
        expected: Ident,
    },
    /// Z-score or IQR outlier detection (`Stats.outliers(tbl, column: .c, ...)`).
    StatsOutliers {
        col: Ident,
        method: crate::stats::OutlierMethod,
        flag_col: Ident,
        flag_tags: TagSet,
    },
    /// Privacy-aware dataset profile carrying static table `row_tags` and sensitive `col_tags`.
    TableProfileEx {
        row_tags: TagSet,
        col_tags: Vec<(Ident, TagSet)>,
    },
    /// Rich chart builder with dynamic title expression, explicit column roles, trendline, and bins.
    ChartMakeEx {
        kind: ChartKind,
        x_col: Option<Ident>,
        y_col: Option<Ident>,
        color_col: Option<Ident>,
        value_col: Option<Ident>,
        has_title_expr: bool,
        has_trendline_expr: bool,
        has_bins_expr: bool,
    },
    /// Optional binary numeric promotion (`Int - Option(Int)` -> `Option(Int)` for window diffs).
    OptSubInt,
    OptSubDec,
    OptSubFloat,
    /// `Table` structural value equality (compares rows and cells ignoring hidden `group_meta`).
    TableEq,
    /// Format a `Table` as RFC 4180 CSV text (`format_csv(tbl, sanitize_formulas: Bool)` -> `Text`).
    FormatCsv,
    /// Encode a JSON-compatible value (`struct`, table row, `Map`, `List`, `Table`, scalar) to JSON text.
    JsonEncode {
        row_fields: Option<Vec<Ident>>,
    },
    /// Join a `List(Text)` with a `Text` separator (`list.join(sep)` -> `Text`).
    ListJoin,
    /// Promise helpers evaluated on a table value.
    PromiseUnique(Vec<Ident>),
    /// Check `all(pred)` over every row of a table.
    PromiseAll,
    /// Ordered HTML5 report block builders (`add_heading`, `add_markdown`, `add_kpi_row`, `add_callout`, `add_profile`, `add_tabs`).
    ReportAddHeading {
        level: u8,
    },
    ReportAddMarkdown,
    ReportAddKpiRow,
    ReportAddCallout {
        kind: String,
    },
    ReportAddProfile,
    ReportAddTabs,
}

/// Host I/O and spec fake-capability operations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExecHostOp {
    Core(HostOp),
    /// Confined `WriteFiles` variant of a Core [`HostOp`] carrying explicit `private: Bool` flag.
    WritePrivate {
        inner: HostOp,
    },
    /// `Args.of(list)` (spec-only synthetic Args value).
    FakeArgsOf,
    /// `args.first` -> `Option(Text)`.
    ArgsFirst,
    /// `Files.in_memory(map)` -> fake `ReadFiles` seeded with inline file contents.
    FakeFilesInMemory,
    /// `Files.fake_writer("prefix/", allows: [...])` -> fake `WriteFiles`.
    FakeWriteFiles {
        root: String,
        allows: TagSet,
    },
    /// `mem_files.read_write("prefix/", allows: [...])` -> fake `WriteFiles` sharing in-memory store.
    FakeFilesMakeWriter {
        root: String,
        allows: TagSet,
    },
    /// `out.written_files` / `out.written_paths` (fake `WriteFiles` inspection).
    FakeWriteFilesMap,
    FakeWriteFilesPaths,
    /// `DB.in_memory(db, map)` -> fake `ReadDB` seeded with inline tables.
    FakeDbInMemory {
        db: Ident,
        table_names: Vec<Ident>,
    },
    /// `DB.fake_write_table(db, "table", ...)` -> fake `WriteTable`.
    FakeWriteTable {
        db: Ident,
        table: Ident,
    },
    /// `w.upsert_count` / `w.row_count` (fake `WriteTable` inspection).
    FakeWriteTableUpsertCount,
    FakeWriteTableRowCount,
    /// `console.printed_lines` / `printed_errors` / `printed_tables` (fake Console inspection).
    FakeConsoleLines,
    FakeConsoleErrors,
    FakeConsoleTables,
    /// `console.print_table(ct)` on a `DynamicTable` (`crosstab`), `console.print_chart(c)`, and `console.print_profile(p)`.
    ConsolePrintDynamicTable,
    ConsolePrintChart,
    ConsolePrintProfile,
    /// `files.read_jsonl(path, as: Schema)` -> `Result((Table(S), Table(BadRow(S))), Text)`.
    ReadJsonl(Ident),
    /// `files.open_sqlite(path)` -> read-only `ReadDB` handle backed by a local SQLite file.
    OpenSqlite,
    /// `files.read_csv(path, as: Schema, ...)` with Slice 6.2 `on_bad_rows` / `coerce_integral_floats` / `require_verified`.
    ReadCsvEx {
        schema: Ident,
        error_on_bad_rows: bool,
        coerce_integral_floats: bool,
        require_verified: bool,
    },
    /// `files.read_parquet(path, as: Schema, require_verified: true)` verifying Ed25519 receipt.
    ReadParquetVerified(Ident),
    /// `files.read_xlsx(path, sheet: ..., as: Schema)` -> `Result((Table(S), Table(BadRow(S))), Text)`.
    ReadXlsx {
        schema: Ident,
        sheet: Option<String>,
    },
    /// `out.write_csv(path, table)` / `out.write_jsonl(path, table)`.
    WriteCsv,
    WriteJsonl,
    /// `out.write_markdown(path, report)` / `out.write_svg(path, chart)`.
    WriteReportMarkdown,
    WriteChartSvg,
    /// `db_write.upsert(table, key: .k)` (Phase 3 live transactional upsert / read-only dry-run).
    WriteTableUpsert {
        key_col: Ident,
        allows: TagSet,
    },
    /// `raw_db.raw_sql("SELECT ...", params: [...], as: Schema)` (Phase 3 parameterized raw SQL).
    RawSqlQuery {
        db: Ident,
        sql: String,
        out_schema: TableTy,
    },
    /// `Https.fake("host", responses: {...})` (spec-only offline HTTPS capability).
    FakeHttps {
        host: String,
    },
    /// `fake_https.requests` / `fake_https.request_bodies` (spec-only offline HTTPS inspection).
    FakeHttpsRequests,
    FakeHttpsBodies,
    /// `https.post_json(url, body, headers:)` / `https.put_json(...)` (Phase 4 HTTPS writes).
    HttpsPostJson,
    HttpsPutJson,
    /// `LocalHttp.fake("127.0.0.1:PORT" | Name, responses: {...})` / `LocalSocket.fake(...)`.
    FakeLocalHttp {
        target: LocalHttpTarget,
    },
    FakeLocalSocket {
        target: LocalSocketTarget,
    },
    FakeLocalHttpRequests,
    FakeLocalHttpBodies,
    FakeLocalSocketRequests,
    FakeLocalSocketBodies,
    /// `local_http.{get_json,post_json,put_json,delete_json}` & `local_socket.*` (v0.7.0).
    LocalHttpGetJson,
    LocalHttpPostJson,
    LocalHttpPutJson,
    LocalHttpDeleteJson,
    LocalSocketGetJson,
    LocalSocketPostJson,
    LocalSocketPutJson,
    LocalSocketDeleteJson,
    /// `response.parse_table(field, as: S[, fields: {...}])` / `has?` / `bool_at` / `text_at` / `int_at`.
    JsonParseTable(Ident),
    JsonHas,
    JsonBoolAt,
    JsonTextAt,
    JsonIntAt,
}

/// Row-level pure expression inside `where`, `derive`, `summarize`, and `schema where`.
#[derive(Debug, PartialEq, Eq)]
pub enum ExecRowExpr {
    Lit(Literal),
    Col(Ident),
    OuterVar(Ident),
    ConstRef(Ident),
    Prim {
        op: ExecPrimOp,
        args: Vec<ExecRowExpr>,
    },
    IfE {
        cond: Box<ExecRowExpr>,
        then_br: Box<ExecRowExpr>,
        else_br: Box<ExecRowExpr>,
    },
    Coalesce {
        opt_expr: Box<ExecRowExpr>,
        default_expr: Box<ExecRowExpr>,
    },
    CallPure {
        fn_name: Ident,
        args: Vec<ExecRowExpr>,
    },
}

/// Aggregate operator for surface `ExecPlan::Summarize`, extending Core [`AggOp`]
/// with conditional `count_if(cond)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExecAggOp {
    Core(AggOp),
    CountIf,
}

impl ExecAggOp {
    #[must_use]
    pub const fn is_blending(self) -> bool {
        match self {
            Self::Core(op) => op.is_blending(),
            Self::CountIf => true,
        }
    }

    #[must_use]
    pub const fn is_order_sensitive(self) -> bool {
        match self {
            Self::Core(op) => op.is_order_sensitive(),
            Self::CountIf => false,
        }
    }

    #[must_use]
    pub fn display_name(self) -> String {
        match self {
            Self::Core(op) => format!("{op:?}"),
            Self::CountIf => "CountIf".to_string(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecAggItem {
    pub name: Ident,
    pub op: ExecAggOp,
    pub arg: Option<ExecRowExpr>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExecDeriveItem {
    ColExpr {
        name: Ident,
        expr: Box<ExecRowExpr>,
        spec: ColSpec,
    },
    SummaryCol {
        name: Ident,
        expr: Box<ExecRowExpr>,
        agg_kind: AggKind,
        spec: ColSpec,
    },
    BucketCol {
        name: Ident,
        source: Ident,
        cuts: Vec<Literal>,
        labels: Vec<String>,
    },
    CoarsenCol {
        name: Ident,
        source: Ident,
        allow: Vec<String>,
        other: String,
    },
}

impl ExecDeriveItem {
    /// Column name written by this derive item.
    #[must_use]
    pub fn target_name(&self) -> &Ident {
        match self {
            Self::ColExpr { name, .. }
            | Self::SummaryCol { name, .. }
            | Self::BucketCol { name, .. }
            | Self::CoarsenCol { name, .. } => name,
        }
    }

    /// Embedded row expression for `ColExpr` or `SummaryCol`, or `None` for `BucketCol` / `CoarsenCol`.
    #[must_use]
    pub fn col_expr(&self) -> Option<&ExecRowExpr> {
        match self {
            Self::ColExpr { expr, .. } | Self::SummaryCol { expr, .. } => Some(expr),
            Self::BucketCol { .. } | Self::CoarsenCol { .. } => None,
        }
    }
}

/// Tie-breaking rule for first-class [`ExecPlan::DedupeBy`].
pub use crate::core::syntax::DedupeKeep;

#[derive(Debug, PartialEq, Eq)]
pub enum ExecPlan {
    SourceExpr(Box<ExecExpr>),
    SourceDB {
        cap: Box<ExecExpr>,
        table_name: Ident,
        schema: TableTy,
    },
    Select {
        input: Box<ExecPlan>,
        cols: Vec<Ident>,
    },
    Drop {
        input: Box<ExecPlan>,
        cols: Vec<Ident>,
    },
    Rename {
        input: Box<ExecPlan>,
        pairs: Vec<(Ident, Ident)>,
    },
    Derive {
        input: Box<ExecPlan>,
        items: Vec<ExecDeriveItem>,
    },
    Filter {
        input: Box<ExecPlan>,
        pred: ExecRowExpr,
    },
    Distinct {
        input: Box<ExecPlan>,
        cols: Vec<Ident>,
    },
    DedupeBy {
        input: Box<ExecPlan>,
        keys: Vec<Ident>,
        order_by: Vec<(Ident, SortDir)>,
        keep: DedupeKeep,
    },
    Sort {
        input: Box<ExecPlan>,
        keys: Vec<(Ident, SortDir)>,
    },
    Limit {
        input: Box<ExecPlan>,
        n: BigInt,
    },
    Join {
        kind: JoinKind,
        left: Box<ExecPlan>,
        right: Box<ExecPlan>,
        on: JoinOn,
        suffixes: Suffixes,
    },
    Union {
        left: Box<ExecPlan>,
        right: Box<ExecPlan>,
    },
    GroupBy {
        input: Box<ExecPlan>,
        keys: Vec<Ident>,
    },
    Summarize {
        input: Box<ExecPlan>,
        aggs: Vec<ExecAggItem>,
        distinct_key: Option<Ident>,
    },
    SuppressSmallGroups {
        input: Box<ExecPlan>,
        min_k: BigInt,
        distinct_by: Option<Ident>,
        mode: SuppressMode,
    },
    /// Deterministic seeded row permutation (`|> shuffle(seed: Int)`).
    Shuffle {
        input: Box<ExecPlan>,
        seed: Box<ExecExpr>,
    },
    /// Row-level `k`-anonymity suppression (`|> suppress_small_cells(by: [...], min: k, [distinct_by: .id])`).
    SuppressSmallCells {
        input: Box<ExecPlan>,
        by_cols: Vec<Ident>,
        min_k: BigInt,
        distinct_by: Option<Ident>,
    },
    Window {
        input: Box<ExecPlan>,
        items: Vec<WindowItem>,
    },
    FillGaps {
        input: Box<ExecPlan>,
        col: Ident,
        step_micros: BigInt,
        over: Vec<Ident>,
        fill: Vec<(Ident, Literal)>,
    },
    PivotWider {
        input: Box<ExecPlan>,
        names_from: Ident,
        values_from: Ident,
        static_cols: Vec<Ident>,
        fill: Literal,
    },
    PivotLonger {
        input: Box<ExecPlan>,
        cols: Vec<Ident>,
        names_to: Ident,
        values_to: Ident,
        value_ty: ScalarTy,
        value_tags: TagSet,
    },
    Crosstab {
        input: Box<ExecPlan>,
        rows_col: Ident,
        cols_col: Ident,
        values_col: Ident,
        fill: Literal,
    },
    Redact {
        input: Box<ExecPlan>,
        col: Ident,
        replacement: String,
    },
    Pseudonymize {
        input: Box<ExecPlan>,
        col: Ident,
        secret: Box<ExecExpr>,
        version: Option<String>,
        clears: Vec<String>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecCaseArm {
    pub pattern: ExecPattern,
    pub body: ExecExpr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExecPattern {
    Wildcard,
    Bind(Ident),
    Lit(Literal),
    Atom(String),
    Tuple(Vec<ExecPattern>),
    List(Vec<ExecPattern>),
    Ctor { ctor: Ident, args: Vec<ExecPattern> },
}

#[derive(Debug, PartialEq, Eq)]
pub enum ExecExpr {
    Lit(Literal),
    Var(Ident),
    ConstRef(Ident),
    LetE {
        name: Ident,
        lty: LTy,
        bound: Box<ExecExpr>,
        body: Box<ExecExpr>,
    },
    IfE {
        cond: Box<ExecExpr>,
        then_br: Box<ExecExpr>,
        else_br: Box<ExecExpr>,
    },
    CaseE {
        scrut: Box<ExecExpr>,
        arms: Vec<ExecCaseArm>,
    },
    Lam {
        params: Vec<(Ident, LTy)>,
        pc: TagSet,
        ret: LTy,
        body: Arc<ExecExpr>,
    },
    App {
        fn_expr: Box<ExecExpr>,
        args: Vec<ExecExpr>,
    },
    Call {
        fn_name: Ident,
        args: Vec<ExecExpr>,
    },
    Join {
        label: Ident,
        params: Vec<(Ident, LTy)>,
        rhs: Box<ExecExpr>,
        body: Box<ExecExpr>,
    },
    Jump {
        label: Ident,
        args: Vec<ExecExpr>,
    },
    /// Iterative `for` loop lowered cleanly (handles mutable loop-carried state + `break`/`continue`).
    ForLoop {
        item_var: Ident,
        iter_expr: Box<ExecExpr>,
        state_vars: Vec<(Ident, LTy)>,
        body: Box<ExecExpr>,
        after: Box<ExecExpr>,
    },
    /// Iterative `while` loop with loop-carried state variables.
    WhileLoop {
        cond: Box<ExecExpr>,
        state_vars: Vec<(Ident, LTy)>,
        body: Box<ExecExpr>,
        after: Box<ExecExpr>,
    },
    Tuple(Vec<ExecExpr>),
    Proj {
        tup: Box<ExecExpr>,
        idx: BigInt,
    },
    Ctor {
        type_name: Ident,
        ctor_name: Ident,
        args: Vec<ExecExpr>,
    },
    TableLit {
        schema: TableTy,
        rows: Vec<RowLit>,
    },
    Prim {
        op: ExecPrimOp,
        args: Vec<ExecExpr>,
    },
    Rel(Box<ExecPlan>),
    Host {
        op: ExecHostOp,
        args: Vec<ExecExpr>,
    },
    /// Assert boolean expression (stops with `BugKind::PromiseViolation` / `UserStop` when false).
    Assert {
        cond: Box<ExecExpr>,
        message: String,
        show_values: bool,
    },
    /// Evaluate `promise` predicate against table or return value.
    CheckPromise {
        ret_var: Ident,
        promise: ExecPromise,
    },
    Stop {
        kind: BugKind,
        detail: Option<Box<ExecExpr>>,
        detail_tags: TagSet,
    },
    Fail(Box<ExecExpr>),
}

impl ExecExpr {
    /// Extract the inner [`Literal`] without moving out of a custom-`Drop` enum.
    #[must_use]
    pub fn into_lit(mut self) -> Option<Literal> {
        match &mut self {
            Self::Lit(l) => Some(std::mem::replace(l, Literal::Unit)),
            _ => None,
        }
    }

    /// Unwrap `ExecExpr::Rel(plan)` or wrap as `ExecPlan::SourceExpr(self)` without moving out
    /// of a custom-`Drop` enum.
    #[must_use]
    pub fn into_plan(mut self) -> ExecPlan {
        if let Self::Rel(plan) = &mut self {
            std::mem::replace(
                plan.as_mut(),
                ExecPlan::SourceExpr(Box::new(Self::Lit(Literal::Unit))),
            )
        } else {
            ExecPlan::SourceExpr(Box::new(self))
        }
    }
}

// ---------------------------------------------------------------------------
// Iterative Clone for ExecExpr / ExecPlan / ExecRowExpr (O(1) Call Stack)
// ---------------------------------------------------------------------------

enum ExecCloneTask<'a> {
    Expr(&'a ExecExpr),
    Plan(&'a ExecPlan),
    Row(&'a ExecRowExpr),
    BuildExpr(CloneBuildExpr<'a>),
    BuildPlan(CloneBuildPlan<'a>),
    BuildRow(CloneBuildRow<'a>),
}

enum CloneBuildRow<'a> {
    Prim(&'a ExecPrimOp, usize),
    IfE,
    Coalesce,
    CallPure(&'a Ident, usize),
}

enum CloneBuildPlan<'a> {
    SourceExpr,
    SourceDB(&'a Ident, &'a TableTy),
    Select(&'a [Ident]),
    Drop(&'a [Ident]),
    Rename(&'a [(Ident, Ident)]),
    Derive(&'a [ExecDeriveItem]),
    Filter,
    Distinct(&'a [Ident]),
    DedupeBy(&'a [Ident], &'a [(Ident, SortDir)], DedupeKeep),
    Sort(&'a [(Ident, SortDir)]),
    Limit(&'a BigInt),
    Join(JoinKind, &'a JoinOn, &'a Suffixes),
    Union,
    GroupBy(&'a [Ident]),
    Summarize(&'a [ExecAggItem], &'a Option<Ident>),
    SuppressSmallGroups(&'a BigInt, &'a Option<Ident>, SuppressMode),
    Shuffle,
    SuppressSmallCells(&'a [Ident], &'a BigInt, &'a Option<Ident>),
    Window(&'a [WindowItem]),
    FillGaps(&'a Ident, &'a BigInt, &'a [Ident], &'a [(Ident, Literal)]),
    PivotWider(&'a Ident, &'a Ident, &'a [Ident], &'a Literal),
    PivotLonger(&'a [Ident], &'a Ident, &'a Ident, &'a ScalarTy, &'a TagSet),
    Crosstab(&'a Ident, &'a Ident, &'a Ident, &'a Literal),
    Redact(&'a Ident, &'a str),
    Pseudonymize(&'a Ident, &'a Option<String>, &'a [String]),
}

enum CloneBuildExpr<'a> {
    LetE(&'a Ident, &'a LTy),
    IfE,
    CaseE(&'a [ExecCaseArm]),
    App(usize),
    Call(&'a Ident, usize),
    Join(&'a Ident, &'a [(Ident, LTy)]),
    Jump(&'a Ident, usize),
    ForLoop(&'a Ident, &'a [(Ident, LTy)]),
    WhileLoop(&'a [(Ident, LTy)]),
    Tuple(usize),
    Proj(&'a BigInt),
    Ctor(&'a Ident, &'a Ident, usize),
    Prim(&'a ExecPrimOp, usize),
    Rel,
    Host(&'a ExecHostOp, usize),
    Assert(&'a str, bool),
    CheckPromiseAll(&'a Ident),
    CheckPromiseBool(&'a Ident),
    Stop(BugKind, &'a TagSet, bool),
    Fail,
}

fn run_exec_clone(initial: ExecCloneTask<'_>) -> (Vec<ExecExpr>, Vec<ExecPlan>, Vec<ExecRowExpr>) {
    let mut tasks = vec![initial];
    let mut exprs: Vec<ExecExpr> = Vec::new();
    let mut plans: Vec<ExecPlan> = Vec::new();
    let mut rows: Vec<ExecRowExpr> = Vec::new();

    while let Some(task) = tasks.pop() {
        match task {
            ExecCloneTask::Row(re) => match re {
                ExecRowExpr::Lit(l) => rows.push(ExecRowExpr::Lit(l.clone())),
                ExecRowExpr::Col(c) => rows.push(ExecRowExpr::Col(c.clone())),
                ExecRowExpr::OuterVar(v) => rows.push(ExecRowExpr::OuterVar(v.clone())),
                ExecRowExpr::ConstRef(c) => rows.push(ExecRowExpr::ConstRef(c.clone())),
                ExecRowExpr::Prim { op, args } => {
                    tasks.push(ExecCloneTask::BuildRow(CloneBuildRow::Prim(op, args.len())));
                    for a in args.iter().rev() {
                        tasks.push(ExecCloneTask::Row(a));
                    }
                }
                ExecRowExpr::IfE {
                    cond,
                    then_br,
                    else_br,
                } => {
                    tasks.push(ExecCloneTask::BuildRow(CloneBuildRow::IfE));
                    tasks.push(ExecCloneTask::Row(else_br));
                    tasks.push(ExecCloneTask::Row(then_br));
                    tasks.push(ExecCloneTask::Row(cond));
                }
                ExecRowExpr::Coalesce {
                    opt_expr,
                    default_expr,
                } => {
                    tasks.push(ExecCloneTask::BuildRow(CloneBuildRow::Coalesce));
                    tasks.push(ExecCloneTask::Row(default_expr));
                    tasks.push(ExecCloneTask::Row(opt_expr));
                }
                ExecRowExpr::CallPure { fn_name, args } => {
                    tasks.push(ExecCloneTask::BuildRow(CloneBuildRow::CallPure(
                        fn_name,
                        args.len(),
                    )));
                    for a in args.iter().rev() {
                        tasks.push(ExecCloneTask::Row(a));
                    }
                }
            },
            ExecCloneTask::BuildRow(op) => match op {
                CloneBuildRow::Prim(pop, n) => {
                    let start = rows.len().saturating_sub(n);
                    let args = rows.split_off(start);
                    rows.push(ExecRowExpr::Prim {
                        op: pop.clone(),
                        args,
                    });
                }
                CloneBuildRow::IfE => {
                    if let (Some(e), Some(t), Some(c)) = (rows.pop(), rows.pop(), rows.pop()) {
                        rows.push(ExecRowExpr::IfE {
                            cond: Box::new(c),
                            then_br: Box::new(t),
                            else_br: Box::new(e),
                        });
                    }
                }
                CloneBuildRow::Coalesce => {
                    if let (Some(d), Some(o)) = (rows.pop(), rows.pop()) {
                        rows.push(ExecRowExpr::Coalesce {
                            opt_expr: Box::new(o),
                            default_expr: Box::new(d),
                        });
                    }
                }
                CloneBuildRow::CallPure(fn_name, n) => {
                    let start = rows.len().saturating_sub(n);
                    let args = rows.split_off(start);
                    rows.push(ExecRowExpr::CallPure {
                        fn_name: fn_name.clone(),
                        args,
                    });
                }
            },
            ExecCloneTask::Plan(plan) => match plan {
                ExecPlan::SourceExpr(e) => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::SourceExpr));
                    tasks.push(ExecCloneTask::Expr(e));
                }
                ExecPlan::SourceDB {
                    cap,
                    table_name,
                    schema,
                } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::SourceDB(
                        table_name, schema,
                    )));
                    tasks.push(ExecCloneTask::Expr(cap));
                }
                ExecPlan::Select { input, cols } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::Select(cols)));
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::Drop { input, cols } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::Drop(cols)));
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::Rename { input, pairs } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::Rename(pairs)));
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::Derive { input, items } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::Derive(items)));
                    for it in items.iter().rev() {
                        if let Some(expr) = it.col_expr() {
                            tasks.push(ExecCloneTask::Row(expr));
                        }
                    }
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::Filter { input, pred } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::Filter));
                    tasks.push(ExecCloneTask::Row(pred));
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::Distinct { input, cols } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::Distinct(cols)));
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::DedupeBy {
                    input,
                    keys,
                    order_by,
                    keep,
                } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::DedupeBy(
                        keys, order_by, *keep,
                    )));
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::Sort { input, keys } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::Sort(keys)));
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::Limit { input, n } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::Limit(n)));
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::Join {
                    kind,
                    left,
                    right,
                    on,
                    suffixes,
                } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::Join(
                        *kind, on, suffixes,
                    )));
                    tasks.push(ExecCloneTask::Plan(right));
                    tasks.push(ExecCloneTask::Plan(left));
                }
                ExecPlan::Union { left, right } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::Union));
                    tasks.push(ExecCloneTask::Plan(right));
                    tasks.push(ExecCloneTask::Plan(left));
                }
                ExecPlan::GroupBy { input, keys } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::GroupBy(keys)));
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::Summarize {
                    input,
                    aggs,
                    distinct_key,
                } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::Summarize(
                        aggs,
                        distinct_key,
                    )));
                    for a in aggs.iter().rev() {
                        if let Some(re) = &a.arg {
                            tasks.push(ExecCloneTask::Row(re));
                        }
                    }
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::SuppressSmallGroups {
                    input,
                    min_k,
                    distinct_by,
                    mode,
                } => {
                    tasks.push(ExecCloneTask::BuildPlan(
                        CloneBuildPlan::SuppressSmallGroups(min_k, distinct_by, *mode),
                    ));
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::Shuffle { input, seed } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::Shuffle));
                    tasks.push(ExecCloneTask::Expr(seed));
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::SuppressSmallCells {
                    input,
                    by_cols,
                    min_k,
                    distinct_by,
                } => {
                    tasks.push(ExecCloneTask::BuildPlan(
                        CloneBuildPlan::SuppressSmallCells(by_cols, min_k, distinct_by),
                    ));
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::Window { input, items } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::Window(items)));
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::FillGaps {
                    input,
                    col,
                    step_micros,
                    over,
                    fill,
                } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::FillGaps(
                        col,
                        step_micros,
                        over,
                        fill,
                    )));
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::PivotWider {
                    input,
                    names_from,
                    values_from,
                    static_cols,
                    fill,
                } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::PivotWider(
                        names_from,
                        values_from,
                        static_cols,
                        fill,
                    )));
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::PivotLonger {
                    input,
                    cols,
                    names_to,
                    values_to,
                    value_ty,
                    value_tags,
                } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::PivotLonger(
                        cols, names_to, values_to, value_ty, value_tags,
                    )));
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::Crosstab {
                    input,
                    rows_col,
                    cols_col,
                    values_col,
                    fill,
                } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::Crosstab(
                        rows_col, cols_col, values_col, fill,
                    )));
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::Redact {
                    input,
                    col,
                    replacement,
                } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::Redact(
                        col,
                        replacement,
                    )));
                    tasks.push(ExecCloneTask::Plan(input));
                }
                ExecPlan::Pseudonymize {
                    input,
                    col,
                    secret,
                    version,
                    clears,
                } => {
                    tasks.push(ExecCloneTask::BuildPlan(CloneBuildPlan::Pseudonymize(
                        col, version, clears,
                    )));
                    tasks.push(ExecCloneTask::Expr(secret));
                    tasks.push(ExecCloneTask::Plan(input));
                }
            },
            ExecCloneTask::BuildPlan(op) => match op {
                CloneBuildPlan::SourceExpr => {
                    if let Some(e) = exprs.pop() {
                        plans.push(ExecPlan::SourceExpr(Box::new(e)));
                    }
                }
                CloneBuildPlan::SourceDB(table_name, schema) => {
                    if let Some(cap) = exprs.pop() {
                        plans.push(ExecPlan::SourceDB {
                            cap: Box::new(cap),
                            table_name: table_name.clone(),
                            schema: schema.clone(),
                        });
                    }
                }
                CloneBuildPlan::Select(cols) => {
                    if let Some(input) = plans.pop() {
                        plans.push(ExecPlan::Select {
                            input: Box::new(input),
                            cols: cols.to_vec(),
                        });
                    }
                }
                CloneBuildPlan::Drop(cols) => {
                    if let Some(input) = plans.pop() {
                        plans.push(ExecPlan::Drop {
                            input: Box::new(input),
                            cols: cols.to_vec(),
                        });
                    }
                }
                CloneBuildPlan::Rename(pairs) => {
                    if let Some(input) = plans.pop() {
                        plans.push(ExecPlan::Rename {
                            input: Box::new(input),
                            pairs: pairs.to_vec(),
                        });
                    }
                }
                CloneBuildPlan::Derive(items) => {
                    let row_count = items.iter().filter(|it| it.col_expr().is_some()).count();
                    let start = rows.len().saturating_sub(row_count);
                    let mut row_vals = rows.split_off(start).into_iter();
                    if let Some(input) = plans.pop() {
                        let mut citems = Vec::with_capacity(items.len());
                        for item in items {
                            match item {
                                ExecDeriveItem::ColExpr { name, spec, .. } => {
                                    if let Some(re) = row_vals.next() {
                                        citems.push(ExecDeriveItem::ColExpr {
                                            name: name.clone(),
                                            expr: Box::new(re),
                                            spec: spec.clone(),
                                        });
                                    }
                                }
                                ExecDeriveItem::SummaryCol {
                                    name,
                                    agg_kind,
                                    spec,
                                    ..
                                } => {
                                    if let Some(re) = row_vals.next() {
                                        citems.push(ExecDeriveItem::SummaryCol {
                                            name: name.clone(),
                                            expr: Box::new(re),
                                            agg_kind: *agg_kind,
                                            spec: spec.clone(),
                                        });
                                    }
                                }
                                ExecDeriveItem::BucketCol {
                                    name,
                                    source,
                                    cuts,
                                    labels,
                                } => citems.push(ExecDeriveItem::BucketCol {
                                    name: name.clone(),
                                    source: source.clone(),
                                    cuts: cuts.clone(),
                                    labels: labels.clone(),
                                }),
                                ExecDeriveItem::CoarsenCol {
                                    name,
                                    source,
                                    allow,
                                    other,
                                } => citems.push(ExecDeriveItem::CoarsenCol {
                                    name: name.clone(),
                                    source: source.clone(),
                                    allow: allow.clone(),
                                    other: other.clone(),
                                }),
                            }
                        }
                        plans.push(ExecPlan::Derive {
                            input: Box::new(input),
                            items: citems,
                        });
                    }
                }
                CloneBuildPlan::Filter => {
                    if let (Some(pred), Some(input)) = (rows.pop(), plans.pop()) {
                        plans.push(ExecPlan::Filter {
                            input: Box::new(input),
                            pred,
                        });
                    }
                }
                CloneBuildPlan::Distinct(cols) => {
                    if let Some(input) = plans.pop() {
                        plans.push(ExecPlan::Distinct {
                            input: Box::new(input),
                            cols: cols.to_vec(),
                        });
                    }
                }
                CloneBuildPlan::DedupeBy(keys, order_by, keep) => {
                    if let Some(input) = plans.pop() {
                        plans.push(ExecPlan::DedupeBy {
                            input: Box::new(input),
                            keys: keys.to_vec(),
                            order_by: order_by.to_vec(),
                            keep,
                        });
                    }
                }
                CloneBuildPlan::Sort(keys) => {
                    if let Some(input) = plans.pop() {
                        plans.push(ExecPlan::Sort {
                            input: Box::new(input),
                            keys: keys.to_vec(),
                        });
                    }
                }
                CloneBuildPlan::Limit(n) => {
                    if let Some(input) = plans.pop() {
                        plans.push(ExecPlan::Limit {
                            input: Box::new(input),
                            n: n.clone(),
                        });
                    }
                }
                CloneBuildPlan::Join(kind, on, suffixes) => {
                    if let (Some(right), Some(left)) = (plans.pop(), plans.pop()) {
                        plans.push(ExecPlan::Join {
                            kind,
                            left: Box::new(left),
                            right: Box::new(right),
                            on: on.clone(),
                            suffixes: suffixes.clone(),
                        });
                    }
                }
                CloneBuildPlan::Union => {
                    if let (Some(right), Some(left)) = (plans.pop(), plans.pop()) {
                        plans.push(ExecPlan::Union {
                            left: Box::new(left),
                            right: Box::new(right),
                        });
                    }
                }
                CloneBuildPlan::GroupBy(keys) => {
                    if let Some(input) = plans.pop() {
                        plans.push(ExecPlan::GroupBy {
                            input: Box::new(input),
                            keys: keys.to_vec(),
                        });
                    }
                }
                CloneBuildPlan::Summarize(aggs, distinct_key) => {
                    let arg_count = aggs.iter().filter(|a| a.arg.is_some()).count();
                    let start = rows.len().saturating_sub(arg_count);
                    let mut arg_vals = rows.split_off(start).into_iter();
                    if let Some(input) = plans.pop() {
                        let mut caggs = Vec::with_capacity(aggs.len());
                        for a in aggs {
                            caggs.push(ExecAggItem {
                                name: a.name.clone(),
                                op: a.op,
                                arg: if a.arg.is_some() {
                                    arg_vals.next()
                                } else {
                                    None
                                },
                            });
                        }
                        plans.push(ExecPlan::Summarize {
                            input: Box::new(input),
                            aggs: caggs,
                            distinct_key: distinct_key.clone(),
                        });
                    }
                }
                CloneBuildPlan::SuppressSmallGroups(min_k, distinct_by, mode) => {
                    if let Some(input) = plans.pop() {
                        plans.push(ExecPlan::SuppressSmallGroups {
                            input: Box::new(input),
                            min_k: min_k.clone(),
                            distinct_by: distinct_by.clone(),
                            mode,
                        });
                    }
                }
                CloneBuildPlan::Shuffle => {
                    if let (Some(seed), Some(input)) = (exprs.pop(), plans.pop()) {
                        plans.push(ExecPlan::Shuffle {
                            input: Box::new(input),
                            seed: Box::new(seed),
                        });
                    }
                }
                CloneBuildPlan::SuppressSmallCells(by_cols, min_k, distinct_by) => {
                    if let Some(input) = plans.pop() {
                        plans.push(ExecPlan::SuppressSmallCells {
                            input: Box::new(input),
                            by_cols: by_cols.to_vec(),
                            min_k: min_k.clone(),
                            distinct_by: distinct_by.clone(),
                        });
                    }
                }
                CloneBuildPlan::Window(items) => {
                    if let Some(input) = plans.pop() {
                        plans.push(ExecPlan::Window {
                            input: Box::new(input),
                            items: items.to_vec(),
                        });
                    }
                }
                CloneBuildPlan::FillGaps(col, step_micros, over, fill) => {
                    if let Some(input) = plans.pop() {
                        plans.push(ExecPlan::FillGaps {
                            input: Box::new(input),
                            col: col.clone(),
                            step_micros: step_micros.clone(),
                            over: over.to_vec(),
                            fill: fill.to_vec(),
                        });
                    }
                }
                CloneBuildPlan::PivotWider(names_from, values_from, static_cols, fill) => {
                    if let Some(input) = plans.pop() {
                        plans.push(ExecPlan::PivotWider {
                            input: Box::new(input),
                            names_from: names_from.clone(),
                            values_from: values_from.clone(),
                            static_cols: static_cols.to_vec(),
                            fill: fill.clone(),
                        });
                    }
                }
                CloneBuildPlan::PivotLonger(cols, names_to, values_to, value_ty, value_tags) => {
                    if let Some(input) = plans.pop() {
                        plans.push(ExecPlan::PivotLonger {
                            input: Box::new(input),
                            cols: cols.to_vec(),
                            names_to: names_to.clone(),
                            values_to: values_to.clone(),
                            value_ty: value_ty.clone(),
                            value_tags: value_tags.clone(),
                        });
                    }
                }
                CloneBuildPlan::Crosstab(rows_col, cols_col, values_col, fill) => {
                    if let Some(input) = plans.pop() {
                        plans.push(ExecPlan::Crosstab {
                            input: Box::new(input),
                            rows_col: rows_col.clone(),
                            cols_col: cols_col.clone(),
                            values_col: values_col.clone(),
                            fill: fill.clone(),
                        });
                    }
                }
                CloneBuildPlan::Redact(col, replacement) => {
                    if let Some(input) = plans.pop() {
                        plans.push(ExecPlan::Redact {
                            input: Box::new(input),
                            col: col.clone(),
                            replacement: replacement.to_string(),
                        });
                    }
                }
                CloneBuildPlan::Pseudonymize(col, version, clears) => {
                    if let (Some(secret), Some(input)) = (exprs.pop(), plans.pop()) {
                        plans.push(ExecPlan::Pseudonymize {
                            input: Box::new(input),
                            col: col.clone(),
                            secret: Box::new(secret),
                            version: version.clone(),
                            clears: clears.to_vec(),
                        });
                    }
                }
            },
            ExecCloneTask::Expr(expr) => match expr {
                ExecExpr::Lit(l) => exprs.push(ExecExpr::Lit(l.clone())),
                ExecExpr::Var(v) => exprs.push(ExecExpr::Var(v.clone())),
                ExecExpr::ConstRef(c) => exprs.push(ExecExpr::ConstRef(c.clone())),
                ExecExpr::TableLit { schema, rows: rs } => exprs.push(ExecExpr::TableLit {
                    schema: schema.clone(),
                    rows: rs.clone(),
                }),
                ExecExpr::Lam {
                    params,
                    pc,
                    ret,
                    body,
                } => exprs.push(ExecExpr::Lam {
                    params: params.clone(),
                    pc: pc.clone(),
                    ret: ret.clone(),
                    body: Arc::clone(body),
                }),
                ExecExpr::LetE {
                    name,
                    lty,
                    bound,
                    body,
                } => {
                    tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::LetE(name, lty)));
                    tasks.push(ExecCloneTask::Expr(body));
                    tasks.push(ExecCloneTask::Expr(bound));
                }
                ExecExpr::IfE {
                    cond,
                    then_br,
                    else_br,
                } => {
                    tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::IfE));
                    tasks.push(ExecCloneTask::Expr(else_br));
                    tasks.push(ExecCloneTask::Expr(then_br));
                    tasks.push(ExecCloneTask::Expr(cond));
                }
                ExecExpr::CaseE { scrut, arms } => {
                    tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::CaseE(arms)));
                    for a in arms.iter().rev() {
                        tasks.push(ExecCloneTask::Expr(&a.body));
                    }
                    tasks.push(ExecCloneTask::Expr(scrut));
                }
                ExecExpr::App { fn_expr, args } => {
                    tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::App(args.len())));
                    for a in args.iter().rev() {
                        tasks.push(ExecCloneTask::Expr(a));
                    }
                    tasks.push(ExecCloneTask::Expr(fn_expr));
                }
                ExecExpr::Call { fn_name, args } => {
                    tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::Call(
                        fn_name,
                        args.len(),
                    )));
                    for a in args.iter().rev() {
                        tasks.push(ExecCloneTask::Expr(a));
                    }
                }
                ExecExpr::Join {
                    label,
                    params,
                    rhs,
                    body,
                } => {
                    tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::Join(
                        label, params,
                    )));
                    tasks.push(ExecCloneTask::Expr(body));
                    tasks.push(ExecCloneTask::Expr(rhs));
                }
                ExecExpr::Jump { label, args } => {
                    tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::Jump(
                        label,
                        args.len(),
                    )));
                    for a in args.iter().rev() {
                        tasks.push(ExecCloneTask::Expr(a));
                    }
                }
                ExecExpr::ForLoop {
                    item_var,
                    iter_expr,
                    state_vars,
                    body,
                    after,
                } => {
                    tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::ForLoop(
                        item_var, state_vars,
                    )));
                    tasks.push(ExecCloneTask::Expr(after));
                    tasks.push(ExecCloneTask::Expr(body));
                    tasks.push(ExecCloneTask::Expr(iter_expr));
                }
                ExecExpr::WhileLoop {
                    cond,
                    state_vars,
                    body,
                    after,
                } => {
                    tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::WhileLoop(
                        state_vars,
                    )));
                    tasks.push(ExecCloneTask::Expr(after));
                    tasks.push(ExecCloneTask::Expr(body));
                    tasks.push(ExecCloneTask::Expr(cond));
                }
                ExecExpr::Tuple(xs) => {
                    tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::Tuple(xs.len())));
                    for x in xs.iter().rev() {
                        tasks.push(ExecCloneTask::Expr(x));
                    }
                }
                ExecExpr::Proj { tup, idx } => {
                    tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::Proj(idx)));
                    tasks.push(ExecCloneTask::Expr(tup));
                }
                ExecExpr::Ctor {
                    type_name,
                    ctor_name,
                    args,
                } => {
                    tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::Ctor(
                        type_name,
                        ctor_name,
                        args.len(),
                    )));
                    for a in args.iter().rev() {
                        tasks.push(ExecCloneTask::Expr(a));
                    }
                }
                ExecExpr::Prim { op, args } => {
                    tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::Prim(
                        op,
                        args.len(),
                    )));
                    for a in args.iter().rev() {
                        tasks.push(ExecCloneTask::Expr(a));
                    }
                }
                ExecExpr::Rel(plan) => {
                    tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::Rel));
                    tasks.push(ExecCloneTask::Plan(plan));
                }
                ExecExpr::Host { op, args } => {
                    tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::Host(
                        op,
                        args.len(),
                    )));
                    for a in args.iter().rev() {
                        tasks.push(ExecCloneTask::Expr(a));
                    }
                }
                ExecExpr::Assert {
                    cond,
                    message,
                    show_values,
                } => {
                    tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::Assert(
                        message,
                        *show_values,
                    )));
                    tasks.push(ExecCloneTask::Expr(cond));
                }
                ExecExpr::CheckPromise { ret_var, promise } => match promise {
                    ExecPromise::UniqueCols(cols) => exprs.push(ExecExpr::CheckPromise {
                        ret_var: ret_var.clone(),
                        promise: ExecPromise::UniqueCols(cols.clone()),
                    }),
                    ExecPromise::AllRows(re) => {
                        tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::CheckPromiseAll(
                            ret_var,
                        )));
                        tasks.push(ExecCloneTask::Row(re));
                    }
                    ExecPromise::BoolExpr(e) => {
                        tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::CheckPromiseBool(
                            ret_var,
                        )));
                        tasks.push(ExecCloneTask::Expr(e));
                    }
                },
                ExecExpr::Stop {
                    kind,
                    detail,
                    detail_tags,
                } => {
                    tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::Stop(
                        *kind,
                        detail_tags,
                        detail.is_some(),
                    )));
                    if let Some(d) = detail {
                        tasks.push(ExecCloneTask::Expr(d));
                    }
                }
                ExecExpr::Fail(e) => {
                    tasks.push(ExecCloneTask::BuildExpr(CloneBuildExpr::Fail));
                    tasks.push(ExecCloneTask::Expr(e));
                }
            },
            ExecCloneTask::BuildExpr(op) => match op {
                CloneBuildExpr::LetE(name, lty) => {
                    if let (Some(body), Some(bound)) = (exprs.pop(), exprs.pop()) {
                        exprs.push(ExecExpr::LetE {
                            name: name.clone(),
                            lty: lty.clone(),
                            bound: Box::new(bound),
                            body: Box::new(body),
                        });
                    }
                }
                CloneBuildExpr::IfE => {
                    if let (Some(e), Some(t), Some(c)) = (exprs.pop(), exprs.pop(), exprs.pop()) {
                        exprs.push(ExecExpr::IfE {
                            cond: Box::new(c),
                            then_br: Box::new(t),
                            else_br: Box::new(e),
                        });
                    }
                }
                CloneBuildExpr::CaseE(orig_arms) => {
                    let start = exprs.len().saturating_sub(orig_arms.len());
                    let bodies = exprs.split_off(start);
                    if let Some(scrut) = exprs.pop() {
                        let arms = orig_arms
                            .iter()
                            .zip(bodies)
                            .map(|(a, body)| ExecCaseArm {
                                pattern: a.pattern.clone(),
                                body,
                            })
                            .collect();
                        exprs.push(ExecExpr::CaseE {
                            scrut: Box::new(scrut),
                            arms,
                        });
                    }
                }
                CloneBuildExpr::App(n) => {
                    let start = exprs.len().saturating_sub(n);
                    let args = exprs.split_off(start);
                    if let Some(fn_expr) = exprs.pop() {
                        exprs.push(ExecExpr::App {
                            fn_expr: Box::new(fn_expr),
                            args,
                        });
                    }
                }
                CloneBuildExpr::Call(fn_name, n) => {
                    let start = exprs.len().saturating_sub(n);
                    let args = exprs.split_off(start);
                    exprs.push(ExecExpr::Call {
                        fn_name: fn_name.clone(),
                        args,
                    });
                }
                CloneBuildExpr::Join(label, params) => {
                    if let (Some(body), Some(rhs)) = (exprs.pop(), exprs.pop()) {
                        exprs.push(ExecExpr::Join {
                            label: label.clone(),
                            params: params.to_vec(),
                            rhs: Box::new(rhs),
                            body: Box::new(body),
                        });
                    }
                }
                CloneBuildExpr::Jump(label, n) => {
                    let start = exprs.len().saturating_sub(n);
                    let args = exprs.split_off(start);
                    exprs.push(ExecExpr::Jump {
                        label: label.clone(),
                        args,
                    });
                }
                CloneBuildExpr::ForLoop(item_var, state_vars) => {
                    if let (Some(after), Some(body), Some(iter_expr)) =
                        (exprs.pop(), exprs.pop(), exprs.pop())
                    {
                        exprs.push(ExecExpr::ForLoop {
                            item_var: item_var.clone(),
                            iter_expr: Box::new(iter_expr),
                            state_vars: state_vars.to_vec(),
                            body: Box::new(body),
                            after: Box::new(after),
                        });
                    }
                }
                CloneBuildExpr::WhileLoop(state_vars) => {
                    if let (Some(after), Some(body), Some(cond)) =
                        (exprs.pop(), exprs.pop(), exprs.pop())
                    {
                        exprs.push(ExecExpr::WhileLoop {
                            cond: Box::new(cond),
                            state_vars: state_vars.to_vec(),
                            body: Box::new(body),
                            after: Box::new(after),
                        });
                    }
                }
                CloneBuildExpr::Tuple(n) => {
                    let start = exprs.len().saturating_sub(n);
                    let xs = exprs.split_off(start);
                    exprs.push(ExecExpr::Tuple(xs));
                }
                CloneBuildExpr::Proj(idx) => {
                    if let Some(tup) = exprs.pop() {
                        exprs.push(ExecExpr::Proj {
                            tup: Box::new(tup),
                            idx: idx.clone(),
                        });
                    }
                }
                CloneBuildExpr::Ctor(type_name, ctor_name, n) => {
                    let start = exprs.len().saturating_sub(n);
                    let args = exprs.split_off(start);
                    exprs.push(ExecExpr::Ctor {
                        type_name: type_name.clone(),
                        ctor_name: ctor_name.clone(),
                        args,
                    });
                }
                CloneBuildExpr::Prim(pop, n) => {
                    let start = exprs.len().saturating_sub(n);
                    let args = exprs.split_off(start);
                    exprs.push(ExecExpr::Prim {
                        op: pop.clone(),
                        args,
                    });
                }
                CloneBuildExpr::Rel => {
                    if let Some(p) = plans.pop() {
                        exprs.push(ExecExpr::Rel(Box::new(p)));
                    }
                }
                CloneBuildExpr::Host(hop, n) => {
                    let start = exprs.len().saturating_sub(n);
                    let args = exprs.split_off(start);
                    exprs.push(ExecExpr::Host {
                        op: hop.clone(),
                        args,
                    });
                }
                CloneBuildExpr::Assert(msg, show_values) => {
                    if let Some(cond) = exprs.pop() {
                        exprs.push(ExecExpr::Assert {
                            cond: Box::new(cond),
                            message: msg.to_string(),
                            show_values,
                        });
                    }
                }
                CloneBuildExpr::CheckPromiseAll(ret_var) => {
                    if let Some(re) = rows.pop() {
                        exprs.push(ExecExpr::CheckPromise {
                            ret_var: ret_var.clone(),
                            promise: ExecPromise::AllRows(Box::new(re)),
                        });
                    }
                }
                CloneBuildExpr::CheckPromiseBool(ret_var) => {
                    if let Some(e) = exprs.pop() {
                        exprs.push(ExecExpr::CheckPromise {
                            ret_var: ret_var.clone(),
                            promise: ExecPromise::BoolExpr(Box::new(e)),
                        });
                    }
                }
                CloneBuildExpr::Stop(kind, detail_tags, has_detail) => {
                    let detail = if has_detail {
                        exprs.pop().map(Box::new)
                    } else {
                        None
                    };
                    exprs.push(ExecExpr::Stop {
                        kind,
                        detail,
                        detail_tags: detail_tags.clone(),
                    });
                }
                CloneBuildExpr::Fail => {
                    if let Some(e) = exprs.pop() {
                        exprs.push(ExecExpr::Fail(Box::new(e)));
                    }
                }
            },
        }
    }
    (exprs, plans, rows)
}

impl Clone for ExecExpr {
    fn clone(&self) -> Self {
        let (mut exprs, _, _) = run_exec_clone(ExecCloneTask::Expr(self));
        exprs.pop().unwrap_or(Self::Lit(Literal::Unit))
    }
}

impl Clone for ExecPlan {
    fn clone(&self) -> Self {
        let (_, mut plans, _) = run_exec_clone(ExecCloneTask::Plan(self));
        plans
            .pop()
            .unwrap_or_else(|| Self::SourceExpr(Box::new(ExecExpr::Lit(Literal::Unit))))
    }
}

impl Clone for ExecRowExpr {
    fn clone(&self) -> Self {
        let (_, _, mut rows) = run_exec_clone(ExecCloneTask::Row(self));
        rows.pop().unwrap_or(Self::Lit(Literal::Unit))
    }
}

// ---------------------------------------------------------------------------
// Iterative Drop for ExecExpr / ExecPlan / ExecRowExpr (O(1) Call Stack)
// ---------------------------------------------------------------------------

enum ExecDropNode {
    Expr(ExecExpr),
    Plan(ExecPlan),
    Row(ExecRowExpr),
}

fn push_exec_row_children(re: &mut ExecRowExpr, stack: &mut Vec<ExecDropNode>) {
    match re {
        ExecRowExpr::Lit(_)
        | ExecRowExpr::Col(_)
        | ExecRowExpr::OuterVar(_)
        | ExecRowExpr::ConstRef(_) => {}
        ExecRowExpr::Prim { args, .. } | ExecRowExpr::CallPure { args, .. } => {
            for a in std::mem::take(args) {
                stack.push(ExecDropNode::Row(a));
            }
        }
        ExecRowExpr::IfE {
            cond,
            then_br,
            else_br,
        } => {
            stack.push(ExecDropNode::Row(std::mem::replace(
                cond.as_mut(),
                ExecRowExpr::Lit(Literal::Unit),
            )));
            stack.push(ExecDropNode::Row(std::mem::replace(
                then_br.as_mut(),
                ExecRowExpr::Lit(Literal::Unit),
            )));
            stack.push(ExecDropNode::Row(std::mem::replace(
                else_br.as_mut(),
                ExecRowExpr::Lit(Literal::Unit),
            )));
        }
        ExecRowExpr::Coalesce {
            opt_expr,
            default_expr,
        } => {
            stack.push(ExecDropNode::Row(std::mem::replace(
                opt_expr.as_mut(),
                ExecRowExpr::Lit(Literal::Unit),
            )));
            stack.push(ExecDropNode::Row(std::mem::replace(
                default_expr.as_mut(),
                ExecRowExpr::Lit(Literal::Unit),
            )));
        }
    }
}

fn push_exec_plan_children(plan: &mut ExecPlan, stack: &mut Vec<ExecDropNode>) {
    let dummy_plan = || ExecPlan::SourceExpr(Box::new(ExecExpr::Lit(Literal::Unit)));
    match plan {
        ExecPlan::SourceExpr(e) | ExecPlan::SourceDB { cap: e, .. } => {
            stack.push(ExecDropNode::Expr(std::mem::replace(
                e.as_mut(),
                ExecExpr::Lit(Literal::Unit),
            )));
        }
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
        | ExecPlan::Window { input, .. }
        | ExecPlan::FillGaps { input, .. }
        | ExecPlan::PivotWider { input, .. }
        | ExecPlan::PivotLonger { input, .. }
        | ExecPlan::Crosstab { input, .. }
        | ExecPlan::Redact { input, .. } => {
            stack.push(ExecDropNode::Plan(std::mem::replace(
                input.as_mut(),
                dummy_plan(),
            )));
        }
        ExecPlan::Derive { input, items } => {
            stack.push(ExecDropNode::Plan(std::mem::replace(
                input.as_mut(),
                dummy_plan(),
            )));
            for it in std::mem::take(items) {
                match it {
                    ExecDeriveItem::ColExpr { mut expr, .. }
                    | ExecDeriveItem::SummaryCol { mut expr, .. } => {
                        stack.push(ExecDropNode::Row(std::mem::replace(
                            expr.as_mut(),
                            ExecRowExpr::Lit(Literal::Unit),
                        )));
                    }
                    ExecDeriveItem::BucketCol { .. } | ExecDeriveItem::CoarsenCol { .. } => {}
                }
            }
        }
        ExecPlan::Filter { input, pred } => {
            stack.push(ExecDropNode::Plan(std::mem::replace(
                input.as_mut(),
                dummy_plan(),
            )));
            stack.push(ExecDropNode::Row(std::mem::replace(
                pred,
                ExecRowExpr::Lit(Literal::Unit),
            )));
        }
        ExecPlan::Summarize { input, aggs, .. } => {
            stack.push(ExecDropNode::Plan(std::mem::replace(
                input.as_mut(),
                dummy_plan(),
            )));
            for a in std::mem::take(aggs) {
                if let Some(arg) = a.arg {
                    stack.push(ExecDropNode::Row(arg));
                }
            }
        }
        ExecPlan::Join { left, right, .. } | ExecPlan::Union { left, right } => {
            stack.push(ExecDropNode::Plan(std::mem::replace(
                left.as_mut(),
                dummy_plan(),
            )));
            stack.push(ExecDropNode::Plan(std::mem::replace(
                right.as_mut(),
                dummy_plan(),
            )));
        }
        ExecPlan::Pseudonymize { input, secret, .. }
        | ExecPlan::Shuffle {
            input,
            seed: secret,
        } => {
            stack.push(ExecDropNode::Plan(std::mem::replace(
                input.as_mut(),
                dummy_plan(),
            )));
            stack.push(ExecDropNode::Expr(std::mem::replace(
                secret.as_mut(),
                ExecExpr::Lit(Literal::Unit),
            )));
        }
    }
}

fn push_exec_expr_children(expr: &mut ExecExpr, stack: &mut Vec<ExecDropNode>) {
    match expr {
        ExecExpr::Lit(_) | ExecExpr::Var(_) | ExecExpr::ConstRef(_) | ExecExpr::TableLit { .. } => {
        }
        ExecExpr::LetE { bound, body, .. }
        | ExecExpr::Join {
            rhs: bound, body, ..
        } => {
            stack.push(ExecDropNode::Expr(std::mem::replace(
                bound.as_mut(),
                ExecExpr::Lit(Literal::Unit),
            )));
            stack.push(ExecDropNode::Expr(std::mem::replace(
                body.as_mut(),
                ExecExpr::Lit(Literal::Unit),
            )));
        }
        ExecExpr::IfE {
            cond,
            then_br,
            else_br,
        } => {
            stack.push(ExecDropNode::Expr(std::mem::replace(
                cond.as_mut(),
                ExecExpr::Lit(Literal::Unit),
            )));
            stack.push(ExecDropNode::Expr(std::mem::replace(
                then_br.as_mut(),
                ExecExpr::Lit(Literal::Unit),
            )));
            stack.push(ExecDropNode::Expr(std::mem::replace(
                else_br.as_mut(),
                ExecExpr::Lit(Literal::Unit),
            )));
        }
        ExecExpr::CaseE { scrut, arms } => {
            stack.push(ExecDropNode::Expr(std::mem::replace(
                scrut.as_mut(),
                ExecExpr::Lit(Literal::Unit),
            )));
            for a in std::mem::take(arms) {
                stack.push(ExecDropNode::Expr(a.body));
            }
        }
        ExecExpr::Lam { body, .. } => {
            let taken = std::mem::replace(body, Arc::new(ExecExpr::Lit(Literal::Unit)));
            if let Ok(inner) = Arc::try_unwrap(taken) {
                stack.push(ExecDropNode::Expr(inner));
            }
        }
        ExecExpr::App { fn_expr, args } => {
            stack.push(ExecDropNode::Expr(std::mem::replace(
                fn_expr.as_mut(),
                ExecExpr::Lit(Literal::Unit),
            )));
            for a in std::mem::take(args) {
                stack.push(ExecDropNode::Expr(a));
            }
        }
        ExecExpr::Call { args, .. }
        | ExecExpr::Jump { args, .. }
        | ExecExpr::Tuple(args)
        | ExecExpr::Ctor { args, .. }
        | ExecExpr::Prim { args, .. }
        | ExecExpr::Host { args, .. } => {
            for a in std::mem::take(args) {
                stack.push(ExecDropNode::Expr(a));
            }
        }
        ExecExpr::ForLoop {
            iter_expr,
            body,
            after,
            ..
        } => {
            stack.push(ExecDropNode::Expr(std::mem::replace(
                iter_expr.as_mut(),
                ExecExpr::Lit(Literal::Unit),
            )));
            stack.push(ExecDropNode::Expr(std::mem::replace(
                body.as_mut(),
                ExecExpr::Lit(Literal::Unit),
            )));
            stack.push(ExecDropNode::Expr(std::mem::replace(
                after.as_mut(),
                ExecExpr::Lit(Literal::Unit),
            )));
        }
        ExecExpr::WhileLoop {
            cond, body, after, ..
        } => {
            stack.push(ExecDropNode::Expr(std::mem::replace(
                cond.as_mut(),
                ExecExpr::Lit(Literal::Unit),
            )));
            stack.push(ExecDropNode::Expr(std::mem::replace(
                body.as_mut(),
                ExecExpr::Lit(Literal::Unit),
            )));
            stack.push(ExecDropNode::Expr(std::mem::replace(
                after.as_mut(),
                ExecExpr::Lit(Literal::Unit),
            )));
        }
        ExecExpr::Proj { tup: e, .. } | ExecExpr::Assert { cond: e, .. } | ExecExpr::Fail(e) => {
            stack.push(ExecDropNode::Expr(std::mem::replace(
                e.as_mut(),
                ExecExpr::Lit(Literal::Unit),
            )));
        }
        ExecExpr::Rel(plan) => {
            stack.push(ExecDropNode::Plan(std::mem::replace(
                plan.as_mut(),
                ExecPlan::SourceExpr(Box::new(ExecExpr::Lit(Literal::Unit))),
            )));
        }
        ExecExpr::CheckPromise { promise, .. } => match promise {
            ExecPromise::UniqueCols(_) => {}
            ExecPromise::AllRows(re) => {
                stack.push(ExecDropNode::Row(std::mem::replace(
                    re.as_mut(),
                    ExecRowExpr::Lit(Literal::Unit),
                )));
            }
            ExecPromise::BoolExpr(e) => {
                stack.push(ExecDropNode::Expr(std::mem::replace(
                    e.as_mut(),
                    ExecExpr::Lit(Literal::Unit),
                )));
            }
        },
        ExecExpr::Stop { detail, .. } => {
            if let Some(d) = detail.take() {
                stack.push(ExecDropNode::Expr(*d));
            }
        }
    }
}

fn drain_exec_drop(mut stack: Vec<ExecDropNode>) {
    while let Some(mut node) = stack.pop() {
        match &mut node {
            ExecDropNode::Expr(e) => push_exec_expr_children(e, &mut stack),
            ExecDropNode::Plan(p) => push_exec_plan_children(p, &mut stack),
            ExecDropNode::Row(r) => push_exec_row_children(r, &mut stack),
        }
    }
}

impl Drop for ExecExpr {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        push_exec_expr_children(self, &mut stack);
        drain_exec_drop(stack);
    }
}

impl Drop for ExecPlan {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        push_exec_plan_children(self, &mut stack);
        drain_exec_drop(stack);
    }
}

impl Drop for ExecRowExpr {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        push_exec_row_children(self, &mut stack);
        drain_exec_drop(stack);
    }
}

/// Compiled `promise` postcondition attached to a function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExecPromise {
    UniqueCols(Vec<Ident>),
    AllRows(Box<ExecRowExpr>),
    BoolExpr(Box<ExecExpr>),
}

#[derive(Clone, Debug)]
pub struct ExecFun {
    pub name: Ident,
    pub kind: FunKind,
    pub is_pure: bool,
    pub params: Vec<(Ident, LTy)>,
    pub pc: TagSet,
    pub ret: LTy,
    pub body: ExecExpr,
}

/// Complete lowered Phase 2 executable program.
#[derive(Clone, Debug, Default)]
pub struct ExecProgram {
    pub version: CoreVersion,
    pub tags: Vec<Tag>,
    pub policy: Option<Policy>,
    pub datas: Vec<DataDecl>,
    pub struct_layouts: HashMap<Ident, StructLayout>,
    pub schemas: Vec<CompiledSchema>,
    pub consts: Vec<ConstDecl>,
    pub funs: Vec<ExecFun>,
    pub entry: Option<Ident>,
    pub metadata: CompilerMetadata,
}

impl ExecProgram {
    #[must_use]
    pub fn find_schema(&self, name: &str) -> Option<&CompiledSchema> {
        self.schemas.iter().find(|s| s.decl.name == name)
    }

    #[must_use]
    pub fn find_fun(&self, name: &str) -> Option<&ExecFun> {
        self.funs.iter().find(|f| f.name == name)
    }

    #[must_use]
    pub fn find_const(&self, name: &str) -> Option<&ConstDecl> {
        self.consts.iter().find(|c| c.name == name)
    }

    #[must_use]
    pub fn min_group_floor(&self) -> BigInt {
        let default_floor = BigInt::from(5u64);
        match &self.policy {
            None => default_floor,
            Some(p) => p.min_group_size.clone().max(default_floor),
        }
    }

    #[must_use]
    pub fn min_cell_floor(&self) -> BigInt {
        let default_floor = BigInt::from(2u64);
        match &self.policy {
            None => default_floor,
            Some(p) => p.min_group_size.clone().max(default_floor),
        }
    }

    /// Extract a pure Core IR v0.1 [`Program`] if every construct in `self` lies within
    /// the Lean-verified Core IR v0.1 subset, or a short name for the first construct outside it.
    pub fn try_to_core_program(&self) -> Result<Program, String> {
        let mut funs = Vec::with_capacity(self.funs.len());
        for f in &self.funs {
            if f.params
                .iter()
                .any(|(_, l)| ty_uses_phase7_local_cap(&l.ty))
                || ty_uses_phase7_local_cap(&f.ret.ty)
            {
                return Err("a `LocalHttpAllow` or `LocalSocketAllow` capability".to_string());
            }
            let body = try_exec_expr_to_core(&f.body)?;
            funs.push(FunDecl {
                name: f.name.clone(),
                kind: f.kind,
                is_pure: f.is_pure,
                params: f.params.clone(),
                pc: f.pc.clone(),
                ret: f.ret.clone(),
                body,
            });
        }
        if let Some(p) = &self.policy
            && (p.forbid_local_http
                || p.forbid_local_socket
                || p.forbid_raw_sql
                || p.forbid_https
                || p.forbid_write_files
                || p.forbid_secret
                || p.require_attestation
                || !p.trusted_pubkeys.is_empty()
                || !p.allow_local_http.is_empty()
                || !p.allow_local_socket.is_empty())
        {
            return Err("a `forbid` or local-network rule in `dana.policy`".to_string());
        }
        // Include any custom tags referenced by a repository-wide `dana.policy` so Core IR v0.1's
        // closed-world policy tag validation accepts programs that don't use every repo-wide tag.
        let mut tags = self.tags.clone();
        if let Some(p) = &self.policy {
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
            for rule in &p.allow_write {
                push_custom(&rule.tags);
            }
        }
        tags.retain(|t| !BUILT_IN_TAGS.contains(&t.as_str()));
        tags.sort();
        tags.dedup();
        Ok(Program {
            version: self.version,
            tags,
            policy: self.policy.clone(),
            datas: self.datas.clone(),
            schemas: self.schemas.iter().map(|s| s.decl.clone()).collect(),
            consts: self.consts.clone(),
            funs,
            entry: self.entry.clone(),
            metadata: self.metadata.clone(),
        })
    }
}

fn ty_uses_phase7_local_cap(ty: &Ty) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            Ty::LocalHttpAllow { .. } | Ty::LocalSocketAllow { .. } => return true,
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
            Ty::Fn { params, ret, .. } => {
                for p in params {
                    stack.push(&p.ty);
                }
                stack.push(&ret.ty);
            }
            _ => {}
        }
    }
    false
}

enum ConvTask<'a> {
    Expr(&'a ExecExpr),
    Plan(&'a ExecPlan),
    Row(&'a ExecRowExpr),
    BuildExpr(BuildExprOp<'a>),
    BuildPlan(BuildPlanOp<'a>),
    BuildRow(BuildRowOp<'a>),
}

enum BuildRowOp<'a> {
    Prim(&'a PrimOp, usize),
    IfE,
    Coalesce,
    CallPure(&'a Ident, usize),
}

enum BuildPlanOp<'a> {
    SourceExpr,
    SourceDB(&'a Ident, &'a TableTy),
    Select(&'a [Ident]),
    Drop(&'a [Ident]),
    Rename(&'a [(Ident, Ident)]),
    Derive(&'a [ExecDeriveItem]),
    Filter,
    Distinct(&'a [Ident]),
    Sort(&'a [(Ident, SortDir)]),
    Limit(&'a BigInt),
    Join(JoinKind, &'a JoinOn, &'a Suffixes),
    Union,
    GroupBy(&'a [Ident]),
    Summarize(&'a [ExecAggItem], &'a Option<Ident>),
    SuppressSmallGroups(&'a BigInt, &'a Option<Ident>, SuppressMode),
    SuppressSmallCells(&'a [Ident], &'a BigInt, &'a Option<Ident>),
    Window(&'a [WindowItem]),
    FillGaps(&'a Ident, &'a BigInt, &'a [Ident], &'a [(Ident, Literal)]),
    PivotWider(&'a Ident, &'a Ident, &'a [Ident], &'a Literal),
    Crosstab(&'a Ident, &'a Ident, &'a Ident, &'a Literal),
    Redact(&'a Ident, &'a str),
    Pseudonymize(&'a Ident),
}

enum BuildExprOp<'a> {
    LetE(&'a Ident, &'a LTy),
    IfE,
    CaseE(Vec<(Ident, Vec<Ident>)>),
    Lam(&'a [(Ident, LTy)], &'a TagSet, &'a LTy),
    App(usize),
    Call(&'a Ident, usize),
    Join(&'a Ident, &'a [(Ident, LTy)]),
    Jump(&'a Ident, usize),
    Tuple(usize),
    Proj(&'a BigInt),
    Ctor(&'a Ident, &'a Ident, usize),
    Prim(&'a PrimOp, usize),
    Rel,
    Host(&'a HostOp, usize),
    Stop(BugKind, bool),
    Fail,
}

const CONVERSION_DEFECT: &str = "an internal Core IR conversion defect";
const NESTED_PATTERN: &str = "a `case` pattern that is not a constructor with plain bindings";

fn pop_n<T>(v: &mut Vec<T>, n: usize) -> Result<Vec<T>, &'static str> {
    let start = v.len().checked_sub(n).ok_or(CONVERSION_DEFECT)?;
    Ok(v.split_off(start))
}

fn pop_one<T>(v: &mut Vec<T>) -> Result<T, &'static str> {
    v.pop().ok_or(CONVERSION_DEFECT)
}

fn extension_name(op: &dyn std::fmt::Debug) -> String {
    let debug = format!("{op:?}");
    let variant = debug
        .split(|c: char| !c.is_alphanumeric())
        .next()
        .unwrap_or_default();
    format!("the runtime extension `{variant}`")
}

fn prim_outside_core(op: &ExecPrimOp) -> String {
    match op {
        ExecPrimOp::ValToText => "string interpolation of a non-`Text` value".to_string(),
        ExecPrimOp::RebindFakeSecret(_) => "spec `Secret.fake` variable coercion".to_string(),
        _ => extension_name(op),
    }
}

fn host_outside_core(op: &ExecHostOp) -> String {
    match op {
        ExecHostOp::ReadCsvEx {
            error_on_bad_rows,
            coerce_integral_floats,
            ..
        } => {
            let option = if *error_on_bad_rows {
                "on_bad_rows"
            } else if *coerce_integral_floats {
                "coerce_integral_floats"
            } else {
                "require_verified"
            };
            format!("`read_csv` with `{option}:`")
        }
        _ => extension_name(op),
    }
}

/// Iterative O(1)-stack conversion from [`ExecExpr`] to Core IR v0.1 [`Expr`], or a short name
/// for the first construct outside Core IR v0.1.
fn try_exec_expr_to_core(root: &ExecExpr) -> Result<Expr, String> {
    let mut tasks = vec![ConvTask::Expr(root)];
    let mut exprs: Vec<Expr> = Vec::new();
    let mut plans: Vec<Plan> = Vec::new();
    let mut rows: Vec<RowExpr> = Vec::new();

    while let Some(task) = tasks.pop() {
        match task {
            ConvTask::Row(re) => match re {
                ExecRowExpr::Lit(l) => rows.push(RowExpr::Lit(l.clone())),
                ExecRowExpr::Col(c) => rows.push(RowExpr::Col(c.clone())),
                ExecRowExpr::OuterVar(v) => rows.push(RowExpr::OuterVar(v.clone())),
                ExecRowExpr::ConstRef(c) => rows.push(RowExpr::ConstRef(c.clone())),
                ExecRowExpr::Prim { op, args } => {
                    let ExecPrimOp::Core(cop) = op else {
                        return Err(prim_outside_core(op));
                    };
                    tasks.push(ConvTask::BuildRow(BuildRowOp::Prim(cop, args.len())));
                    for a in args.iter().rev() {
                        tasks.push(ConvTask::Row(a));
                    }
                }
                ExecRowExpr::IfE {
                    cond,
                    then_br,
                    else_br,
                } => {
                    tasks.push(ConvTask::BuildRow(BuildRowOp::IfE));
                    tasks.push(ConvTask::Row(else_br));
                    tasks.push(ConvTask::Row(then_br));
                    tasks.push(ConvTask::Row(cond));
                }
                ExecRowExpr::Coalesce {
                    opt_expr,
                    default_expr,
                } => {
                    tasks.push(ConvTask::BuildRow(BuildRowOp::Coalesce));
                    tasks.push(ConvTask::Row(default_expr));
                    tasks.push(ConvTask::Row(opt_expr));
                }
                ExecRowExpr::CallPure { fn_name, args } => {
                    tasks.push(ConvTask::BuildRow(BuildRowOp::CallPure(
                        fn_name,
                        args.len(),
                    )));
                    for a in args.iter().rev() {
                        tasks.push(ConvTask::Row(a));
                    }
                }
            },
            ConvTask::BuildRow(op) => match op {
                BuildRowOp::Prim(cop, n) => {
                    let args = pop_n(&mut rows, n)?;
                    rows.push(RowExpr::Prim {
                        op: cop.clone(),
                        args,
                    });
                }
                BuildRowOp::IfE => {
                    let else_br = Box::new(pop_one(&mut rows)?);
                    let then_br = Box::new(pop_one(&mut rows)?);
                    let cond = Box::new(pop_one(&mut rows)?);
                    rows.push(RowExpr::IfE {
                        cond,
                        then_br,
                        else_br,
                    });
                }
                BuildRowOp::Coalesce => {
                    let default_expr = Box::new(pop_one(&mut rows)?);
                    let opt_expr = Box::new(pop_one(&mut rows)?);
                    rows.push(RowExpr::Coalesce {
                        opt_expr,
                        default_expr,
                    });
                }
                BuildRowOp::CallPure(fn_name, n) => {
                    let args = pop_n(&mut rows, n)?;
                    rows.push(RowExpr::CallPure {
                        fn_name: fn_name.clone(),
                        args,
                    });
                }
            },
            ConvTask::Plan(plan) => match plan {
                ExecPlan::SourceExpr(e) => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::SourceExpr));
                    tasks.push(ConvTask::Expr(e));
                }
                ExecPlan::SourceDB {
                    cap,
                    table_name,
                    schema,
                } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::SourceDB(
                        table_name, schema,
                    )));
                    tasks.push(ConvTask::Expr(cap));
                }
                ExecPlan::Select { input, cols } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::Select(cols)));
                    tasks.push(ConvTask::Plan(input));
                }
                ExecPlan::Drop { input, cols } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::Drop(cols)));
                    tasks.push(ConvTask::Plan(input));
                }
                ExecPlan::Rename { input, pairs } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::Rename(pairs)));
                    tasks.push(ConvTask::Plan(input));
                }
                ExecPlan::Derive { input, items } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::Derive(items)));
                    for it in items.iter().rev() {
                        if let Some(expr) = it.col_expr() {
                            tasks.push(ConvTask::Row(expr));
                        }
                    }
                    tasks.push(ConvTask::Plan(input));
                }
                ExecPlan::Filter { input, pred } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::Filter));
                    tasks.push(ConvTask::Row(pred));
                    tasks.push(ConvTask::Plan(input));
                }
                ExecPlan::Distinct { input, cols } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::Distinct(cols)));
                    tasks.push(ConvTask::Plan(input));
                }
                ExecPlan::Sort { input, keys } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::Sort(keys)));
                    tasks.push(ConvTask::Plan(input));
                }
                ExecPlan::Limit { input, n } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::Limit(n)));
                    tasks.push(ConvTask::Plan(input));
                }
                ExecPlan::Join {
                    kind,
                    left,
                    right,
                    on,
                    suffixes,
                } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::Join(*kind, on, suffixes)));
                    tasks.push(ConvTask::Plan(right));
                    tasks.push(ConvTask::Plan(left));
                }
                ExecPlan::Union { left, right } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::Union));
                    tasks.push(ConvTask::Plan(right));
                    tasks.push(ConvTask::Plan(left));
                }
                ExecPlan::GroupBy { input, keys } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::GroupBy(keys)));
                    tasks.push(ConvTask::Plan(input));
                }
                ExecPlan::Summarize {
                    input,
                    aggs,
                    distinct_key,
                } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::Summarize(
                        aggs,
                        distinct_key,
                    )));
                    for a in aggs.iter().rev() {
                        if let Some(re) = &a.arg {
                            tasks.push(ConvTask::Row(re));
                        }
                    }
                    tasks.push(ConvTask::Plan(input));
                }
                ExecPlan::SuppressSmallGroups {
                    input,
                    min_k,
                    distinct_by,
                    mode,
                } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::SuppressSmallGroups(
                        min_k,
                        distinct_by,
                        *mode,
                    )));
                    tasks.push(ConvTask::Plan(input));
                }
                ExecPlan::Window { input, items } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::Window(items)));
                    tasks.push(ConvTask::Plan(input));
                }
                ExecPlan::FillGaps {
                    input,
                    col,
                    step_micros,
                    over,
                    fill,
                } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::FillGaps(
                        col,
                        step_micros,
                        over,
                        fill,
                    )));
                    tasks.push(ConvTask::Plan(input));
                }
                ExecPlan::PivotWider {
                    input,
                    names_from,
                    values_from,
                    static_cols,
                    fill,
                } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::PivotWider(
                        names_from,
                        values_from,
                        static_cols,
                        fill,
                    )));
                    tasks.push(ConvTask::Plan(input));
                }
                ExecPlan::PivotLonger { .. } => return Err("`pivot_longer`".to_string()),
                ExecPlan::Shuffle { .. } => return Err("`shuffle`".to_string()),
                ExecPlan::SuppressSmallCells {
                    input,
                    by_cols,
                    min_k,
                    distinct_by,
                } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::SuppressSmallCells(
                        by_cols,
                        min_k,
                        distinct_by,
                    )));
                    tasks.push(ConvTask::Plan(input));
                }
                ExecPlan::DedupeBy { .. } => return Err("`dedupe_by`".to_string()),
                ExecPlan::Crosstab {
                    input,
                    rows_col,
                    cols_col,
                    values_col,
                    fill,
                } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::Crosstab(
                        rows_col, cols_col, values_col, fill,
                    )));
                    tasks.push(ConvTask::Plan(input));
                }
                ExecPlan::Redact {
                    input,
                    col,
                    replacement,
                } => {
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::Redact(col, replacement)));
                    tasks.push(ConvTask::Plan(input));
                }
                ExecPlan::Pseudonymize {
                    input,
                    col,
                    secret,
                    version,
                    clears,
                } => {
                    if version.is_some() || clears.as_slice() != ["pii"] {
                        return Err("`pseudonymize` with `version:` or `clears:`".to_string());
                    }
                    tasks.push(ConvTask::BuildPlan(BuildPlanOp::Pseudonymize(col)));
                    tasks.push(ConvTask::Expr(secret));
                    tasks.push(ConvTask::Plan(input));
                }
            },
            ConvTask::BuildPlan(op) => match op {
                BuildPlanOp::SourceExpr => {
                    plans.push(Plan::SourceExpr(Box::new(pop_one(&mut exprs)?)));
                }
                BuildPlanOp::SourceDB(table_name, schema) => {
                    plans.push(Plan::SourceDB {
                        cap: Box::new(pop_one(&mut exprs)?),
                        table_name: table_name.clone(),
                        schema: schema.clone(),
                    });
                }
                BuildPlanOp::Select(cols) => {
                    let input = Box::new(pop_one(&mut plans)?);
                    plans.push(Plan::Select {
                        input,
                        cols: cols.to_vec(),
                    });
                }
                BuildPlanOp::Drop(cols) => {
                    let input = Box::new(pop_one(&mut plans)?);
                    plans.push(Plan::Drop {
                        input,
                        cols: cols.to_vec(),
                    });
                }
                BuildPlanOp::Rename(pairs) => {
                    let input = Box::new(pop_one(&mut plans)?);
                    plans.push(Plan::Rename {
                        input,
                        // `ExecPlan::Rename` stores `(old_name, new_name)`, while Core IR
                        // `Plan::Rename` stores `(new_name, old_name)`.
                        pairs: pairs
                            .iter()
                            .map(|(old_n, new_n)| (new_n.clone(), old_n.clone()))
                            .collect(),
                    });
                }
                BuildPlanOp::Derive(items) => {
                    let row_count = items.iter().filter(|it| it.col_expr().is_some()).count();
                    let mut row_vals = pop_n(&mut rows, row_count)?.into_iter();
                    let input = Box::new(pop_one(&mut plans)?);
                    let mut citems = Vec::with_capacity(items.len());
                    for item in items {
                        match item {
                            ExecDeriveItem::ColExpr { name, .. }
                            | ExecDeriveItem::SummaryCol { name, .. } => {
                                citems.push(DeriveItem::ColExpr {
                                    name: name.clone(),
                                    expr: Box::new(row_vals.next().ok_or(CONVERSION_DEFECT)?),
                                });
                            }
                            ExecDeriveItem::BucketCol {
                                name,
                                source,
                                cuts,
                                labels,
                            } => citems.push(DeriveItem::BucketCol {
                                name: name.clone(),
                                source: source.clone(),
                                cuts: cuts.clone(),
                                labels: labels.clone(),
                            }),
                            ExecDeriveItem::CoarsenCol {
                                name,
                                source,
                                allow,
                                other,
                            } => citems.push(DeriveItem::CoarsenCol {
                                name: name.clone(),
                                source: source.clone(),
                                allow: allow.clone(),
                                other: other.clone(),
                            }),
                        }
                    }
                    plans.push(Plan::Derive {
                        input,
                        items: citems,
                    });
                }
                BuildPlanOp::Filter => {
                    let pred = pop_one(&mut rows)?;
                    let input = Box::new(pop_one(&mut plans)?);
                    plans.push(Plan::Filter { input, pred });
                }
                BuildPlanOp::Distinct(cols) => {
                    let input = Box::new(pop_one(&mut plans)?);
                    plans.push(Plan::Distinct {
                        input,
                        cols: cols.to_vec(),
                    });
                }
                BuildPlanOp::Sort(keys) => {
                    let input = Box::new(pop_one(&mut plans)?);
                    plans.push(Plan::Sort {
                        input,
                        keys: keys.to_vec(),
                    });
                }
                BuildPlanOp::Limit(n) => {
                    let input = Box::new(pop_one(&mut plans)?);
                    plans.push(Plan::Limit {
                        input,
                        n: n.clone(),
                    });
                }
                BuildPlanOp::Join(kind, on, suffixes) => {
                    let right = Box::new(pop_one(&mut plans)?);
                    let left = Box::new(pop_one(&mut plans)?);
                    plans.push(Plan::Join {
                        kind,
                        left,
                        right,
                        on: on.clone(),
                        suffixes: suffixes.clone(),
                    });
                }
                BuildPlanOp::Union => {
                    let right = Box::new(pop_one(&mut plans)?);
                    let left = Box::new(pop_one(&mut plans)?);
                    plans.push(Plan::Union { left, right });
                }
                BuildPlanOp::GroupBy(keys) => {
                    let input = Box::new(pop_one(&mut plans)?);
                    plans.push(Plan::GroupBy {
                        input,
                        keys: keys.to_vec(),
                    });
                }
                BuildPlanOp::Summarize(aggs, distinct_key) => {
                    let arg_count = aggs.iter().filter(|a| a.arg.is_some()).count();
                    let mut arg_vals = pop_n(&mut rows, arg_count)?.into_iter();
                    let input = Box::new(pop_one(&mut plans)?);
                    let mut caggs = Vec::with_capacity(aggs.len());
                    for a in aggs {
                        let ExecAggOp::Core(cop) = a.op else {
                            return Err("`count_if`".to_string());
                        };
                        let arg = if a.arg.is_some() {
                            Some(arg_vals.next().ok_or(CONVERSION_DEFECT)?)
                        } else {
                            None
                        };
                        caggs.push(AggItem {
                            name: a.name.clone(),
                            op: cop,
                            arg,
                        });
                    }
                    plans.push(Plan::Summarize {
                        input,
                        aggs: caggs,
                        distinct_key: distinct_key.clone(),
                    });
                }
                BuildPlanOp::SuppressSmallGroups(min_k, distinct_by, mode) => {
                    let input = Box::new(pop_one(&mut plans)?);
                    plans.push(Plan::SuppressSmallGroups {
                        input,
                        min_k: min_k.clone(),
                        distinct_by: distinct_by.clone(),
                        mode,
                    });
                }
                BuildPlanOp::SuppressSmallCells(by_cols, min_k, distinct_by) => {
                    let input = Box::new(pop_one(&mut plans)?);
                    plans.push(Plan::SuppressSmallCells {
                        input,
                        by_cols: by_cols.to_vec(),
                        min_k: min_k.clone(),
                        distinct_by: distinct_by.clone(),
                    });
                }
                BuildPlanOp::Window(items) => {
                    let input = Box::new(pop_one(&mut plans)?);
                    plans.push(Plan::Window {
                        input,
                        items: items.to_vec(),
                    });
                }
                BuildPlanOp::FillGaps(col, step_micros, over, fill) => {
                    let input = Box::new(pop_one(&mut plans)?);
                    plans.push(Plan::FillGaps {
                        input,
                        col: col.clone(),
                        step_micros: step_micros.clone(),
                        over: over.to_vec(),
                        fill: fill.to_vec(),
                    });
                }
                BuildPlanOp::PivotWider(names_from, values_from, static_cols, fill) => {
                    let input = Box::new(pop_one(&mut plans)?);
                    plans.push(Plan::PivotWider {
                        input,
                        names_from: names_from.clone(),
                        values_from: values_from.clone(),
                        static_cols: static_cols.to_vec(),
                        fill: fill.clone(),
                    });
                }
                BuildPlanOp::Crosstab(rows_col, cols_col, values_col, fill) => {
                    let input = Box::new(pop_one(&mut plans)?);
                    plans.push(Plan::Crosstab {
                        input,
                        rows_col: rows_col.clone(),
                        cols_col: cols_col.clone(),
                        values_col: values_col.clone(),
                        fill: fill.clone(),
                    });
                }
                BuildPlanOp::Redact(col, replacement) => {
                    let input = Box::new(pop_one(&mut plans)?);
                    plans.push(Plan::Redact {
                        input,
                        col: col.clone(),
                        replacement: replacement.to_string(),
                    });
                }
                BuildPlanOp::Pseudonymize(col) => {
                    let secret = Box::new(pop_one(&mut exprs)?);
                    let input = Box::new(pop_one(&mut plans)?);
                    plans.push(Plan::Pseudonymize {
                        input,
                        col: col.clone(),
                        secret,
                        version: None,
                        clears: vec!["pii".to_string()],
                    });
                }
            },
            ConvTask::Expr(expr) => match expr {
                ExecExpr::Lit(l) => exprs.push(Expr::Lit(l.clone())),
                ExecExpr::Var(v) => exprs.push(Expr::Var(v.clone())),
                ExecExpr::ConstRef(c) => exprs.push(Expr::ConstRef(c.clone())),
                ExecExpr::TableLit { schema, rows: rs } => exprs.push(Expr::TableLit {
                    schema: schema.clone(),
                    rows: rs.clone(),
                }),
                ExecExpr::LetE {
                    name,
                    lty,
                    bound,
                    body,
                } => {
                    tasks.push(ConvTask::BuildExpr(BuildExprOp::LetE(name, lty)));
                    tasks.push(ConvTask::Expr(body));
                    tasks.push(ConvTask::Expr(bound));
                }
                ExecExpr::IfE {
                    cond,
                    then_br,
                    else_br,
                } => {
                    tasks.push(ConvTask::BuildExpr(BuildExprOp::IfE));
                    tasks.push(ConvTask::Expr(else_br));
                    tasks.push(ConvTask::Expr(then_br));
                    tasks.push(ConvTask::Expr(cond));
                }
                ExecExpr::CaseE { scrut, arms } => {
                    let mut arm_meta = Vec::with_capacity(arms.len());
                    for a in arms {
                        let pair = match &a.pattern {
                            ExecPattern::Ctor { ctor, args } => {
                                let mut binders = Vec::with_capacity(args.len());
                                for (arg_idx, arg) in args.iter().enumerate() {
                                    match arg {
                                        ExecPattern::Bind(id) => binders.push(id.clone()),
                                        ExecPattern::Wildcard => {
                                            binders.push(format!("_w{arg_idx}"));
                                        }
                                        _ => return Err(NESTED_PATTERN.to_string()),
                                    }
                                }
                                (ctor.clone(), binders)
                            }
                            ExecPattern::Wildcard => ("_".to_string(), Vec::new()),
                            _ => return Err(NESTED_PATTERN.to_string()),
                        };
                        arm_meta.push(pair);
                    }
                    tasks.push(ConvTask::BuildExpr(BuildExprOp::CaseE(arm_meta)));
                    for a in arms.iter().rev() {
                        tasks.push(ConvTask::Expr(&a.body));
                    }
                    tasks.push(ConvTask::Expr(scrut));
                }
                ExecExpr::Lam {
                    params,
                    pc,
                    ret,
                    body,
                } => {
                    tasks.push(ConvTask::BuildExpr(BuildExprOp::Lam(params, pc, ret)));
                    tasks.push(ConvTask::Expr(body));
                }
                ExecExpr::App { fn_expr, args } => {
                    tasks.push(ConvTask::BuildExpr(BuildExprOp::App(args.len())));
                    for a in args.iter().rev() {
                        tasks.push(ConvTask::Expr(a));
                    }
                    tasks.push(ConvTask::Expr(fn_expr));
                }
                ExecExpr::Call { fn_name, args } => {
                    tasks.push(ConvTask::BuildExpr(BuildExprOp::Call(fn_name, args.len())));
                    for a in args.iter().rev() {
                        tasks.push(ConvTask::Expr(a));
                    }
                }
                ExecExpr::Join {
                    label,
                    params,
                    rhs,
                    body,
                } => {
                    tasks.push(ConvTask::BuildExpr(BuildExprOp::Join(label, params)));
                    tasks.push(ConvTask::Expr(body));
                    tasks.push(ConvTask::Expr(rhs));
                }
                ExecExpr::Jump { label, args } => {
                    tasks.push(ConvTask::BuildExpr(BuildExprOp::Jump(label, args.len())));
                    for a in args.iter().rev() {
                        tasks.push(ConvTask::Expr(a));
                    }
                }
                ExecExpr::Tuple(xs) => {
                    tasks.push(ConvTask::BuildExpr(BuildExprOp::Tuple(xs.len())));
                    for x in xs.iter().rev() {
                        tasks.push(ConvTask::Expr(x));
                    }
                }
                ExecExpr::Proj { tup, idx } => {
                    tasks.push(ConvTask::BuildExpr(BuildExprOp::Proj(idx)));
                    tasks.push(ConvTask::Expr(tup));
                }
                ExecExpr::Ctor {
                    type_name,
                    ctor_name,
                    args,
                } => {
                    tasks.push(ConvTask::BuildExpr(BuildExprOp::Ctor(
                        type_name,
                        ctor_name,
                        args.len(),
                    )));
                    for a in args.iter().rev() {
                        tasks.push(ConvTask::Expr(a));
                    }
                }
                ExecExpr::Prim { op, args } => {
                    let ExecPrimOp::Core(cop) = op else {
                        return Err(prim_outside_core(op));
                    };
                    // Phase 4B surface `Stats.corr` returns `Float`, whereas Core IR v0.1
                    // `PrimOp::StatsCorr` checks as `Option(Float)`.
                    if matches!(cop, PrimOp::StatsCorr { .. }) {
                        return Err("`Stats.corr`".to_string());
                    }
                    tasks.push(ConvTask::BuildExpr(BuildExprOp::Prim(cop, args.len())));
                    for a in args.iter().rev() {
                        tasks.push(ConvTask::Expr(a));
                    }
                }
                ExecExpr::Rel(plan) => {
                    tasks.push(ConvTask::BuildExpr(BuildExprOp::Rel));
                    tasks.push(ConvTask::Plan(plan));
                }
                ExecExpr::Host { op, args } => {
                    let ExecHostOp::Core(cop) = op else {
                        return Err(host_outside_core(op));
                    };
                    if matches!(cop, HostOp::DeclassifyApprove(_)) {
                        return Err("`approve` on a `Declassify` capability".to_string());
                    }
                    tasks.push(ConvTask::BuildExpr(BuildExprOp::Host(cop, args.len())));
                    for a in args.iter().rev() {
                        tasks.push(ConvTask::Expr(a));
                    }
                }
                ExecExpr::Stop { kind, detail, .. } => {
                    tasks.push(ConvTask::BuildExpr(BuildExprOp::Stop(
                        *kind,
                        detail.is_some(),
                    )));
                    if let Some(d) = detail {
                        tasks.push(ConvTask::Expr(d));
                    }
                }
                ExecExpr::Fail(e) => {
                    if matches!(
                        **e,
                        ExecExpr::Prim {
                            op: ExecPrimOp::ValToText,
                            ..
                        }
                    ) {
                        return Err("`try` in a function that does not return `Result`".to_string());
                    }
                    tasks.push(ConvTask::BuildExpr(BuildExprOp::Fail));
                    tasks.push(ConvTask::Expr(e));
                }
                ExecExpr::ForLoop { .. } => return Err("a `for` loop".to_string()),
                ExecExpr::WhileLoop { .. } => return Err("a `while` loop".to_string()),
                ExecExpr::Assert { .. } => return Err("`assert`".to_string()),
                ExecExpr::CheckPromise { .. } => return Err("a `promise` check".to_string()),
            },
            ConvTask::BuildExpr(op) => match op {
                BuildExprOp::LetE(name, lty) => {
                    let body = Box::new(pop_one(&mut exprs)?);
                    let bound = Box::new(pop_one(&mut exprs)?);
                    exprs.push(Expr::LetE {
                        name: name.clone(),
                        lty: lty.clone(),
                        bound,
                        body,
                    });
                }
                BuildExprOp::IfE => {
                    let else_br = Box::new(pop_one(&mut exprs)?);
                    let then_br = Box::new(pop_one(&mut exprs)?);
                    let cond = Box::new(pop_one(&mut exprs)?);
                    exprs.push(Expr::IfE {
                        cond,
                        then_br,
                        else_br,
                    });
                }
                BuildExprOp::CaseE(meta) => {
                    let bodies = pop_n(&mut exprs, meta.len())?;
                    let scrut = Box::new(pop_one(&mut exprs)?);
                    let arms = meta
                        .into_iter()
                        .zip(bodies)
                        .map(|((ctor, binders), body)| CaseArm {
                            ctor,
                            binders,
                            body,
                        })
                        .collect();
                    exprs.push(Expr::CaseE { scrut, arms });
                }
                BuildExprOp::Lam(params, pc, ret) => {
                    let body = Arc::new(pop_one(&mut exprs)?);
                    exprs.push(Expr::Lam {
                        params: params.to_vec(),
                        pc: pc.clone(),
                        ret: ret.clone(),
                        body,
                    });
                }
                BuildExprOp::App(n) => {
                    let args = pop_n(&mut exprs, n)?;
                    let fn_expr = Box::new(pop_one(&mut exprs)?);
                    exprs.push(Expr::App { fn_expr, args });
                }
                BuildExprOp::Call(fn_name, n) => {
                    let args = pop_n(&mut exprs, n)?;
                    exprs.push(Expr::Call {
                        fn_name: fn_name.clone(),
                        args,
                    });
                }
                BuildExprOp::Join(label, params) => {
                    let body = Box::new(pop_one(&mut exprs)?);
                    let rhs = Box::new(pop_one(&mut exprs)?);
                    exprs.push(Expr::Join {
                        label: label.clone(),
                        params: params.to_vec(),
                        rhs,
                        body,
                    });
                }
                BuildExprOp::Jump(label, n) => {
                    let args = pop_n(&mut exprs, n)?;
                    exprs.push(Expr::Jump {
                        label: label.clone(),
                        args,
                    });
                }
                BuildExprOp::Tuple(n) => {
                    let xs = pop_n(&mut exprs, n)?;
                    exprs.push(Expr::Tuple(xs));
                }
                BuildExprOp::Proj(idx) => {
                    let tup = Box::new(pop_one(&mut exprs)?);
                    exprs.push(Expr::Proj {
                        tup,
                        idx: idx.clone(),
                    });
                }
                BuildExprOp::Ctor(type_name, ctor_name, n) => {
                    let args = pop_n(&mut exprs, n)?;
                    exprs.push(Expr::Ctor {
                        type_name: type_name.clone(),
                        ctor_name: ctor_name.clone(),
                        args,
                    });
                }
                BuildExprOp::Prim(cop, n) => {
                    let args = pop_n(&mut exprs, n)?;
                    exprs.push(Expr::Prim {
                        op: cop.clone(),
                        args,
                    });
                }
                BuildExprOp::Rel => {
                    exprs.push(Expr::Rel(Box::new(pop_one(&mut plans)?)));
                }
                BuildExprOp::Host(cop, n) => {
                    let args = pop_n(&mut exprs, n)?;
                    exprs.push(Expr::Host {
                        op: cop.clone(),
                        args,
                    });
                }
                BuildExprOp::Stop(kind, has_detail) => {
                    let detail = if has_detail {
                        Some(Box::new(pop_one(&mut exprs)?))
                    } else {
                        None
                    };
                    exprs.push(Expr::Stop { kind, detail });
                }
                BuildExprOp::Fail => {
                    let inner = Box::new(pop_one(&mut exprs)?);
                    exprs.push(Expr::Fail(inner));
                }
            },
        }
    }
    Ok(pop_one(&mut exprs)?)
}

fn is_const_row_expr(re: &ExecRowExpr) -> bool {
    match re {
        ExecRowExpr::Lit(_) | ExecRowExpr::ConstRef(_) => true,
        ExecRowExpr::Prim {
            op: ExecPrimOp::Core(PrimOp::SomeVal(_)),
            args,
        } => args.len() == 1 && is_const_row_expr(&args[0]),
        _ => false,
    }
}

/// Returns `true` when a derived row expression is provably coarsened (via `.round_to(...)`,
/// or `.clamp`/optional/`if`/`??` wrappers around them).
#[must_use]
pub fn is_exec_row_expr_coarsened(re: &ExecRowExpr, _cols: &[ColSpec]) -> bool {
    match re {
        ExecRowExpr::Prim {
            op: ExecPrimOp::RoundToFloat | ExecPrimOp::RoundToFloatEven,
            ..
        } => true,
        ExecRowExpr::Prim {
            op:
                ExecPrimOp::ClampInt
                | ExecPrimOp::ClampFloat
                | ExecPrimOp::ClampDecimal
                | ExecPrimOp::Core(PrimOp::SomeVal(_)),
            args,
        } => args
            .first()
            .is_some_and(|a| is_exec_row_expr_coarsened(a, _cols)),
        ExecRowExpr::Coalesce {
            opt_expr,
            default_expr,
        } => {
            is_exec_row_expr_coarsened(opt_expr, _cols)
                && (is_exec_row_expr_coarsened(default_expr, _cols)
                    || is_const_row_expr(default_expr))
        }
        ExecRowExpr::IfE {
            then_br, else_br, ..
        } => {
            let tc = is_exec_row_expr_coarsened(then_br, _cols);
            let ec = is_exec_row_expr_coarsened(else_br, _cols);
            (tc && ec) || (tc && is_const_row_expr(else_br)) || (ec && is_const_row_expr(then_br))
        }
        _ => false,
    }
}
