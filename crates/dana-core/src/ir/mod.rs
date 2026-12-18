#![forbid(unsafe_code)]
pub type Key = Vec<String>;
pub type TagSet = Vec<String>;
pub type Suffix = (Expr, String);
pub type NamedExpr = (String, Expr);
pub type NamedAgg = (String, Agg);
pub type NamedWin = (String, Win);
pub type Permutation = (usize, usize, Vec<usize>);
pub type Approval = (usize, String, TagSet);
pub type Domain = (usize, Vec<String>);
pub type Bag = (usize, Vec<Vec<Value>>);
pub type Digest = [u8; 32];
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Copy)]
pub struct ScalarTy {
    pub base: Base,
    pub nullable: bool,
}

impl ScalarTy {
    pub const fn required(base: Base) -> Self {
        Self {
            base,
            nullable: false,
        }
    }

    pub const fn optional(base: Base) -> Self {
        Self {
            base,
            nullable: true,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Value(pub ScalarTy, pub Payload);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Payload {
    None,
    Int(i64),
    Decimal(i128),
    Float(u64),
    Bool(bool),
    Text(String),
    Bytes(Vec<u8>),
    Date(i32),
    Timestamp(i64),
    Duration(i64),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Label {
    pub tags: TagSet,
    pub trust: Trust,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Grain {
    pub keys: Vec<Key>,
    pub singleton: bool,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Origin {
    pub plan: usize,
    pub stream: usize,
    pub determinant: Vec<String>,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ColGrain {
    pub risk: Risk,
    pub origins: Vec<Origin>,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Field {
    pub name: String,
    pub ty: ScalarTy,
    pub label: Label,
    pub grain: ColGrain,
    pub generation: Gen,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct TableTy {
    pub fields: Vec<Field>,
    pub membership: Label,
    pub order: Label,
    pub grain: Grain,
    pub outcome: Label,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SourceTy(pub Adapter, pub TableTy, pub Option<TableTy>);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SinkTy(pub Destination, pub TableTy, pub TagSet);
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Expr {
    pub ty: ScalarTy,
    pub label: Label,
    pub failure: Label,
    pub grain: ColGrain,
    pub term: Term,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Program {
    pub tags: TagSet,
    pub sources: Vec<Source>,
    pub plans: Vec<Plan>,
    pub sinks: Vec<Sink>,
    pub tests: Vec<Test>,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Source {
    pub name: String,
    pub ty: SourceTy,
    pub columns: Vec<Column>,
    pub keys: Vec<Key>,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Column {
    pub name: String,
    pub raw: String,
    pub ty: ScalarTy,
    pub label: Label,
    pub risk: Risk,
    pub person: bool,
    pub predicate: Option<Expr>,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Sink {
    pub name: String,
    pub ty: SinkTy,
    pub plan: usize,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Plan(pub TableTy, pub Op);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Test(pub String, pub Vec<Fake>, pub Vec<Assertion>);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Request {
    pub program: Program,
    pub context: Context,
    pub live: Environment,
    pub tests: Vec<Environment>,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Environment {
    pub inputs: Vec<Input>,
    pub permutations: Vec<Permutation>,
    pub macs: Vec<MacEntry>,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct MacEntry(pub String, pub usize, pub String, pub Value, pub Digest);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Context {
    pub minimum: usize,
    pub forbid_manual: bool,
    pub export_enabled: bool,
    pub grants: Vec<Grant>,
    pub approvals: Vec<Approval>,
    pub coarser: Vec<Domain>,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Intent(pub usize, pub Vec<Vec<Value>>);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Copy)]
pub enum Base {
    Int,
    Decimal,
    Float,
    Bool,
    Text,
    Bytes,
    Date,
    Timestamp,
    Duration,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Copy)]
pub enum Trust {
    Trusted,
    Untrusted,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Copy)]
pub enum Risk {
    Current,
    FannedOut,
    NonAdditive,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Copy)]
pub enum Gen {
    Raw,
    Bucketed,
    Coarsened,
    Rounded,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Unary {
    Neg,
    Not,
    Trim,
    Lower,
    Upper,
    Len,
    Empty,
    Coarsen,
    Year,
    Month,
    Day,
    Hour,
    Dow,
    ToDate,
    Abs,
    Floor,
    Ceil,
    ValidateToken,
    ValidatePattern(String),
    ToDecimal,
    ToInt,
    ToFloat,
    TryParseInt,
    TryParseDecimal,
    TryParseFloat,
    TryParseBool,
    TryParseDate,
    TryParseTimestamp,
}
impl Unary {
    pub fn is_validation(&self) -> bool {
        matches!(self, Self::ValidateToken | Self::ValidatePattern(_))
    }
    pub fn is_try_parse(&self) -> bool {
        matches!(
            self,
            Self::TryParseInt
                | Self::TryParseDecimal
                | Self::TryParseFloat
                | Self::TryParseBool
                | Self::TryParseDate
                | Self::TryParseTimestamp
        )
    }
    pub fn is_arith_fallible(&self, base: Base) -> bool {
        matches!(
            (self, base),
            (Self::Neg, Base::Int | Base::Duration)
                | (Self::Abs, Base::Int)
                | (Self::Floor | Self::Ceil, Base::Decimal)
                | (Self::ToInt, Base::Decimal | Base::Float)
        )
    }
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Copy)]
pub enum Binary {
    Mul,
    Div,
    Mod,
    Add,
    Sub,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Default,
    Contains,
    StartsWith,
    EndsWith,
}
impl Binary {
    pub const fn is_arith_fallible(self) -> bool {
        matches!(
            self,
            Self::Add | Self::Sub | Self::Mul | Self::Div | Self::Mod
        )
    }
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Copy)]
pub enum Ternary {
    Replace,
    Slice,
    Split,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Copy)]
pub enum ExtraColumns {
    Reject,
    Ignore,
    Quarantine,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Copy)]
pub enum Arm {
    Ok,
    Bad,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Copy)]
pub enum Kind {
    One,
    ManyToOne,
    Many,
    LeftOne,
    LeftManyToOne,
    LeftMany,
    Semi,
    Anti,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Copy)]
pub enum Mode {
    Drop,
    Mask,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Copy)]
pub enum Code {
    Invalid,
    Denied,
    Shape,
    Decode,
    Constraint,
    Duplicate,
    Arithmetic,
    Validation,
    Pivot,
    Assertion,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Term {
    Lit(Value),
    Field(String),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Un(Unary, Box<Expr>),
    Bin(Binary, Box<Expr>, Box<Expr>),
    Ter(Ternary, Box<Expr>, Box<Expr>, Box<Expr>),
    Interpolate(String, Vec<Suffix>),
    Bucket(Box<Expr>, usize),
    Round(Box<Expr>, usize),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Adapter {
    Db(String, String),
    File(String, ExtraColumns),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Destination {
    Stdout,
    File(String, bool, bool),
    DbUpsert(String, String, Vec<String>),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Op {
    Read(usize, Arm),
    Where(usize, Expr),
    Select(usize, Vec<String>),
    Drop(usize, Vec<String>),
    Rename(usize, Vec<(String, String)>),
    Derive(usize, Vec<NamedExpr>),
    Sort(usize, Vec<Order>),
    Limit(usize, usize),
    Distinct(usize),
    Dedupe(usize, Vec<String>),
    Join(Kind, usize, usize, Vec<String>),
    Union(usize, usize),
    Summarize(usize, Vec<String>, Vec<NamedAgg>),
    Window(usize, Vec<String>, Vec<Order>, Vec<NamedWin>),
    Wider(usize, String, String, Vec<String>),
    Longer(usize, Vec<String>, String, String),
    Redact(usize, Vec<String>),
    Pseudonymize(usize, String, String, usize),
    Groups(usize, usize, String, Mode),
    Cells(usize, usize, String, Vec<String>),
    Shuffle(usize),
    Declassify(usize, String, String),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Order {
    Asc(String),
    Desc(String),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Agg {
    Count,
    Min(Expr),
    Max(Expr),
    Sum(Expr),
    Mean(Expr),
    CountDistinct(Expr),
    CountIf(Expr),
    Stddev(Expr),
    Variance(Expr),
    Median(Expr),
    Percentile(Expr, i128),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Win {
    Lag(Expr),
    Lead(Expr),
    RowNumber,
    Rank,
    RunningSum(Expr),
    RollingMean(Expr, usize),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Fake {
    Rows(usize, Vec<Vec<Expr>>),
    Secret(String, String),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Assertion {
    Assert(Expr),
    Equal(usize, Vec<Vec<Expr>>),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Target {
    File(String),
    Db(String, String),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Grant {
    AllowRead(Target, TagSet),
    AllowWrite(Target, TagSet),
    AllowExport(Target, TagSet),
    AllowSecret(String),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Input {
    RowsInput(usize, Vec<Record>),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Record {
    Row(Vec<Value>),
    Invalid(String, String),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Result {
    Ok(Vec<Bag>, Vec<Intent>, Vec<bool>),
    Error(Code, Label),
}
mod wire;
mod wire_dec;
mod wire_enc;
pub use wire::*;
pub use wire_dec::*;
pub use wire_enc::*;
pub mod aggregate;
pub mod bigint;
pub mod check;
pub mod expr;
pub mod fixtures;
pub mod grain;
pub mod integrity;
pub mod pattern;
pub mod plan;
pub mod privacy;
pub mod release;
pub mod reshape;
pub mod sha256;
mod source;
