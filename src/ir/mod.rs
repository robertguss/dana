#![forbid(unsafe_code)]
pub type Query = Vec<(String, String)>;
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
pub struct ScalarTy(pub Base, pub bool);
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
pub struct Label(pub TagSet, pub Trust);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Grain(pub Vec<Key>, pub bool);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Origin(pub usize, pub Vec<String>);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ColGrain(pub Risk, pub Vec<Origin>);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Field(pub String, pub ScalarTy, pub Label, pub ColGrain, pub Gen);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct TableTy(pub Vec<Field>, pub Label, pub Label, pub Grain, pub Label);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SourceTy(pub Adapter, pub TableTy, pub Option<TableTy>);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SinkTy(pub Destination, pub TableTy, pub TagSet);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Expr(pub ScalarTy, pub Label, pub Label, pub ColGrain, pub Term);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Program(
    pub TagSet,
    pub Vec<Source>,
    pub Vec<Plan>,
    pub Vec<Sink>,
    pub Vec<Test>,
);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Source(pub String, pub SourceTy, pub Vec<Column>, pub Vec<Key>);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Column(
    pub String,
    pub String,
    pub ScalarTy,
    pub Label,
    pub Risk,
    pub bool,
    pub Option<Expr>,
);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Sink(pub String, pub SinkTy, pub usize);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Plan(pub TableTy, pub Op);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Test(pub String, pub Vec<Fake>, pub Vec<Assertion>);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Request(
    pub Program,
    pub Context,
    pub Environment,
    pub Vec<Environment>,
);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Environment(pub Vec<Input>, pub Vec<Permutation>, pub Vec<MacEntry>);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct MacEntry(pub String, pub usize, pub String, pub Value, pub Digest);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Context(
    pub usize,
    pub bool,
    pub bool,
    pub Vec<Grant>,
    pub Vec<Approval>,
    pub Vec<Domain>,
);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Page(pub Vec<Record>, pub PageMeta);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct LinkTarget(pub String, pub String, pub u64, pub String, pub Query);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct RequestEvent(pub usize, pub String, pub String, pub Query);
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
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Copy)]
pub enum Unary {
    Neg,
    Not,
    Trim,
    Lower,
    Empty,
    Coarsen,
    ValidateToken,
    ToDecimal,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Copy)]
pub enum Binary {
    Mul,
    Div,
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
    Pagination,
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
    Interpolate(String, Vec<Suffix>),
    Bucket(Box<Expr>, usize),
    Round(Box<Expr>, usize),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Adapter {
    Db(String, String),
    File(String),
    Https(String, String, Option<String>, Pages, TagSet),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Pages {
    Single(String),
    PageNumber(String, usize, String, String, usize),
    Cursor(String, String, String, usize),
    LinkHeader(String, usize),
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
    Rename(usize, Query),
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
    Pages(usize, Vec<String>),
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
    AllowHttps(String, String, Option<String>, Vec<String>, TagSet),
    AllowSecret(String),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Input {
    RowsInput(usize, Vec<Record>),
    PagesInput(usize, Vec<Page>),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum PageMeta {
    Stop,
    HasMore(bool),
    Cursor(Option<String>),
    Link(Option<LinkTarget>),
    MalformedMeta,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Record {
    Row(Vec<Value>),
    Invalid(String, String),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Result {
    Ok(Vec<Bag>, Vec<RequestEvent>, Vec<Intent>, Vec<bool>),
    Error(Code, Label),
}
mod wire;
mod wire_dec;
mod wire_enc;
pub use wire::*;
pub use wire_dec::*;
pub use wire_enc::*;
pub mod aggregate;
pub mod approval;
pub mod bigint;
pub mod check;
pub mod expr;
pub mod fixtures;
pub mod grain;
pub mod integrity;
pub mod plan;
pub mod privacy;
pub mod release;
pub mod reshape;
pub mod sha256;
mod source;
