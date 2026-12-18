#![forbid(unsafe_code)]
use super::Span;
use crate::ir::{Arm, Base, ExtraColumns, Kind, Mode, ScalarTy, Value};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawNum {
    pub raw: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub decls: Vec<Decl>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Decl {
    Tag(Ident, Span),
    Schema(SchemaDecl),
    Source(SourceDecl),
    Pipeline(PipelineDecl),
    Fn(FnDecl),
    Sink(SinkDecl),
    Test(TestDecl),
    Param(ParamDecl),
    Import(ImportDecl),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParamDecl {
    pub name: Ident,
    pub ty: ScalarTy,
    pub default: Option<ParamLit>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParamLit {
    pub neg: bool,
    pub lit: Lit,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImportDecl {
    pub path: String,
    pub path_span: Span,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchemaDecl {
    pub name: Ident,
    pub fields: Vec<SchemaField>,
    pub keys: Vec<(Vec<Ident>, Span)>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchemaField {
    pub name: Ident,
    pub ty: ScalarTy,
    pub alias: Option<String>,
    pub labels: Vec<Ident>,
    pub constraint: Option<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceDecl {
    pub name: Ident,
    pub input: InputSpec,
    pub schema: Ident,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PathPart {
    Lit(String),
    Param(Ident),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FilePathSpec {
    pub parts: Vec<PathPart>,
    pub span: Span,
}

impl FilePathSpec {
    pub fn literal(path: String, span: Span) -> Self {
        Self {
            parts: vec![PathPart::Lit(path)],
            span,
        }
    }

    pub fn concrete(&self) -> Option<&str> {
        match self.parts.as_slice() {
            [PathPart::Lit(s)] => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn has_params(&self) -> bool {
        self.parts.iter().any(|p| matches!(p, PathPart::Param(_)))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InputSpec {
    Db {
        conn: Ident,
        table: String,
        span: Span,
    },
    File {
        path: FilePathSpec,
        extra_columns: Option<ExtraColumns>,
        span: Span,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PipelineDecl {
    pub name: Ident,
    pub params: Vec<PipelineParam>,
    pub flow: Flow,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PipelineParam {
    pub name: Ident,
    pub schema: Ident,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnDecl {
    pub name: Ident,
    pub params: Vec<FnParam>,
    pub ret: ScalarTy,
    pub body: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnParam {
    pub name: Ident,
    pub ty: ScalarTy,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SinkDecl {
    pub name: Ident,
    pub dest: DestSpec,
    pub flow: Flow,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DestSpec {
    Stdout {
        span: Span,
    },
    File {
        path: FilePathSpec,
        private: Option<bool>,
        sanitize: Option<bool>,
        allows: Option<Vec<Ident>>,
        span: Span,
    },
    DbUpsert {
        conn: Ident,
        table: String,
        keys: Vec<Ident>,
        allows: Option<Vec<Ident>>,
        span: Span,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Flow {
    pub head: TableRef,
    pub verbs: Vec<Verb>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TableRef {
    Name(Ident),
    Arm(Ident, Arm, Span),
    Call(Ident, Vec<TableRef>, Span),
}

impl Drop for TableRef {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        if let Self::Call(_, args, _) = self {
            stack.append(args);
        }
        while let Some(mut node) = stack.pop() {
            if let Self::Call(_, args, _) = &mut node {
                stack.append(args);
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrderSpec {
    pub desc: bool,
    pub col: Ident,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Verb {
    pub kind: VerbKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerbKind {
    Where(Expr),
    Select(Vec<Ident>),
    Drop(Vec<Ident>),
    Rename(Vec<(Ident, Ident)>),
    Derive(Vec<(Ident, Expr)>),
    Sort(Vec<OrderSpec>),
    Limit(RawNum),
    Distinct,
    DedupeBy(Vec<Ident>),
    Join(Kind, TableRef, Vec<Ident>),
    Union(TableRef),
    Summarize(Vec<Ident>, Vec<(Ident, AggSpec)>),
    Window(Vec<Ident>, Vec<OrderSpec>, Vec<(Ident, WinSpec)>),
    PivotWider {
        names: Ident,
        values: Ident,
        columns: Vec<Ident>,
    },
    PivotLonger {
        cols: Vec<Ident>,
        names: Ident,
        values: Ident,
    },
    Redact(Vec<Ident>),
    Pseudonymize {
        col: Ident,
        key: String,
        version: RawNum,
    },
    SuppressSmallGroups {
        min: RawNum,
        distinct_by: Ident,
        mode: Option<Mode>,
    },
    SuppressSmallCells {
        min: RawNum,
        distinct_by: Ident,
        columns: Vec<Ident>,
    },
    Shuffle,
    Declassify {
        col: Ident,
        reason: String,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AggSpec {
    Count,
    CountDistinct(Expr),
    CountIf(Expr),
    Sum(Expr),
    Mean(Expr),
    Stddev(Expr),
    Variance(Expr),
    Min(Expr),
    Max(Expr),
    Median(Expr),
    Percentile(Expr, RawNum),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WinSpec {
    Lag(Expr),
    Lead(Expr),
    RowNumber,
    Rank,
    RunningSum(Expr),
    RollingMean(Expr, RawNum),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

impl Drop for Expr {
    fn drop(&mut self) {
        fn take(e: &mut Expr) -> Expr {
            std::mem::replace(
                e,
                Expr {
                    kind: ExprKind::Lit(Lit::None),
                    span: Span::new(0, 0),
                },
            )
        }
        let mut stack = Vec::new();
        let root = std::mem::replace(&mut self.kind, ExprKind::Lit(Lit::None));
        let mut cur = Some(root);
        while let Some(kind) = cur.take().or_else(|| {
            stack
                .pop()
                .map(|mut e: Expr| std::mem::replace(&mut e.kind, ExprKind::Lit(Lit::None)))
        }) {
            match kind {
                ExprKind::Lit(_) | ExprKind::Const(_) | ExprKind::Var(_) | ExprKind::Field(_) => {}
                ExprKind::Let(_, mut val, mut body) => {
                    stack.push(take(&mut val));
                    stack.push(take(&mut body));
                }
                ExprKind::Call(_, mut args) => stack.append(&mut args),
                ExprKind::Paren(mut x)
                | ExprKind::Bucket(mut x, _)
                | ExprKind::Coarsen(mut x)
                | ExprKind::ValidateToken(mut x)
                | ExprKind::ValidatePattern(mut x, _)
                | ExprKind::ToDecimal(mut x)
                | ExprKind::ToInt(mut x)
                | ExprKind::ToFloat(mut x)
                | ExprKind::TryParse(_, mut x)
                | ExprKind::Un(_, mut x) => stack.push(take(&mut x)),
                ExprKind::If(mut c, mut a, mut b) => {
                    stack.push(take(&mut c));
                    stack.push(take(&mut a));
                    stack.push(take(&mut b));
                }
                ExprKind::Interpolate(_, mut parts) => {
                    for (mut x, _) in parts.drain(..) {
                        stack.push(take(&mut x));
                    }
                }
                ExprKind::Method(mut x, mut m) => {
                    stack.push(take(&mut x));
                    match &mut m {
                        MethodKind::Contains(arg)
                        | MethodKind::StartsWith(arg)
                        | MethodKind::EndsWith(arg) => stack.push(take(arg)),
                        MethodKind::Replace(a, b)
                        | MethodKind::Slice(a, b)
                        | MethodKind::Split(a, b) => {
                            stack.push(take(a));
                            stack.push(take(b));
                        }
                        _ => (),
                    }
                }
                ExprKind::Bin(_, mut a, mut b) => {
                    stack.push(take(&mut a));
                    stack.push(take(&mut b));
                }
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    Lit(Lit),
    Const(Value),
    Var(String),
    Field(String),
    Call(String, Vec<Expr>),
    Paren(Box<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Let(Ident, Box<Expr>, Box<Expr>),
    Interpolate(String, Vec<(Expr, String)>),
    Bucket(Box<Expr>, RawNum),
    Coarsen(Box<Expr>),
    ValidateToken(Box<Expr>),
    ValidatePattern(Box<Expr>, String),
    ToDecimal(Box<Expr>),
    ToInt(Box<Expr>),
    ToFloat(Box<Expr>),
    TryParse(Base, Box<Expr>),
    Method(Box<Expr>, MethodKind),
    Un(UnOp, Box<Expr>),
    Bin(BinOp, Box<Expr>, Box<Expr>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Lit {
    Int(String),
    Decimal(String),
    Float(String),
    Str(String),
    Bool(bool),
    None,
    Typed(Base, String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MethodKind {
    Trim,
    Lower,
    Upper,
    Len,
    Empty,
    Year,
    Month,
    Day,
    Hour,
    Dow,
    DatePart,
    Abs,
    Floor,
    Ceil,
    Contains(Box<Expr>),
    StartsWith(Box<Expr>),
    EndsWith(Box<Expr>),
    Replace(Box<Expr>, Box<Expr>),
    Slice(Box<Expr>, Box<Expr>),
    Split(Box<Expr>, Box<Expr>),
    RoundTo(RawNum),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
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
    Coalesce,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestDecl {
    pub title: String,
    pub fakes: Vec<FakeSpec>,
    pub assertions: Vec<AssertionSpec>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FakeSpec {
    Db(Ident, TableLit, Span),
    File(Ident, TableLit, Span),
    Secret(String, String, Span),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AssertionSpec {
    Bool(Expr, Span),
    TableEq(TableRef, TableLit, Span),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TableLit {
    pub headers: Vec<Ident>,
    pub rows: Vec<Vec<Expr>>,
    pub span: Span,
}
