#![forbid(unsafe_code)]
use super::*;

macro_rules! wire_enum {
    ($ty:ident { $($shape:ident $tag:literal => $variant:ident $(($($field:ident $(: $read:ident)? $(=> $write:ident)?),+))?),+ $(,)? }) => {
        impl Wire for $ty {
            fn read(r: &mut Reader) -> Parsed<Self> {
                let grouped = r.peek() == Some(&Token::Open);
                if grouped {
                    r.open()?;
                }
                let value = match (grouped, r.atom()?.as_str()) {
                    $((wire_enum!(@grouped $shape), $tag) =>
                        Self::$variant $(($(wire_value!(@read r $field $($read)?)),+))?),+,
                    _ => return Err(Code::Invalid),
                };
                if grouped {
                    r.close()?;
                }
                Ok(value)
            }

            fn render(&self) -> String {
                match self {
                    $(Self::$variant $(($($field),+))? =>
                        wire_enum!(@render $shape $tag $($($field $(=> $write)?),+)?)),+
                }
            }
        }
    };

    (@grouped atom) => { false };
    (@grouped list) => { true };
    (@render atom $tag:literal) => { $tag.into() };
    (@render list $tag:literal $($field:ident $(=> $write:ident)?),*) => {
        list(vec![$tag.into(), $(wire_value!(@render $field $($write)?)),*])
    };
}

macro_rules! wire_tuple {
    ($ty:ident $shape:ident [$($tag:literal),*] ($($field:tt $(: $read:ident)? $(=> $write:ident)?),+) $(, |$value:ident| $validate:block)?) => {
        impl Wire for $ty {
            fn read(r: &mut Reader) -> Parsed<Self> {
                r.open()?;
                $(r.tag($tag)?;)*
                let value = wire_tuple!(@new $shape r; $($field $(: $read)?),+);
                r.close()?;
                $(let $value = &value; $validate)*
                Ok(value)
            }

            fn render(&self) -> String {
                list(vec![$($tag.into(),)* $(wire_value!(@render &self.$field $($write)?)),+])
            }
        }
    };
    (@new tuple $r:ident; $($field:tt $(: $read:ident)?),+) => {
        Self($(wire_value!(@read $r $field $($read)?)),+)
    };
    (@new record $r:ident; $($field:ident $(: $read:ident)?),+) => {
        Self { $($field: wire_value!(@read $r $field $($read)?)),+ }
    };
}

macro_rules! wire_value {
    (@read $r:ident $field:tt) => {
        $r.read()?
    };
    (@read $r:ident $field:tt $read:ident) => {
        $read($r)?
    };
    (@render &$this:ident.$field:tt) => {
        $this.$field.render()
    };
    (@render &$this:ident.$field:tt $write:ident) => {
        $write(&$this.$field)
    };
    (@render $field:ident) => {
        $field.render()
    };
    (@render $field:ident $write:ident) => {
        $write($field)
    };
}

fn rename_bindings(r: &mut Reader) -> Parsed<Vec<(String, String)>> {
    let pairs = bindings(r)?;
    unique(pairs.iter().map(|x| &x.1))?;
    Ok(pairs)
}

fn percentile_value(r: &mut Reader) -> Parsed<i128> {
    let value = r.read()?;
    check::require(value != i128::MIN)?;
    Ok(value)
}

wire_tuple!(ScalarTy record [] (base, nullable));
wire_tuple!(Label record [] (tags => set, trust));
wire_tuple!(Grain record [] (keys => keys, singleton));
wire_tuple!(Origin record [] (plan, stream, determinant));
wire_tuple!(ColGrain record [] (risk, origins => set));
wire_tuple!(Field record [] (name, ty, label, grain, generation));
wire_tuple!(TableTy record [] (fields, membership, order, grain, outcome), |v| {
    unique(v.fields.iter().map(|f| &f.name))?;
});
wire_tuple!(SourceTy tuple [] (0, 1, 2));
wire_tuple!(SinkTy tuple [] (0, 1, 2 => set));
wire_tuple!(Program record ["dana-ir", "2.1"] (tags => set, sources, plans, sinks, tests), |v| {
    unique(v.sources.iter().map(|s| &s.name))?;
    unique(v.sinks.iter().map(|s| &s.name))?;
    unique(v.tests.iter().map(|t| &t.0))?;
});
impl Wire for Source {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self {
            name: r.read()?,
            ty: r.read()?,
            columns: r.read()?,
            keys: r.read()?,
        };
        r.close()?;
        unique(v.columns.iter().map(|c| &c.name))?;
        unique(v.columns.iter().map(|c| &c.raw))?;
        unique(v.keys.iter())?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![
            self.name.render(),
            self.ty.render(),
            self.columns.render(),
            list(self.keys.iter().map(|k| set(k)).collect()),
        ])
    }
}
impl Wire for Column {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self {
            name: r.read()?,
            raw: r.read()?,
            ty: r.read()?,
            label: r.read()?,
            risk: r.read()?,
            person: r.read()?,
            predicate: r.read()?,
        };
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![
            self.name.render(),
            self.raw.render(),
            self.ty.render(),
            self.label.render(),
            self.risk.render(),
            self.person.render(),
            self.predicate.render(),
        ])
    }
}
wire_tuple!(Sink record [] (name, ty, plan));
wire_tuple!(Plan tuple ["p"](0, 1));
wire_tuple!(Test tuple [] (0, 1, 2), |v| {
    unique(v.1.iter().map(|f| match f {
        Fake::Secret(k, _) => Err(k),
        Fake::Rows(i, _) => Ok(i),
    }))?;
});
wire_tuple!(Request record ["eval", "2.1"] (program, context, live, tests));
wire_tuple!(Environment record [] (inputs, permutations => set, macs => set), |v| {
    unique(v.inputs.iter().map(|x| match x {
        Input::RowsInput(i, _) => i,
    }))?;
    unique(v.permutations.iter().map(|x| (x.0, x.1)))?;
    unique(v.macs.iter().map(|x| (&x.0, x.1, &x.2, &x.3)))?;
});
wire_tuple!(MacEntry tuple [] (0, 1, 2, 3, 4));
impl Wire for Context {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self {
            minimum: r.read()?,
            forbid_manual: r.read()?,
            export_enabled: r.read()?,
            grants: r.read()?,
            approvals: r.read()?,
            coarser: r.read()?,
        };
        r.close()?;
        unique(v.approvals.iter().map(|x| x.0))?;
        unique(v.coarser.iter().map(|x| x.0))?;
        unique(v.grants.iter().map(check::grant_identity))?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![
            self.minimum.render(),
            self.forbid_manual.render(),
            self.export_enabled.render(),
            set(&self.grants),
            ordered(
                self.approvals
                    .iter()
                    .map(|(i, r, ts)| list(vec![i.render(), r.render(), set(ts)]))
                    .collect(),
            ),
            ordered(
                self.coarser
                    .iter()
                    .map(|(i, ns)| list(vec![i.render(), set(ns)]))
                    .collect(),
            ),
        ])
    }
}
wire_tuple!(Intent tuple [] (0, 1));
wire_enum!(Base {
    atom "int" => Int,
    atom "decimal" => Decimal,
    atom "float" => Float,
    atom "bool" => Bool,
    atom "text" => Text,
    atom "bytes" => Bytes,
    atom "date" => Date,
    atom "timestamp" => Timestamp,
    atom "duration" => Duration,
});
wire_enum!(Trust {
    atom "trusted" => Trusted,
    atom "untrusted" => Untrusted,
});
wire_enum!(Risk {
    atom "current" => Current,
    atom "fanned-out" => FannedOut,
    atom "non-additive" => NonAdditive,
});
wire_enum!(Gen {
    atom "raw" => Raw,
    atom "bucketed" => Bucketed,
    atom "coarsened" => Coarsened,
    atom "rounded" => Rounded,
});
impl Wire for Unary {
    fn render(&self) -> String {
        match self {
            Self::Neg => "neg".into(),
            Self::Not => "not".into(),
            Self::Trim => "trim".into(),
            Self::Lower => "lower".into(),
            Self::Upper => "upper".into(),
            Self::Len => "len".into(),
            Self::Empty => "empty".into(),
            Self::Coarsen => "coarsen".into(),
            Self::Year => "year".into(),
            Self::Month => "month".into(),
            Self::Day => "day".into(),
            Self::Hour => "hour".into(),
            Self::Dow => "dow".into(),
            Self::ToDate => "to-date".into(),
            Self::Abs => "abs".into(),
            Self::Floor => "floor".into(),
            Self::Ceil => "ceil".into(),
            Self::ValidateToken => "validate-token".into(),
            Self::ValidatePattern(pat) => list(vec!["validate-pattern".into(), pat.render()]),
            Self::ToDecimal => "to-decimal".into(),
            Self::ToInt => "to-int".into(),
            Self::ToFloat => "to-float".into(),
            Self::TryParseInt => "try-parse-int".into(),
            Self::TryParseDecimal => "try-parse-decimal".into(),
            Self::TryParseFloat => "try-parse-float".into(),
            Self::TryParseBool => "try-parse-bool".into(),
            Self::TryParseDate => "try-parse-date".into(),
            Self::TryParseTimestamp => "try-parse-timestamp".into(),
        }
    }

    fn read(r: &mut Reader) -> Parsed<Self> {
        if r.peek() == Some(&Token::Open) {
            r.open()?;
            r.tag("validate-pattern")?;
            let pat = r.read()?;
            r.close()?;
            return Ok(Self::ValidatePattern(pat));
        }
        Ok(match r.atom()?.as_str() {
            "neg" => Self::Neg,
            "not" => Self::Not,
            "trim" => Self::Trim,
            "lower" => Self::Lower,
            "upper" => Self::Upper,
            "len" => Self::Len,
            "empty" => Self::Empty,
            "coarsen" => Self::Coarsen,
            "year" => Self::Year,
            "month" => Self::Month,
            "day" => Self::Day,
            "hour" => Self::Hour,
            "dow" => Self::Dow,
            "to-date" => Self::ToDate,
            "abs" => Self::Abs,
            "floor" => Self::Floor,
            "ceil" => Self::Ceil,
            "validate-token" => Self::ValidateToken,
            "to-decimal" => Self::ToDecimal,
            "to-int" => Self::ToInt,
            "to-float" => Self::ToFloat,
            "try-parse-int" => Self::TryParseInt,
            "try-parse-decimal" => Self::TryParseDecimal,
            "try-parse-float" => Self::TryParseFloat,
            "try-parse-bool" => Self::TryParseBool,
            "try-parse-date" => Self::TryParseDate,
            "try-parse-timestamp" => Self::TryParseTimestamp,
            _ => return Err(Code::Invalid),
        })
    }
}

wire_enum!(Binary {
    atom "mul" => Mul,
    atom "div" => Div,
    atom "mod" => Mod,
    atom "add" => Add,
    atom "sub" => Sub,
    atom "eq" => Eq,
    atom "ne" => Ne,
    atom "lt" => Lt,
    atom "le" => Le,
    atom "gt" => Gt,
    atom "ge" => Ge,
    atom "and" => And,
    atom "or" => Or,
    atom "default" => Default,
    atom "contains" => Contains,
    atom "starts-with" => StartsWith,
    atom "ends-with" => EndsWith,
});
wire_enum!(Ternary {
    atom "replace" => Replace,
    atom "slice" => Slice,
    atom "split" => Split,
});
wire_enum!(ExtraColumns {
    atom "reject" => Reject,
    atom "ignore" => Ignore,
    atom "quarantine" => Quarantine,
});
wire_enum!(Arm {
    atom "ok" => Ok,
    atom "bad" => Bad,
});
wire_enum!(Kind {
    atom "one" => One,
    atom "many-to-one" => ManyToOne,
    atom "many" => Many,
    atom "left-one" => LeftOne,
    atom "left-many-to-one" => LeftManyToOne,
    atom "left-many" => LeftMany,
    atom "semi" => Semi,
    atom "anti" => Anti,
});
wire_enum!(Mode {
    atom "drop" => Drop,
    atom "mask" => Mask,
});
wire_enum!(Code {
    atom "invalid" => Invalid,
    atom "denied" => Denied,
    atom "shape" => Shape,
    atom "decode" => Decode,
    atom "constraint" => Constraint,
    atom "duplicate" => Duplicate,
    atom "arithmetic" => Arithmetic,
    atom "validation" => Validation,
    atom "pivot" => Pivot,
    atom "assertion" => Assertion,
});
wire_enum!(Adapter {
    list "db" => Db(x0, x1),
    list "file" => File(x0, x1),
});
wire_enum!(Destination {
    atom "stdout" => Stdout,
    list "file" => File(x0, x1, x2),
    list "db-upsert" => DbUpsert(x0, x1, x2),
});
fn bindings<T: Wire>(r: &mut Reader) -> Parsed<Vec<(String, T)>> {
    let xs: Vec<(String, T)> = r.read()?;
    unique(xs.iter().map(|x| &x.0))?;
    Ok(xs)
}

wire_enum!(Op {
    list "read" => Read(x0, x1),
    list "where" => Where(x0, x1),
    list "select" => Select(x0, x1),
    list "drop" => Drop(x0, x1),
    list "rename" => Rename(x0, x1:rename_bindings),
    list "derive" => Derive(x0, x1:bindings),
    list "sort" => Sort(x0, x1),
    list "limit" => Limit(x0, x1),
    list "distinct" => Distinct(x0),
    list "dedupe" => Dedupe(x0, x1),
    list "join" => Join(x0, x1, x2, x3),
    list "union" => Union(x0, x1),
    list "summarize" => Summarize(x0, x1, x2:bindings),
    list "window" => Window(x0, x1, x2, x3:bindings),
    list "wider" => Wider(x0, x1, x2, x3),
    list "longer" => Longer(x0, x1, x2, x3),
    list "redact" => Redact(x0, x1),
    list "pseudonymize" => Pseudonymize(x0, x1, x2, x3),
    list "groups" => Groups(x0, x1, x2, x3),
    list "cells" => Cells(x0, x1, x2, x3),
    list "shuffle" => Shuffle(x0),
    list "declassify" => Declassify(x0, x1, x2),
});

wire_enum!(Order {
    list "asc" => Asc(x0),
    list "desc" => Desc(x0),
});
wire_enum!(Agg {
    list "count" => Count,
    list "min" => Min(x0),
    list "max" => Max(x0),
    list "sum" => Sum(x0),
    list "mean" => Mean(x0),
    list "count-distinct" => CountDistinct(x0),
    list "count-if" => CountIf(x0),
    list "stddev" => Stddev(x0),
    list "variance" => Variance(x0),
    list "median" => Median(x0),
    list "percentile" => Percentile(x0, x1:percentile_value),
});
wire_enum!(Win {
    list "lag" => Lag(x0),
    list "lead" => Lead(x0),
    list "row-number" => RowNumber,
    list "rank" => Rank,
    list "running-sum" => RunningSum(x0),
    list "rolling-mean" => RollingMean(x0, x1),
});
wire_enum!(Fake {
    list "rows" => Rows(x0, x1),
    list "secret" => Secret(x0, x1),
});
wire_enum!(Assertion {
    list "assert" => Assert(x0),
    list "equal" => Equal(x0, x1),
});
wire_enum!(Target {
    list "file" => File(x0),
    list "db" => Db(x0, x1),
});
wire_enum!(Grant {
    list "allow-read" => AllowRead(x0, x1 => set),
    list "allow-write" => AllowWrite(x0, x1 => set),
    list "allow-export" => AllowExport(x0, x1 => set),
    list "allow-secret" => AllowSecret(x0),
});
wire_enum!(Input {
    list "rows-input" => RowsInput(x0, x1),
});
wire_enum!(Record {
    list "row" => Row(x0),
    list "invalid" => Invalid(x0, x1),
});
impl Wire for Result {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (true, "ok") => {
                r.tag("2.1")?;
                let bags: Vec<Bag> = r.read()?;
                let intents: Vec<Intent> = r.read()?;
                unique(bags.iter().map(|x| x.0))?;
                unique(intents.iter().map(|x| x.0))?;
                let v = Self::Ok(bags, intents, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "error") => {
                r.tag("2.1")?;
                let v = Self::Error(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Ok(x0, x1, x2) => list(vec![
                "ok".into(),
                "2.1".into(),
                x0.render(),
                x1.render(),
                x2.render(),
            ]),
            Self::Error(x0, x1) => {
                list(vec!["error".into(), "2.1".into(), x0.render(), x1.render()])
            }
        }
    }
}
