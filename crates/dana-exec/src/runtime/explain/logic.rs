#![forbid(unsafe_code)]

use dana_core::discover::scalar_ty_name;
use dana_core::firewall::{scrub_bearer_headers, scrub_embedded_uris};
use dana_core::host::sanitize_display;
use dana_core::ir::fixtures::plan_ancestors;
use dana_core::ir::{
    Agg, Binary, Expr, Op, Order, Payload, Program, Source, Term, Unary, Value, Win, Wire,
};
use dana_core::oracle::scalar;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExplainConstants {
    Masked,
    Concrete,
}

impl ExplainConstants {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Masked => "masked",
            Self::Concrete => "concrete",
        }
    }
}

pub(super) fn release_consumers(program: &Program, step: usize) -> Vec<String> {
    program
        .sinks
        .iter()
        .filter(|s| plan_ancestors(program, s.plan).contains(&step))
        .map(|s| s.name.clone())
        .collect()
}

pub(super) fn fmt_op_static(op: &Op, constants: ExplainConstants) -> String {
    match op {
        Op::Read(s, arm) => format!("read(s{s}, {arm:?})"),
        Op::Where(j, _) => format!("where(p{j})"),
        Op::Select(j, cols) => format!("select(p{j}, [{}])", cols.join(",")),
        Op::Drop(j, cols) => format!("drop(p{j}, [{}])", cols.join(",")),
        Op::Rename(j, pairs) => {
            let ps: Vec<String> = pairs.iter().map(|(n, o)| format!("{n}<-{o}")).collect();
            format!("rename(p{j}, [{}])", ps.join(","))
        }
        Op::Derive(j, assigns) => {
            let ns: Vec<&str> = assigns.iter().map(|(n, _)| n.as_str()).collect();
            format!("derive(p{j}, [{}])", ns.join(","))
        }
        Op::Sort(j, orders) => format!("sort(p{j}, n={})", orders.len()),
        Op::Limit(j, n) => match constants {
            ExplainConstants::Masked => format!("limit(p{j})"),
            ExplainConstants::Concrete => format!("limit(p{j}, n={n})"),
        },
        Op::Distinct(j) => format!("distinct(p{j})"),
        Op::Dedupe(j, cols) => format!("dedupe_by(p{j}, [{}])", cols.join(",")),
        Op::Join(kind, a, b, keys) => format!("join({kind:?}, p{a}, p{b}, [{}])", keys.join(",")),
        Op::Union(a, b) => format!("union(p{a}, p{b})"),
        Op::Summarize(j, keys, aggs) => {
            let ns: Vec<&str> = aggs.iter().map(|(n, _)| n.as_str()).collect();
            format!(
                "summarize(p{j}, by=[{}], aggs=[{}])",
                keys.join(","),
                ns.join(",")
            )
        }
        Op::Window(j, parts, _, wins) => {
            let ns: Vec<&str> = wins.iter().map(|(n, _)| n.as_str()).collect();
            format!(
                "window(p{j}, part=[{}], wins=[{}])",
                parts.join(","),
                ns.join(",")
            )
        }
        Op::Wider(j, n, v, cols) => {
            format!("pivot_wider(p{j}, {n}, {v}, [{}])", cols.join(","))
        }
        Op::Longer(j, cols, n, v) => {
            format!("pivot_longer(p{j}, [{}], {n}, {v})", cols.join(","))
        }
        Op::Redact(j, cols) => format!("redact(p{j}, [{}])", cols.join(",")),
        Op::Pseudonymize(j, col, key, v) => {
            format!(
                "pseudonymize(p{j}, {col}, key={}, v={v})",
                sanitize_display(key)
            )
        }
        Op::Groups(j, k, person, mode) => {
            format!("suppress_small_groups(p{j}, min={k}, distinct_by={person}, mode={mode:?})")
        }
        Op::Cells(j, k, person, cols) => {
            format!(
                "suppress_small_cells(p{j}, min={k}, distinct_by={person}, cols=[{}])",
                cols.join(",")
            )
        }
        Op::Shuffle(j) => format!("shuffle(p{j})"),
        Op::Declassify(j, col, _) => format!("declassify(p{j}, {col})"),
    }
}

pub(super) fn constraints(source: &Source, constants: ExplainConstants) -> Vec<String> {
    source
        .columns
        .iter()
        .filter_map(|c| {
            c.predicate
                .as_ref()
                .map(|e| format!("{}: {}", c.name, expr(e, constants)))
        })
        .collect()
}

pub(super) fn describe(op: &Op, constants: ExplainConstants) -> Option<String> {
    match op {
        Op::Where(_, e) => Some(expr(e, constants)),
        Op::Derive(_, fields) => Some(named(fields, |e| expr(e, constants))),
        Op::Sort(_, orders) => Some(ordering(orders)),
        Op::Summarize(_, _, aggs) => Some(named(aggs, |a| aggregate(a, constants))),
        Op::Window(_, _, orders, wins) => Some(format!(
            "order by {} | {}",
            ordering(orders),
            named(wins, |w| window(w, constants))
        )),
        _ => None,
    }
}

fn named<T>(fields: &[(String, T)], render: impl Fn(&T) -> String) -> String {
    fields
        .iter()
        .map(|(n, x)| format!("{n} = {}", render(x)))
        .collect::<Vec<_>>()
        .join(", ")
}

fn ordering(orders: &[Order]) -> String {
    orders
        .iter()
        .map(|o| match o {
            Order::Asc(n) => format!("asc(.{n})"),
            Order::Desc(n) => format!("desc(.{n})"),
        })
        .collect::<Vec<_>>()
        .join(", ")
}

fn aggregate(a: &Agg, constants: ExplainConstants) -> String {
    match a {
        Agg::Count => "count()".into(),
        Agg::CountDistinct(e) => format!("count_distinct({})", expr(e, constants)),
        Agg::CountIf(e) => format!("count_if({})", expr(e, constants)),
        Agg::Sum(e) => format!("sum({})", expr(e, constants)),
        Agg::Mean(e) => format!("mean({})", expr(e, constants)),
        Agg::Min(e) => format!("min({})", expr(e, constants)),
        Agg::Max(e) => format!("max({})", expr(e, constants)),
        Agg::Median(e) => format!("median({})", expr(e, constants)),
        Agg::Variance(e) => format!("variance({})", expr(e, constants)),
        Agg::Stddev(e) => format!("stddev({})", expr(e, constants)),
        Agg::Percentile(e, p) => match constants {
            ExplainConstants::Masked => format!("percentile({}, <Decimal>)", expr(e, constants)),
            ExplainConstants::Concrete => format!(
                "percentile({}, {})",
                expr(e, constants),
                scalar::display(&Payload::Decimal(*p))
            ),
        },
    }
}

fn window(w: &Win, constants: ExplainConstants) -> String {
    match w {
        Win::Rank => "rank()".into(),
        Win::RowNumber => "row_number()".into(),
        Win::Lag(e) => format!("lag({})", expr(e, constants)),
        Win::Lead(e) => format!("lead({})", expr(e, constants)),
        Win::RunningSum(e) => format!("running_sum({})", expr(e, constants)),
        Win::RollingMean(e, n) => match constants {
            ExplainConstants::Masked => format!("rolling_mean({}, <Int>)", expr(e, constants)),
            ExplainConstants::Concrete => format!("rolling_mean({}, {n})", expr(e, constants)),
        },
    }
}

fn escape_dana_text(s: &str) -> String {
    let scrubbed = scrub_bearer_headers(&scrub_embedded_uris(s));
    let mut out = String::with_capacity(scrubbed.len());
    let mut chars = scrubbed.chars().peekable();
    while let Some(ch) = chars.next() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '$' if chars.peek() == Some(&'\x7b') => out.push_str("\\$"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            ' '..='~' => out.push(ch),
            c => {
                let mut buf = [0u8; 4];
                out.push_str(&sanitize_display(c.encode_utf8(&mut buf)));
            }
        }
    }
    out
}

fn format_concrete_lit(v: &Value) -> String {
    match &v.1 {
        Payload::Text(s) => format!("\"{}\"", escape_dana_text(s)),
        other => scalar::display(other),
    }
}

fn expr(e: &Expr, constants: ExplainConstants) -> String {
    match &e.term {
        Term::Field(n) => format!(".{n}"),
        Term::Lit(v) => match constants {
            ExplainConstants::Masked => format!("<{}>", scalar_ty_name(e.ty)),
            ExplainConstants::Concrete => format_concrete_lit(v),
        },
        Term::If(c, a, b) => format!(
            "if {} {{ {} }} else {{ {} }}",
            expr(c, constants),
            expr(a, constants),
            expr(b, constants)
        ),
        Term::Un(Unary::ValidatePattern(pat), x) => match constants {
            ExplainConstants::Masked => format!("validate_pattern({}, <Text>)", expr(x, constants)),
            ExplainConstants::Concrete => format!(
                "validate_pattern({}, \"{}\")",
                expr(x, constants),
                escape_dana_text(pat)
            ),
        },
        Term::Un(op, x) => format!("{}({})", op.render().replace('-', "_"), expr(x, constants)),
        Term::Bin(op, a, b) => {
            let symbol = match op {
                Binary::Mul => "*",
                Binary::Div => "/",
                Binary::Mod => "%",
                Binary::Add => "+",
                Binary::Sub => "-",
                Binary::Eq => "==",
                Binary::Ne => "!=",
                Binary::Lt => "<",
                Binary::Le => "<=",
                Binary::Gt => ">",
                Binary::Ge => ">=",
                Binary::And => "and",
                Binary::Or => "or",
                Binary::Default => "??",
                Binary::Contains | Binary::StartsWith | Binary::EndsWith => {
                    return format!(
                        "{}({}, {})",
                        op.render().replace('-', "_"),
                        expr(a, constants),
                        expr(b, constants)
                    );
                }
            };
            format!("({} {symbol} {})", expr(a, constants), expr(b, constants))
        }
        Term::Ter(op, a, b, c) => format!(
            "{}({}, {}, {})",
            op.render(),
            expr(a, constants),
            expr(b, constants),
            expr(c, constants)
        ),
        Term::Interpolate(head, parts) => match constants {
            ExplainConstants::Masked => {
                let fields = parts
                    .iter()
                    .map(|(x, _)| expr(x, constants))
                    .collect::<Vec<_>>();
                format!("interpolate({})", fields.join(", "))
            }
            ExplainConstants::Concrete => {
                let mut out = String::from("\"");
                out.push_str(&escape_dana_text(head));
                for (x, tail) in parts {
                    out.push_str("${");
                    out.push_str(&expr(x, constants));
                    out.push('}');
                    out.push_str(&escape_dana_text(tail));
                }
                out.push('"');
                out
            }
        },
        Term::Bucket(x, width) => match constants {
            ExplainConstants::Masked => format!("bucket({}, <Int>)", expr(x, constants)),
            ExplainConstants::Concrete => format!("bucket({}, {width})", expr(x, constants)),
        },
        Term::Round(x, scale) => match constants {
            ExplainConstants::Masked => format!("round_to({}, <Int>)", expr(x, constants)),
            ExplainConstants::Concrete => format!("round_to({}, {scale})", expr(x, constants)),
        },
    }
}
