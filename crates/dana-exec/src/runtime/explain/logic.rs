#![forbid(unsafe_code)]

use dana_core::discover::scalar_ty_name;
use dana_core::ir::fixtures::plan_ancestors;
use dana_core::ir::{Agg, Binary, Expr, Op, Order, Program, Source, Term, Win, Wire};

pub(super) fn release_consumers(program: &Program, step: usize) -> Vec<String> {
    program
        .sinks
        .iter()
        .filter(|s| plan_ancestors(program, s.plan).contains(&step))
        .map(|s| s.name.clone())
        .collect()
}

pub(super) fn constraints(source: &Source) -> Vec<String> {
    source
        .columns
        .iter()
        .filter_map(|c| {
            c.predicate
                .as_ref()
                .map(|e| format!("{}: {}", c.name, expr(e)))
        })
        .collect()
}

pub(super) fn describe(op: &Op) -> Option<String> {
    match op {
        Op::Where(_, e) => Some(expr(e)),
        Op::Derive(_, fields) => Some(named(fields, expr)),
        Op::Sort(_, orders) => Some(ordering(orders)),
        Op::Summarize(_, _, aggs) => Some(named(aggs, aggregate)),
        Op::Window(_, _, orders, wins) => Some(format!(
            "order by {} | {}",
            ordering(orders),
            named(wins, window)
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

fn aggregate(a: &Agg) -> String {
    match a {
        Agg::Count => "count()".into(),
        Agg::CountDistinct(e) => format!("count_distinct({})", expr(e)),
        Agg::CountIf(e) => format!("count_if({})", expr(e)),
        Agg::Sum(e) => format!("sum({})", expr(e)),
        Agg::Mean(e) => format!("mean({})", expr(e)),
        Agg::Min(e) => format!("min({})", expr(e)),
        Agg::Max(e) => format!("max({})", expr(e)),
        Agg::Median(e) => format!("median({})", expr(e)),
        Agg::Variance(e) => format!("variance({})", expr(e)),
        Agg::Stddev(e) => format!("stddev({})", expr(e)),
        Agg::Percentile(e, _) => format!("percentile({}, <Decimal>)", expr(e)),
    }
}

fn window(w: &Win) -> String {
    match w {
        Win::Rank => "rank()".into(),
        Win::RowNumber => "row_number()".into(),
        Win::Lag(e) => format!("lag({})", expr(e)),
        Win::Lead(e) => format!("lead({})", expr(e)),
        Win::RunningSum(e) => format!("running_sum({})", expr(e)),
        Win::RollingMean(e, _) => format!("rolling_mean({}, <Int>)", expr(e)),
    }
}

fn expr(e: &Expr) -> String {
    match &e.term {
        Term::Field(n) => format!(".{n}"),
        Term::Lit(_) => format!("<{}>", scalar_ty_name(e.ty)),
        Term::If(c, a, b) => format!("if {} {{ {} }} else {{ {} }}", expr(c), expr(a), expr(b)),
        Term::Un(op, x) => format!("{}({})", op.render().replace('-', "_"), expr(x)),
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
                        expr(a),
                        expr(b)
                    );
                }
            };
            format!("({} {symbol} {})", expr(a), expr(b))
        }
        Term::Ter(op, a, b, c) => format!("{}({}, {}, {})", op.render(), expr(a), expr(b), expr(c)),
        Term::Interpolate(_, parts) => {
            let fields = parts.iter().map(|(x, _)| expr(x)).collect::<Vec<_>>();
            format!("interpolate({})", fields.join(", "))
        }
        Term::Bucket(x, _) => format!("bucket({}, <Int>)", expr(x)),
        Term::Round(x, _) => format!("round_to({}, <Int>)", expr(x)),
    }
}
