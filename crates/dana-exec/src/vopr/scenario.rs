#![forbid(unsafe_code)]

use crate::vopr::rng::SeedRng;
use std::fmt::Write as _;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PipelineFamily {
    JoinAggSuppressWindow,
    PartitionWindow,
    RegulatedQuarantine,
    SetOpsAndDecimal,
    RejectionBoundary,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SuppressKind {
    None,
    DropGroups,
    MaskGroups,
    MaskCells,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RejectionKind {
    FanOutDoubleCount,
    SecretToPublicSink,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DimRow {
    pub dept_id: i64,
    pub dept: String,
    pub tier: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FactRow {
    pub row_id: i64,
    pub person_id: i64,
    pub dept_id: i64,
    pub amount: i64,
    pub bonus: Option<i64>,
    pub price_cents: i64,
    pub note: String,
    pub secret_tok: String,
    pub bad_csv: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Scenario {
    pub seed: u64,
    pub family: PipelineFamily,
    pub dims: Vec<DimRow>,
    pub facts: Vec<FactRow>,
    pub use_left_join: bool,
    pub filter_min_amount: Option<i64>,
    pub use_derive: bool,
    pub suppress: SuppressKind,
    pub min_group_size: u64,
    pub use_window: bool,
    pub limit: Option<usize>,
    pub secret_order: bool,
    pub use_anti_join: bool,
    pub rejection_kind: RejectionKind,
}

#[derive(Clone, Debug)]
pub struct RenderedProgram {
    pub dana_src: String,
    pub policy_src: String,
    pub lock_src: String,
    pub sqlite_lock_src: String,
}

const DEPT_NAMES: [&str; 6] = ["Arts", "Music", "History", "Math", "Physics", "Law"];
const HOSTILE_NOTES: [&str; 10] = [
    "ok",
    "=CMD|calc",
    "+1+2",
    "-42",
    "@SUM(A1:A2)",
    "  padded  ",
    "a,b",
    "quote\"x",
    "caf\u{00e9}",
    "normal_note",
];

#[must_use]
pub fn format_cents(cents: i64) -> String {
    let neg = cents < 0;
    let abs = cents.unsigned_abs();
    let whole = abs / 100;
    let frac = abs % 100;
    if neg {
        format!("-{whole}.{frac:02}")
    } else {
        format!("{whole}.{frac:02}")
    }
}

#[must_use]
pub fn generate_scenario(seed: u64, forced_family: Option<PipelineFamily>) -> Scenario {
    let mut rng = SeedRng::new(seed ^ 0x4441_4e41_564f_5052);
    let family = forced_family.unwrap_or_else(|| match rng.gen_range(12) {
        0..=3 => PipelineFamily::JoinAggSuppressWindow,
        4..=5 => PipelineFamily::PartitionWindow,
        6..=7 => PipelineFamily::RegulatedQuarantine,
        8..=9 => PipelineFamily::SetOpsAndDecimal,
        _ => PipelineFamily::RejectionBoundary,
    });

    let num_dims = 2 + rng.gen_range(4);
    let mut dims = Vec::with_capacity(num_dims);
    for i in 0..num_dims {
        dims.push(DimRow {
            dept_id: (i as i64) + 1,
            dept: DEPT_NAMES[i % DEPT_NAMES.len()].to_owned(),
            tier: rng.gen_i64_range(1, 5),
        });
    }

    let min_group_size = (5 + rng.gen_range(3)) as u64;
    let mut facts = Vec::new();
    let mut next_row_id = 1i64;
    let mut next_person_id = 100i64;

    if family == PipelineFamily::JoinAggSuppressWindow {
        let mut group_targets: Vec<usize> = Vec::with_capacity(num_dims);
        for d in 0..num_dims {
            let k = min_group_size as usize;
            let people_in_dept = match d {
                0 => k + 1,
                1 => k.saturating_sub(1).max(1),
                2 => k,
                _ => match rng.gen_range(4) {
                    0 => k.saturating_sub(1).max(1),
                    1 => k,
                    2 => k + 2,
                    _ => 1,
                },
            };
            group_targets.push(people_in_dept);
        }
        for (d, &people_count) in group_targets.iter().enumerate() {
            let dept_id = (d as i64) + 1;
            for _ in 0..people_count {
                let person_id = next_person_id;
                next_person_id += 1;
                let reps = 1 + rng.gen_range(2);
                for _ in 0..reps {
                    facts.push(make_fact_row(
                        &mut rng,
                        next_row_id,
                        person_id,
                        dept_id,
                        false,
                    ));
                    next_row_id += 1;
                }
            }
        }
        if rng.gen_bool(1, 3) {
            facts.push(make_fact_row(
                &mut rng,
                next_row_id,
                next_person_id,
                999,
                false,
            ));
        }
        rng.shuffle(&mut facts);
    } else {
        let num_facts = 6 + rng.gen_range(20);
        for _ in 0..num_facts {
            let dept_id = if rng.gen_bool(1, 4) {
                999
            } else {
                (rng.gen_range(num_dims) as i64) + 1
            };
            let person_id = 100 + (rng.gen_range(8) as i64);
            let bad_csv = family == PipelineFamily::RegulatedQuarantine && rng.gen_bool(1, 4);
            facts.push(make_fact_row(
                &mut rng,
                next_row_id,
                person_id,
                dept_id,
                bad_csv,
            ));
            next_row_id += 1;
        }
    }

    let suppress = if family == PipelineFamily::JoinAggSuppressWindow {
        match rng.gen_range(4) {
            0 => SuppressKind::DropGroups,
            1 => SuppressKind::MaskGroups,
            2 => SuppressKind::MaskCells,
            _ => SuppressKind::None,
        }
    } else {
        SuppressKind::None
    };

    let filter_min_amount = if rng.gen_bool(1, 2) {
        Some(rng.gen_i64_range(-5, 25))
    } else {
        None
    };

    let limit = if rng.gen_bool(1, 3) {
        Some(1 + rng.gen_range(8))
    } else {
        None
    };

    let rejection_kind = if rng.gen_bool(1, 2) {
        RejectionKind::FanOutDoubleCount
    } else {
        RejectionKind::SecretToPublicSink
    };

    Scenario {
        seed,
        family,
        dims,
        facts,
        use_left_join: rng.gen_bool(1, 3),
        filter_min_amount,
        use_derive: rng.gen_bool(2, 3),
        suppress,
        min_group_size,
        use_window: rng.gen_bool(2, 3),
        limit,
        secret_order: rng.gen_bool(1, 2),
        use_anti_join: rng.gen_bool(1, 2),
        rejection_kind,
    }
}

fn make_fact_row(
    rng: &mut SeedRng,
    row_id: i64,
    person_id: i64,
    dept_id: i64,
    bad_csv: bool,
) -> FactRow {
    let amount = if bad_csv {
        -rng.gen_i64_range(1, 50)
    } else {
        match rng.gen_range(12) {
            0 => 0,
            1 => 1,
            2 => -10,
            3 => 10_000,
            _ => rng.gen_i64_range(1, 200),
        }
    };
    let bonus = match rng.gen_range(5) {
        0 => None,
        1 => Some(0),
        2 => Some(-7),
        _ => Some(rng.gen_i64_range(1, 100)),
    };
    let price_cents = match rng.gen_range(8) {
        0 => 10,
        1 => 20,
        2 => -125,
        3 => 0,
        4 => 999_999,
        _ => rng.gen_i64_range(-500, 5000),
    };
    let note = HOSTILE_NOTES[rng.gen_range(HOSTILE_NOTES.len())].to_owned();
    let secret_tok = format!("VOPR_SEC_{:08x}", rng.next_u64() & 0xffff_ffff);
    FactRow {
        row_id,
        person_id,
        dept_id,
        amount,
        bonus,
        price_cents,
        note,
        secret_tok,
        bad_csv,
    }
}

fn write_fact_schema(dana: &mut String, require_non_neg_amount: bool) {
    let _ = writeln!(dana, "schema Fact {{");
    let _ = writeln!(dana, "  row_id: Int");
    let _ = writeln!(dana, "  person_id: Int [pii]");
    let _ = writeln!(dana, "  dept_id: Int");
    if require_non_neg_amount {
        let _ = writeln!(dana, "  amount: Int where .amount >= 0");
    } else {
        let _ = writeln!(dana, "  amount: Int");
    }
    let _ = writeln!(dana, "  bonus: Int?");
    let _ = writeln!(dana, "  price: Decimal");
    let _ = writeln!(dana, "  note: Text");
    let _ = writeln!(dana, "  secret_tok: Text [secret]");
    let _ = writeln!(dana, "  key(.row_id)");
    let _ = writeln!(dana, "}}");
}

fn write_dim_schema(dana: &mut String) {
    let _ = writeln!(dana, "schema Dim {{");
    let _ = writeln!(dana, "  dept_id: Int");
    let _ = writeln!(dana, "  dept: Text");
    let _ = writeln!(dana, "  tier: Int");
    let _ = writeln!(dana, "  key(.dept_id)");
    let _ = writeln!(dana, "}}");
}

#[must_use]
pub fn render_file_scenario(sc: &Scenario) -> RenderedProgram {
    let mut dana = String::new();
    let has_secret_order = sc.secret_order && sc.family != PipelineFamily::RegulatedQuarantine;
    let order_tags = if has_secret_order { "[secret]" } else { "[]" };
    match sc.family {
        PipelineFamily::JoinAggSuppressWindow => {
            write_dim_schema(&mut dana);
            write_fact_schema(&mut dana, false);
            let _ = writeln!(dana, "source dims = file(\"dims.csv\") as Dim");
            let _ = writeln!(dana, "source facts = file(\"facts.csv\") as Fact");
            let _ = writeln!(dana, "pipeline out = facts.ok");
            if let Some(min_amt) = sc.filter_min_amount {
                let _ = writeln!(dana, "  |> where(.amount >= {min_amt})");
            }
            if sc.use_derive {
                let _ = writeln!(dana, "  |> derive(adj_amount: .amount + (.bonus ?? 0))");
            }
            let join_verb = if sc.use_left_join {
                "left_join_many_to_one"
            } else {
                "join_many_to_one"
            };
            let _ = writeln!(dana, "  |> {join_verb}(dims.ok, on: .dept_id)");
            if sc.use_left_join {
                let _ = writeln!(dana, "  |> derive(dept_label: .dept ?? \"Unknown\")");
                let _ = writeln!(dana, "  |> group_by(.dept_label)");
            } else {
                let _ = writeln!(dana, "  |> group_by(.dept)");
            }
            let sum_col = if sc.use_derive {
                ".adj_amount"
            } else {
                ".amount"
            };
            let _ = writeln!(
                dana,
                "  |> summarize(headcount: count_distinct(.person_id), total: sum({sum_col}), bonus_sum: sum(.bonus), price_sum: sum(.price), cnt: count(), hi: max({sum_col}), lo: min({sum_col}))"
            );
            match sc.suppress {
                SuppressKind::None => {}
                SuppressKind::DropGroups => {
                    let _ = writeln!(
                        dana,
                        "  |> suppress_small_groups(min: {}, distinct_by: .person_id, mode: drop)",
                        sc.min_group_size
                    );
                }
                SuppressKind::MaskGroups => {
                    let _ = writeln!(
                        dana,
                        "  |> suppress_small_groups(min: {}, distinct_by: .person_id, mode: mask)",
                        sc.min_group_size
                    );
                }
                SuppressKind::MaskCells => {
                    let _ = writeln!(
                        dana,
                        "  |> suppress_small_cells(min: {}, distinct_by: .person_id, columns: [.total])",
                        sc.min_group_size
                    );
                }
            }
            let grp_col = if sc.use_left_join {
                ".dept_label"
            } else {
                ".dept"
            };
            if sc.use_window {
                let _ = writeln!(
                    dana,
                    "  |> window(order_by: [desc(.total), asc({grp_col})], rnk: rank(), rn: row_number(), rsum: running_sum(.total))"
                );
            }
            let _ = writeln!(dana, "  |> sort(asc({grp_col}))");
            if let Some(lim) = sc.limit {
                let _ = writeln!(dana, "  |> limit({lim})");
            }
            let _ = writeln!(
                dana,
                "sink report = file(\"out/report.csv\", private: true, sanitize_formulas: true, allows: [pii, secret]) from out"
            );
        }
        PipelineFamily::PartitionWindow => {
            write_fact_schema(&mut dana, false);
            let _ = writeln!(dana, "source facts = file(\"facts.csv\") as Fact");
            let _ = writeln!(dana, "pipeline out = facts.ok");
            if let Some(min_amt) = sc.filter_min_amount {
                let _ = writeln!(dana, "  |> where(.amount >= {min_amt})");
            }
            let _ = writeln!(
                dana,
                "  |> select(.row_id, .dept_id, .amount, .bonus, .price, .note)"
            );
            let _ = writeln!(
                dana,
                "  |> window(partition_by: [.dept_id], order_by: [desc(.amount), asc(.row_id)], rn: row_number(), rnk: rank(), rsum: running_sum(.amount), prev_bonus: lag(.bonus), next_amt: lead(.amount), roll: rolling_mean(.amount, 3))"
            );
            let _ = writeln!(dana, "  |> sort(asc(.dept_id), asc(.rn), asc(.row_id))");
            if let Some(lim) = sc.limit {
                let _ = writeln!(dana, "  |> limit({lim})");
            }
            let _ = writeln!(
                dana,
                "sink report = file(\"out/report.csv\", private: true, sanitize_formulas: true, allows: [pii, secret]) from out"
            );
        }
        PipelineFamily::RegulatedQuarantine => {
            write_fact_schema(&mut dana, true);
            let _ = writeln!(dana, "source facts = file(\"facts.csv\") as Fact");
            let _ = writeln!(dana, "pipeline clean = facts.ok");
            let _ = writeln!(dana, "  |> redact(.secret_tok)");
            let _ = writeln!(
                dana,
                "  |> pseudonymize(.person_id, key: secret(\"hmac_key\"), version: 1)"
            );
            let _ = writeln!(dana, "  |> derive(clean_note: .note.trim)");
            let _ = writeln!(
                dana,
                "  |> select(.row_id, .person_id, .dept_id, .amount, .bonus, .price, .clean_note)"
            );
            let _ = writeln!(dana, "  |> sort(asc(.row_id))");
            let _ = writeln!(
                dana,
                "sink report = file(\"out/report.csv\", private: true, sanitize_formulas: true, allows: [pii, secret]) from clean"
            );
            let _ = writeln!(
                dana,
                "sink bad_rows = file(\"out/quarantine.jsonl\", private: true, allows: [pii, secret]) from facts.bad |> select(.line, .column, .error_kind)"
            );
        }
        PipelineFamily::SetOpsAndDecimal => {
            write_dim_schema(&mut dana);
            write_fact_schema(&mut dana, false);
            let _ = writeln!(dana, "source dims = file(\"dims.csv\") as Dim");
            let _ = writeln!(dana, "source facts = file(\"facts.csv\") as Fact");
            let _ = writeln!(dana, "pipeline out = facts.ok");
            let set_verb = if sc.use_anti_join {
                "anti_join"
            } else {
                "semi_join"
            };
            let _ = writeln!(dana, "  |> {set_verb}(dims.ok, on: .dept_id)");
            if let Some(min_amt) = sc.filter_min_amount {
                let _ = writeln!(dana, "  |> where(.amount >= {min_amt})");
            }
            let _ = writeln!(
                dana,
                "  |> derive(net_price: .price + 0.10, eff_bonus: .bonus ?? -1)"
            );
            let _ = writeln!(dana, "  |> select(.dept_id, .eff_bonus, .net_price)");
            let _ = writeln!(dana, "  |> distinct");
            let _ = writeln!(
                dana,
                "  |> sort(asc(.dept_id), asc(.eff_bonus), asc(.net_price))"
            );
            if let Some(lim) = sc.limit {
                let _ = writeln!(dana, "  |> limit({lim})");
            }
            let _ = writeln!(
                dana,
                "sink report = file(\"out/report.csv\", private: true, sanitize_formulas: true, allows: [pii, secret]) from out"
            );
        }
        PipelineFamily::RejectionBoundary => {
            write_dim_schema(&mut dana);
            write_fact_schema(&mut dana, false);
            let _ = writeln!(dana, "source dims = file(\"dims.csv\") as Dim");
            let _ = writeln!(dana, "source facts = file(\"facts.csv\") as Fact");
            match sc.rejection_kind {
                RejectionKind::FanOutDoubleCount => {
                    let _ = writeln!(dana, "pipeline bad = dims.ok");
                    let _ = writeln!(dana, "  |> join_many(facts.ok, on: .dept_id)");
                    let _ = writeln!(dana, "  |> group_by(.dept)");
                    let _ = writeln!(dana, "  |> summarize(bad_tier: sum(.tier))");
                    let _ = writeln!(
                        dana,
                        "sink report = file(\"out/report.csv\", private: true, sanitize_formulas: true, allows: [pii, secret]) from bad"
                    );
                }
                RejectionKind::SecretToPublicSink => {
                    let _ = writeln!(
                        dana,
                        "pipeline bad = facts.ok |> select(.row_id, .secret_tok)"
                    );
                    let _ = writeln!(
                        dana,
                        "sink report = file(\"out/report.csv\", private: true, sanitize_formulas: true, allows: []) from bad"
                    );
                }
            }
        }
    }

    let policy_src = format!(
        "min_group_size {}\n\
         forbid manual_declassify\n\
         allow read file \"dims.csv\" []\n\
         allow read file \"facts.csv\" [pii, secret]\n\
         allow secret \"hmac_key\"\n\
         allow read db App \"dims\" []\n\
         allow read db App \"facts\" [pii, secret]\n\
         allow write file \"out/report.csv\" [pii, secret]\n\
         allow export file \"out/report.csv\" [pii, secret]\n\
         allow write file \"out/quarantine.jsonl\" [pii, secret]\n\
         allow export file \"out/quarantine.jsonl\" [pii, secret]\n",
        sc.min_group_size
    );

    let lock_src = format!(
        "file \"dims.csv\" {{\n\
         \x20 row []\n\
         \x20 order []\n\
         \x20 dept_id: bigint []\n\
         \x20 dept: text []\n\
         \x20 tier: bigint []\n\
         \x20 key(.dept_id)\n\
         }}\n\
         file \"facts.csv\" {{\n\
         \x20 row []\n\
         \x20 order {order_tags}\n\
         \x20 row_id: bigint []\n\
         \x20 person_id: bigint [pii, person_id]\n\
         \x20 dept_id: bigint []\n\
         \x20 amount: bigint []\n\
         \x20 bonus: bigint? []\n\
         \x20 price: numeric []\n\
         \x20 note: text []\n\
         \x20 secret_tok: text [secret]\n\
         \x20 key(.row_id)\n\
         }}\n"
    );

    let sqlite_lock_src = format!(
        "database App sqlite\n\
         table \"dims\" {{\n\
         \x20 row []\n\
         \x20 order []\n\
         \x20 dept_id: bigint []\n\
         \x20 dept: text []\n\
         \x20 tier: bigint []\n\
         \x20 key(.dept_id)\n\
         }}\n\
         table \"facts\" {{\n\
         \x20 row []\n\
         \x20 order {order_tags}\n\
         \x20 row_id: bigint []\n\
         \x20 person_id: bigint [pii, person_id]\n\
         \x20 dept_id: bigint []\n\
         \x20 amount: bigint []\n\
         \x20 bonus: bigint? []\n\
         \x20 price: numeric []\n\
         \x20 note: text []\n\
         \x20 secret_tok: text [secret]\n\
         \x20 key(.row_id)\n\
         }}\n"
    );

    RenderedProgram {
        dana_src: dana,
        policy_src,
        lock_src,
        sqlite_lock_src,
    }
}

#[must_use]
pub fn render_db_variant(file_dana: &str) -> String {
    file_dana
        .replace("file(\"dims.csv\")", "db(App, \"dims\")")
        .replace("file(\"facts.csv\")", "db(App, \"facts\")")
        .replace("dims.ok", "dims")
        .replace("facts.ok", "facts")
}

#[must_use]
pub fn render_dims_csv(dims: &[DimRow]) -> String {
    let mut out = String::from("dept_id,dept,tier\n");
    for d in dims {
        let _ = writeln!(out, "{},{},{}", d.dept_id, csv_escape(&d.dept), d.tier);
    }
    out
}

#[must_use]
pub fn render_facts_csv(facts: &[FactRow]) -> String {
    let mut out = String::from("row_id,person_id,dept_id,amount,bonus,price,note,secret_tok\n");
    for f in facts {
        let bonus_str = f.bonus.map_or_else(String::new, |v| v.to_string());
        let _ = writeln!(
            out,
            "{},{},{},{},{},{},{},{}",
            f.row_id,
            f.person_id,
            f.dept_id,
            f.amount,
            bonus_str,
            format_cents(f.price_cents),
            csv_escape(&f.note),
            csv_escape(&f.secret_tok)
        );
    }
    out
}

fn csv_escape(s: &str) -> String {
    if s.contains([',', '"', '\n', '\r']) {
        let mut out = String::with_capacity(s.len() + 2);
        out.push('"');
        for ch in s.chars() {
            if ch == '"' {
                out.push('"');
            }
            out.push(ch);
        }
        out.push('"');
        out
    } else {
        s.to_owned()
    }
}

pub fn shrink_scenario<F>(initial: &Scenario, mut still_fails: F) -> Scenario
where
    F: FnMut(&Scenario) -> bool,
{
    let mut cur = initial.clone();

    let mut chunk = cur.facts.len() / 2;
    while chunk > 0 {
        let mut i = 0;
        while i < cur.facts.len() && cur.facts.len() > 1 {
            let end = (i + chunk).min(cur.facts.len());
            if end - i == cur.facts.len() {
                break;
            }
            let mut cand = cur.clone();
            cand.facts.drain(i..end);
            if still_fails(&cand) {
                cur = cand;
            } else {
                i += chunk;
            }
        }
        chunk /= 2;
    }

    let mut idx = 0;
    while idx < cur.dims.len() && cur.dims.len() > 1 {
        let mut cand = cur.clone();
        cand.dims.remove(idx);
        if still_fails(&cand) {
            cur = cand;
        } else {
            idx += 1;
        }
    }

    if cur.use_window {
        let mut cand = cur.clone();
        cand.use_window = false;
        if still_fails(&cand) {
            cur = cand;
        }
    }
    if cur.use_derive {
        let mut cand = cur.clone();
        cand.use_derive = false;
        if still_fails(&cand) {
            cur = cand;
        }
    }
    if cur.filter_min_amount.is_some() {
        let mut cand = cur.clone();
        cand.filter_min_amount = None;
        if still_fails(&cand) {
            cur = cand;
        }
    }
    if cur.limit.is_some() {
        let mut cand = cur.clone();
        cand.limit = None;
        if still_fails(&cand) {
            cur = cand;
        }
    }
    if cur.suppress != SuppressKind::None {
        let mut cand = cur.clone();
        cand.suppress = SuppressKind::None;
        if still_fails(&cand) {
            cur = cand;
        }
    }
    cur
}
