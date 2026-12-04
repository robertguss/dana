//! Privacy-aware dataset & script regression diff (`dana diff`).
//!
//! Supports schema diffs, `--key` row-level insert/update/delete diffs (sensitive cells redacted),
//! KS/PSI/histogram statistical drift (Shared Contract #3 with `driftkeel`), `--git REV1 REV2`
//! privacy-regression diffing on `.dana` scripts, and terminal / Markdown / HTML / JSON output.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::mpsc::{Receiver, SyncSender, sync_channel};

use crate::base::SourceMap;
use crate::check::{check_resolved_with_lock, resolve_module_in_dir};
use crate::core::bigint::{BigInt, DEC_SCALE};
use crate::core::check::base_of_scalar;
use crate::core::syntax::{ColSpec, Policy, ScalarTy, TagSet};
use crate::formats::glob::{InstantLoadOpts, LoadedSource, load_instant_source};
use crate::formats::json::{JsonValue, to_json_compact};
use crate::oracle::cli::parse_comma_tags;
use crate::oracle::value::{Val, redact_tags, render_decimal, val_cmp};
use crate::repl::format_public_cell;
use crate::stats::extract_numeric_col_vm;
use crate::stats::profile::format_scalar_ty_name;
use crate::syntax::{
    CallArg, Expr, ExprKind, FnStmt, Module, Stmt, StmtKind, TopItem, TypeArg, TypeKind,
    parse_module,
};
use crate::vm::VmTable;
use crate::vm::batch::{BATCH_SIZE, Batch, Column, ColumnData};
use crate::vm::key::{cmp_col_cells, eq_col_cells};

type RowPos = (usize, usize);

const SAMPLE_LIMIT: usize = 15;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiffFormat {
    Terminal,
    Markdown,
    Html,
    Json,
}

impl DiffFormat {
    fn parse(raw: &str) -> Result<Self, String> {
        match raw.to_ascii_lowercase().as_str() {
            "terminal" | "text" => Ok(Self::Terminal),
            "markdown" | "md" => Ok(Self::Markdown),
            "html" => Ok(Self::Html),
            "json" => Ok(Self::Json),
            other => Err(format!(
                "unsupported format `{other}` (expected terminal, markdown, html, or json)"
            )),
        }
    }
}

#[derive(Clone, Debug)]
pub struct SchemaChange {
    pub column: String,
    pub kind: String,
    pub left: String,
    pub right: String,
}

#[derive(Clone, Debug)]
pub struct KeyRowDiff {
    pub inserted: usize,
    pub deleted: usize,
    pub updated: usize,
    pub sample_changes: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct ColumnDrift {
    pub column: String,
    pub ks_stat: f64,
    pub psi: f64,
    pub left_mean: f64,
    pub right_mean: f64,
    pub left_hist: String,
    pub right_hist: String,
}

#[derive(Clone, Debug)]
pub struct DatasetDiffReport {
    pub left_label: String,
    pub right_label: String,
    pub left_rows: usize,
    pub right_rows: usize,
    pub schema_changes: Vec<SchemaChange>,
    pub key_diff: Option<KeyRowDiff>,
    pub drift: Vec<ColumnDrift>,
    pub drift_sampled: bool,
    pub privacy_regressions: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct ScriptPrivacyDiff {
    pub script_path: String,
    pub rev1: String,
    pub rev2: String,
    pub regressions: Vec<String>,
    pub notes: Vec<String>,
}

pub(crate) fn cmd_diff(args: &[String]) -> i32 {
    let mut format = DiffFormat::Terminal;
    let mut key_col: Option<String> = None;
    let mut policy_path: Option<PathBuf> = None;
    let mut allowed_show = TagSet::empty();
    let mut fail_on_regression = false;
    let mut git_revs: Option<(String, String)> = None;
    let mut positionals: Vec<String> = Vec::new();
    let mut after_dd = false;
    let mut i = 0usize;

    while i < args.len() {
        let arg = args[i].as_str();
        if after_dd {
            positionals.push(arg.to_string());
            i += 1;
            continue;
        }
        if arg == "--" {
            after_dd = true;
            i += 1;
            continue;
        }
        if let Some(v) = arg.strip_prefix("--format=") {
            match DiffFormat::parse(v) {
                Ok(f) => format = f,
                Err(e) => {
                    eprintln!("dana diff: {e}");
                    return 2;
                }
            }
        } else if let Some(v) = arg.strip_prefix("--key=") {
            key_col = Some(v.trim_start_matches('.').to_string());
        } else if let Some(v) = arg.strip_prefix("--policy=") {
            policy_path = Some(PathBuf::from(v));
        } else if let Some(v) = arg.strip_prefix("--show-sensitive=") {
            match parse_comma_tags(v) {
                Ok(t) => allowed_show = allowed_show.union(&t),
                Err(e) => {
                    eprintln!("dana diff: invalid `--show-sensitive`: {e}");
                    return 2;
                }
            }
        } else {
            match arg {
                "--format" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana diff: `--format` requires terminal|markdown|html|json");
                        return 2;
                    };
                    match DiffFormat::parse(v) {
                        Ok(f) => format = f,
                        Err(e) => {
                            eprintln!("dana diff: {e}");
                            return 2;
                        }
                    }
                }
                "--key" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana diff: `--key` requires a column name");
                        return 2;
                    };
                    key_col = Some(v.trim_start_matches('.').to_string());
                }
                "--policy" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana diff: `--policy` requires a file path");
                        return 2;
                    };
                    policy_path = Some(PathBuf::from(v));
                }
                "--show-sensitive" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana diff: `--show-sensitive` requires comma-separated tags");
                        return 2;
                    };
                    match parse_comma_tags(v) {
                        Ok(t) => allowed_show = allowed_show.union(&t),
                        Err(e) => {
                            eprintln!("dana diff: invalid `--show-sensitive`: {e}");
                            return 2;
                        }
                    }
                }
                "--git" => {
                    let Some(r1) = args.get(i + 1) else {
                        eprintln!("dana diff: `--git` requires two revisions `<REV1> <REV2>`");
                        return 2;
                    };
                    let Some(r2) = args.get(i + 2) else {
                        eprintln!("dana diff: `--git` requires two revisions `<REV1> <REV2>`");
                        return 2;
                    };
                    git_revs = Some((r1.clone(), r2.clone()));
                    i += 2;
                }
                "--fail-on-regression" => fail_on_regression = true,
                "--help" | "-h" => {
                    println!(
                        "usage:\n  dana diff [--key .col] [--format terminal|markdown|html|json] [--policy FILE] [--show-sensitive TAGS] [--fail-on-regression] <LEFT> <RIGHT>\n  dana diff --git <REV1> <REV2> [--format terminal|markdown|html|json] [--fail-on-regression] -- <SCRIPT.dana>"
                    );
                    return 0;
                }
                flag if flag.starts_with('-') => {
                    eprintln!("dana diff: unknown flag `{flag}`");
                    return 2;
                }
                pos => positionals.push(pos.to_string()),
            }
        }
        i += 1;
    }

    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));

    if let Some((rev1, rev2)) = git_revs {
        let Some(script_path) = positionals.first() else {
            eprintln!("dana diff --git: missing script path");
            return 2;
        };
        match diff_git_scripts(&cwd, &rev1, &rev2, script_path) {
            Ok(report) => {
                print!("{}", render_script_privacy_diff(&report, format));
                if fail_on_regression && !report.regressions.is_empty() {
                    1
                } else {
                    0
                }
            }
            Err(e) => {
                eprintln!("dana diff --git: {e}");
                1
            }
        }
    } else {
        if positionals.len() != 2 {
            eprintln!("dana diff: expected `<LEFT> <RIGHT>`");
            return 2;
        }
        let policy = match super::load_policy_for_dir(&cwd, policy_path.as_deref()) {
            Ok(p) => p,
            Err(d) => {
                eprintln!("dana diff: {}", d.message());
                return 1;
            }
        };
        if let Err(e) = check_diff_policy(policy.as_ref(), &allowed_show) {
            eprintln!("dana diff: {e}");
            return 1;
        }
        let opts = InstantLoadOpts::default();
        let report = match stream_diff(
            &positionals[0],
            &positionals[1],
            &cwd,
            key_col.as_deref(),
            &allowed_show,
        )
        .unwrap_or_else(|| {
            let left = load_instant_source(&positionals[0], &cwd, &opts)
                .map_err(|e| format!("left source: {e}"))?;
            let right = load_instant_source(&positionals[1], &cwd, &opts)
                .map_err(|e| format!("right source: {e}"))?;
            diff_datasets(&left, &right, key_col.as_deref(), &allowed_show)
        }) {
            Ok(r) => r,
            Err(e) => {
                eprintln!("dana diff: {e}");
                return 1;
            }
        };
        print!("{}", render_dataset_diff(&report, format));
        if fail_on_regression && !report.privacy_regressions.is_empty() {
            1
        } else {
            0
        }
    }
}

fn check_diff_policy(policy: Option<&Policy>, allowed_show: &TagSet) -> Result<(), String> {
    if !allowed_show.is_empty() && policy.is_some_and(|p| p.forbid_repl_sensitive) {
        return Err(format!(
            "`dana.policy` forbids `--show-sensitive` (requested tags: [{}])",
            allowed_show.elems().join(", ")
        ));
    }
    Ok(())
}

/// Compute schema, key-row, KS/PSI statistical drift, and privacy-regression diffs between two datasets.
pub fn diff_datasets(
    left: &LoadedSource,
    right: &LoadedSource,
    key_col: Option<&str>,
    allowed_show: &TagSet,
) -> Result<DatasetDiffReport, String> {
    let ltbl = left.table.as_ref();
    let rtbl = right.table.as_ref();

    let mut schema_changes = Vec::new();
    let mut privacy_regressions = Vec::new();
    let lmap: HashMap<&str, usize> = ltbl
        .cols
        .iter()
        .enumerate()
        .map(|(i, c)| (c.name.as_str(), i))
        .collect();
    let rmap: HashMap<&str, usize> = rtbl
        .cols
        .iter()
        .enumerate()
        .map(|(i, c)| (c.name.as_str(), i))
        .collect();

    for lc in &ltbl.cols {
        if let Some(&ri) = rmap.get(lc.name.as_str()) {
            let rc = &rtbl.cols[ri];
            let lt = format_scalar_ty_name(&lc.ty);
            let rt = format_scalar_ty_name(&rc.ty);
            if lt != rt {
                schema_changes.push(SchemaChange {
                    column: lc.name.clone(),
                    kind: "type_changed".to_string(),
                    left: lt,
                    right: rt,
                });
            }
            if lc.tags != rc.tags {
                let ltags = lc.tags.elems().join(", ");
                let rtags = rc.tags.elems().join(", ");
                schema_changes.push(SchemaChange {
                    column: lc.name.clone(),
                    kind: "tags_changed".to_string(),
                    left: format!("[{ltags}]"),
                    right: format!("[{rtags}]"),
                });
                let new_tags = rc.tags.diff(&lc.tags);
                if !new_tags.is_empty() {
                    privacy_regressions.push(format!(
                        "column `{}` gained sensitivity tags [{}]",
                        lc.name,
                        new_tags.elems().join(", ")
                    ));
                }
            }
        } else {
            schema_changes.push(SchemaChange {
                column: lc.name.clone(),
                kind: "removed".to_string(),
                left: format_scalar_ty_name(&lc.ty),
                right: String::new(),
            });
        }
    }
    for rc in &rtbl.cols {
        if !lmap.contains_key(rc.name.as_str()) {
            schema_changes.push(SchemaChange {
                column: rc.name.clone(),
                kind: "added".to_string(),
                left: String::new(),
                right: format_scalar_ty_name(&rc.ty),
            });
            if !rc.tags.is_empty() {
                privacy_regressions.push(format!(
                    "new sensitive column `{}` added with tags [{}]",
                    rc.name,
                    rc.tags.elems().join(", ")
                ));
            }
        }
    }

    let key_diff = match key_col {
        Some(k) => compute_key_diff(ltbl, rtbl, k, allowed_show)?,
        None => None,
    };

    let mut drift = Vec::new();
    for lc in &ltbl.cols {
        let Some(&ri) = rmap.get(lc.name.as_str()) else {
            continue;
        };
        let rc = &rtbl.cols[ri];
        if !lc.tags.diff(allowed_show).is_empty() || !rc.tags.diff(allowed_show).is_empty() {
            continue;
        }
        let lvals = extract_numeric_col_vm(ltbl, &lc.name).unwrap_or_default();
        let rvals = extract_numeric_col_vm(rtbl, &rc.name).unwrap_or_default();
        if lvals.len() >= 2 && rvals.len() >= 2 {
            let ks_stat = two_sample_ks(&lvals, &rvals);
            let psi = compute_psi(&lvals, &rvals, 10);
            let left_mean = lvals.iter().sum::<f64>() / (lvals.len() as f64);
            let right_mean = rvals.iter().sum::<f64>() / (rvals.len() as f64);
            let min = lvals
                .iter()
                .chain(&rvals)
                .copied()
                .fold(f64::INFINITY, f64::min);
            let max = lvals
                .iter()
                .chain(&rvals)
                .copied()
                .fold(f64::NEG_INFINITY, f64::max);
            drift.push(ColumnDrift {
                column: lc.name.clone(),
                ks_stat,
                psi,
                left_mean,
                right_mean,
                left_hist: unicode_hist(&lvals, min, max),
                right_hist: unicode_hist(&rvals, min, max),
            });
        }
    }

    Ok(DatasetDiffReport {
        left_label: left.spec.clone(),
        right_label: right.spec.clone(),
        left_rows: ltbl.total_rows(),
        right_rows: rtbl.total_rows(),
        schema_changes,
        key_diff,
        drift,
        drift_sampled: false,
        privacy_regressions,
    })
}

fn compute_key_diff(
    ltbl: &VmTable,
    rtbl: &VmTable,
    key_name: &str,
    allowed_show: &TagSet,
) -> Result<Option<KeyRowDiff>, String> {
    let (Some(lki), Some(rki)) = (ltbl.find_col_idx(key_name), rtbl.find_col_idx(key_name)) else {
        return Ok(None);
    };
    let key_tags = ltbl.cols[lki]
        .tags
        .union(&rtbl.cols[rki].tags)
        .diff(allowed_show);
    let show_key = |k: &Val| {
        if key_tags.is_empty() {
            format_public_cell(k)
        } else {
            redact_tags(&key_tags)
        }
    };
    let common_cols: Vec<(&str, usize, usize, TagSet)> = ltbl
        .cols
        .iter()
        .enumerate()
        .filter(|&(li, _)| li != lki)
        .filter_map(|(li, lc)| {
            let ri = rtbl.find_col_idx(&lc.name)?;
            let hidden = lc.tags.union(&rtbl.cols[ri].tags).diff(allowed_show);
            Some((lc.name.as_str(), li, ri, hidden))
        })
        .collect();
    let cell_changes = |(lb, lr): RowPos, (rb, rr): RowPos| {
        common_cols
            .iter()
            .filter_map(move |(name, li, ri, hidden)| {
                let lcol = &ltbl.batches[lb].cols[*li];
                let rcol = &rtbl.batches[rb].cols[*ri];
                if eq_col_cells(lcol, lr, rcol, rr) {
                    return None;
                }
                let lv = format_public_cell(&lcol.get_val(lr));
                let rv = format_public_cell(&rcol.get_val(rr));
                if lv == rv {
                    None
                } else if hidden.is_empty() {
                    Some(format!("{name}: {lv} -> {rv}"))
                } else {
                    let m = redact_tags(hidden);
                    Some(format!("{name}: {m} -> {m}"))
                }
            })
    };

    let widen = is_decimal(&ltbl.cols[lki]) || is_decimal(&rtbl.cols[rki]);
    let mut lrows: HashMap<String, (RowPos, bool)> = HashMap::with_capacity(ltbl.total_rows());
    lrows.extend(column_cells(ltbl, lki).map(|(lpos, key)| (key_text(&key, widen), (lpos, false))));
    let mut matched = 0usize;
    let mut updated = 0usize;
    let mut changed = Vec::new();
    let mut right_only = HashSet::new();
    let mut added = Vec::new();
    for (rpos, key) in column_cells(rtbl, rki) {
        let text = key_text(&key, widen);
        if let Some((lpos, seen)) = lrows.get_mut(&text) {
            if !std::mem::replace(seen, true) {
                matched += 1;
                let lpos = *lpos;
                if cell_changes(lpos, rpos).next().is_some() {
                    updated += 1;
                    keep_first(&mut changed, cell_at(ltbl, lki, lpos), |key| {
                        let cells: Vec<String> = cell_changes(lpos, rpos).collect();
                        format!("~ key={}: {}", show_key(key), cells.join(", "))
                    });
                }
            }
        } else if right_only.insert(text) {
            keep_first(&mut added, key, |key| format!("+ key={}", show_key(key)));
        }
    }

    let repeats: Vec<String> = [
        ("left", ltbl.total_rows() - lrows.len()),
        ("right", rtbl.total_rows() - matched - right_only.len()),
    ]
    .into_iter()
    .filter(|&(_, n)| n > 0)
    .map(|(side, n)| format!("{n} row(s) repeat an earlier key in the {side} source"))
    .collect();
    if !repeats.is_empty() {
        return Err(format!(
            "key column `{key_name}` is not unique: {}",
            repeats.join(", ")
        ));
    }

    for &(lpos, seen) in lrows.values() {
        if !seen {
            keep_first(&mut changed, cell_at(ltbl, lki, lpos), |key| {
                format!("- key={}", show_key(key))
            });
        }
    }
    Ok(Some(KeyRowDiff {
        inserted: right_only.len(),
        deleted: lrows.len() - matched,
        updated,
        sample_changes: changed
            .into_iter()
            .chain(added)
            .map(|(_, line)| line)
            .take(SAMPLE_LIMIT)
            .collect(),
    }))
}

fn is_decimal(col: &ColSpec) -> bool {
    *base_of_scalar(&col.ty) == ScalarTy::Decimal
}

fn column_cells(tbl: &VmTable, col_idx: usize) -> impl Iterator<Item = (RowPos, Val)> {
    tbl.batches.iter().enumerate().flat_map(move |(bi, b)| {
        b.active_indices().into_iter().map(move |r| {
            let r = usize::from(r);
            ((bi, r), b.cols[col_idx].get_val(r))
        })
    })
}

fn key_text(key: &Val, widen: bool) -> String {
    match key {
        Val::OptSome(inner) => key_text(inner, widen),
        Val::Int(n) if widen => render_decimal(&(n * &BigInt::from(DEC_SCALE))),
        other => format_public_cell(other),
    }
}

fn cell_at(tbl: &VmTable, col_idx: usize, (bi, r): RowPos) -> Val {
    tbl.batches[bi].cols[col_idx].get_val(r)
}

fn keep_first(sample: &mut Vec<(Val, String)>, key: Val, line: impl FnOnce(&Val) -> String) {
    let at = sample.partition_point(|(k, _)| val_cmp(k, &key) != Ordering::Greater);
    if at < SAMPLE_LIMIT {
        let line = line(&key);
        sample.insert(at, (key, line));
        sample.truncate(SAMPLE_LIMIT);
    }
}

/// Compute the two-sample Kolmogorov-Smirnov statistic `D in [0, 1]`.
#[must_use]
pub fn two_sample_ks(left: &[f64], right: &[f64]) -> f64 {
    if left.is_empty() || right.is_empty() {
        return 0.0;
    }
    let mut a = left.to_vec();
    let mut b = right.to_vec();
    a.sort_by(f64::total_cmp);
    b.sort_by(f64::total_cmp);
    let n1 = a.len() as f64;
    let n2 = b.len() as f64;
    let mut i = 0usize;
    let mut j = 0usize;
    let mut max_d = 0.0_f64;
    while i < a.len() && j < b.len() {
        let v = if a[i].total_cmp(&b[j]).is_gt() {
            b[j]
        } else {
            a[i]
        };
        while i < a.len() && (a[i] == v || a[i].total_cmp(&v).is_eq()) {
            i += 1;
        }
        while j < b.len() && (b[j] == v || b[j].total_cmp(&v).is_eq()) {
            j += 1;
        }
        let d = ((i as f64) / n1 - (j as f64) / n2).abs();
        if d > max_d {
            max_d = d;
        }
    }
    max_d
}

/// Compute the Population Stability Index (PSI) across `bins` equal-width buckets.
#[must_use]
pub fn compute_psi(left: &[f64], right: &[f64], bins: usize) -> f64 {
    if left.is_empty() || right.is_empty() || bins == 0 {
        return 0.0;
    }
    let min = left
        .iter()
        .chain(right)
        .copied()
        .fold(f64::INFINITY, f64::min);
    let max = left
        .iter()
        .chain(right)
        .copied()
        .fold(f64::NEG_INFINITY, f64::max);
    let span = max - min;
    if span == 0.0 {
        return 0.0;
    }
    let mut lc = vec![0usize; bins];
    let mut rc = vec![0usize; bins];
    for &v in left {
        let idx = ((((v - min) / span).clamp(0.0, 0.999_999)) * (bins as f64)) as usize;
        lc[idx.min(bins - 1)] += 1;
    }
    for &v in right {
        let idx = ((((v - min) / span).clamp(0.0, 0.999_999)) * (bins as f64)) as usize;
        rc[idx.min(bins - 1)] += 1;
    }
    let eps = 1e-6_f64;
    let mut psi = 0.0_f64;
    for i in 0..bins {
        let p = ((lc[i] as f64) / (left.len() as f64)).max(eps);
        let q = ((rc[i] as f64) / (right.len() as f64)).max(eps);
        psi += (q - p) * (q / p).ln();
    }
    psi
}

fn unicode_hist(vals: &[f64], min: f64, max: f64) -> String {
    const BARS: [char; 8] = ['▁', '▂', '▃', '▄', '▅', '▆', '▇', '█'];
    let bins = 8usize;
    let span = max - min;
    if span == 0.0 {
        return "▄".repeat(bins);
    }
    let mut counts = [0usize; 8];
    for &v in vals {
        let idx = ((((v - min) / span).clamp(0.0, 0.999_999)) * (bins as f64)) as usize;
        counts[idx.min(bins - 1)] += 1;
    }
    let max_c = counts.iter().copied().max().unwrap_or(1).max(1);
    counts
        .iter()
        .map(|&c| BARS[(c * (BARS.len() - 1)) / max_c])
        .collect()
}

#[derive(Default)]
struct ScriptPrivacySummary {
    sink_allows: BTreeMap<String, BTreeSet<String>>,
    min_group_sizes: BTreeMap<String, i64>,
    schema_tags: BTreeMap<String, BTreeSet<String>>,
}

/// Compare two Dana script sources for privacy regressions (newly allowed sink tags, removed
/// schema sensitivity tags, or lowered `suppress_small_groups`/`suppress_small_cells` `min:` sizes).
///
/// # Errors
/// Returns an error string if either script fails to parse.
pub fn diff_script_sources(
    script_path: &str,
    rev1: &str,
    src1: &str,
    rev2: &str,
    src2: &str,
    base_dir: &Path,
) -> Result<ScriptPrivacyDiff, String> {
    let s1 = summarize_script_privacy(script_path, src1, base_dir)?;
    let s2 = summarize_script_privacy(script_path, src2, base_dir)?;

    let mut regressions = Vec::new();
    let mut notes = Vec::new();

    for (sink, tags2) in &s2.sink_allows {
        let empty = BTreeSet::new();
        let tags1 = s1.sink_allows.get(sink).unwrap_or(&empty);
        let added: Vec<String> = tags2.difference(tags1).cloned().collect();
        if !added.is_empty() {
            regressions.push(format!(
                "sink `{sink}` newly allows sensitive tags [{}]",
                added.join(", ")
            ));
        }
    }

    for (col, tags1) in &s1.schema_tags {
        let empty = BTreeSet::new();
        let tags2 = s2.schema_tags.get(col).unwrap_or(&empty);
        let dropped: Vec<String> = tags1.difference(tags2).cloned().collect();
        if !dropped.is_empty() {
            regressions.push(format!(
                "schema field `{col}` lost sensitivity tags [{}]",
                dropped.join(", ")
            ));
        }
    }

    for (k, &min1) in &s1.min_group_sizes {
        match s2.min_group_sizes.get(k) {
            Some(&min2) if min2 < min1 => {
                regressions.push(format!(
                    "`{k}` lowered `min:` threshold from {min1} to {min2}"
                ));
            }
            None => {
                regressions.push(format!("`{k}` suppression rule (min: {min1}) was removed"));
            }
            Some(&min2) if min2 > min1 => {
                notes.push(format!(
                    "`{k}` tightened `min:` threshold from {min1} to {min2}"
                ));
            }
            _ => {}
        }
    }

    Ok(ScriptPrivacyDiff {
        script_path: script_path.to_string(),
        rev1: rev1.to_string(),
        rev2: rev2.to_string(),
        regressions,
        notes,
    })
}

fn diff_git_scripts(
    repo_dir: &Path,
    rev1: &str,
    rev2: &str,
    script_path: &str,
) -> Result<ScriptPrivacyDiff, String> {
    let src1 = read_git_rev_file(repo_dir, rev1, script_path)?;
    let src2 = read_git_rev_file(repo_dir, rev2, script_path)?;
    diff_script_sources(script_path, rev1, &src1, rev2, &src2, repo_dir)
}

fn read_git_rev_file(repo_dir: &Path, rev: &str, path: &str) -> Result<String, String> {
    if rev.eq_ignore_ascii_case("WORKTREE") {
        let full = repo_dir.join(path);
        return std::fs::read_to_string(&full).map_err(|e| format!("{}: {e}", full.display()));
    }
    let out = Command::new("git")
        .current_dir(repo_dir)
        .args(["show", &format!("{rev}:{path}")])
        .output()
        .map_err(|e| format!("failed to invoke git: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "git show {rev}:{path} failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    String::from_utf8(out.stdout).map_err(|e| format!("non-UTF-8 file in {rev}:{path}: {e}"))
}

fn summarize_script_privacy(
    name: &str,
    src: &str,
    base_dir: &Path,
) -> Result<ScriptPrivacySummary, String> {
    let mut sm = SourceMap::new();
    let fid = sm.add_file(name.to_string(), src.to_string());
    let parsed = parse_module(fid, src).map_err(|d| crate::base::render_diagnostic(&d, &sm))?;
    let mut summary = ScriptPrivacySummary::default();
    collect_ast_privacy(&parsed, &mut summary);

    if let Ok(resolved) = resolve_module_in_dir(fid, parsed, Some(base_dir), None, &mut sm)
        && let Ok(checked) = check_resolved_with_lock(&resolved, &sm, None)
    {
        for f in &checked.exec.funs {
            for (_, lty) in &f.params {
                match &lty.ty {
                    crate::core::syntax::Ty::WriteFiles { root, allows } => {
                        let entry = summary
                            .sink_allows
                            .entry(format!("WriteFiles({root})"))
                            .or_default();
                        for t in allows.elems() {
                            entry.insert(t.clone());
                        }
                    }
                    crate::core::syntax::Ty::Console(allows) => {
                        let entry = summary
                            .sink_allows
                            .entry("Console".to_string())
                            .or_default();
                        for t in allows.elems() {
                            entry.insert(t.clone());
                        }
                    }
                    crate::core::syntax::Ty::HttpsAllow { host, allows } => {
                        let entry = summary
                            .sink_allows
                            .entry(format!("HttpsAllow({host})"))
                            .or_default();
                        for t in allows.elems() {
                            entry.insert(t.clone());
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    Ok(summary)
}

fn collect_ast_privacy(module: &Module, out: &mut ScriptPrivacySummary) {
    for item in &module.items {
        match item {
            TopItem::Schema(s) => {
                for f in &s.fields {
                    let set = out
                        .schema_tags
                        .entry(format!("{}.{}", s.name.name, f.name.name))
                        .or_default();
                    for t in &f.tags {
                        set.insert(t.name.clone());
                    }
                }
            }
            TopItem::Fn(f) => {
                for p in &f.params {
                    if let TypeKind::Named { name, args } = &p.ty.kind
                        && matches!(
                            name.name.as_str(),
                            "WriteFiles"
                                | "Console"
                                | "HttpsAllow"
                                | "LocalHttpAllow"
                                | "S3Allow"
                                | "LocalSocketAllow"
                        )
                    {
                        let target = args.iter().find_map(|a| match a {
                            TypeArg::Text { value, .. } => Some(value.clone()),
                            _ => None,
                        });
                        let sink_key = match target {
                            Some(t) => format!("{}({t})", name.name),
                            None => name.name.clone(),
                        };
                        let entry = out.sink_allows.entry(sink_key).or_default();
                        for a in args {
                            if let TypeArg::NamedTags { name: an, tags, .. } = a
                                && an.name == "allows"
                            {
                                for t in tags {
                                    entry.insert(t.name.clone());
                                }
                            }
                        }
                    }
                }
                for fn_stmt in &f.body {
                    if let FnStmt::Stmt(stmt) = fn_stmt {
                        collect_stmt_suppression(stmt, &f.name.name, out);
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_stmt_suppression(stmt: &Stmt, fn_name: &str, out: &mut ScriptPrivacySummary) {
    match &stmt.kind {
        StmtKind::Assign { rhs, .. } | StmtKind::Var { value: rhs, .. } | StmtKind::Expr(rhs) => {
            collect_expr_suppression(rhs, fn_name, out);
        }
        StmtKind::Return { value: Some(e), .. } => collect_expr_suppression(e, fn_name, out),
        StmtKind::For { iter, body, .. } => {
            collect_expr_suppression(iter, fn_name, out);
            for s in body {
                collect_stmt_suppression(s, fn_name, out);
            }
        }
        StmtKind::While { cond, body, .. } => {
            collect_expr_suppression(cond, fn_name, out);
            for s in body {
                collect_stmt_suppression(s, fn_name, out);
            }
        }
        _ => {}
    }
}

fn collect_expr_suppression(expr: &Expr, fn_name: &str, out: &mut ScriptPrivacySummary) {
    match &expr.kind {
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_expr_suppression(lhs, fn_name, out);
            collect_expr_suppression(rhs, fn_name, out);
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Ident(name) = &callee.kind
                && matches!(
                    name.as_str(),
                    "suppress_small_groups" | "suppress_small_cells"
                )
            {
                for arg in args {
                    if let CallArg::Named {
                        name: an, value, ..
                    } = arg
                        && an.name == "min"
                        && let ExprKind::Int(raw) = &value.kind
                        && let Ok(n) = raw.parse::<i64>()
                    {
                        let key = format!("{fn_name}:{name}");
                        out.min_group_sizes
                            .entry(key)
                            .and_modify(|cur| *cur = (*cur).min(n))
                            .or_insert(n);
                    }
                }
            }
            collect_expr_suppression(callee, fn_name, out);
            for arg in args {
                match arg {
                    CallArg::Positional(e) | CallArg::Named { value: e, .. } => {
                        collect_expr_suppression(e, fn_name, out);
                    }
                }
            }
        }
        ExprKind::Field { receiver, .. } => collect_expr_suppression(receiver, fn_name, out),
        ExprKind::Paren(inner) | ExprKind::Unary { expr: inner, .. } => {
            collect_expr_suppression(inner, fn_name, out);
        }
        _ => {}
    }
}

/// Render a [`DatasetDiffReport`] in terminal, GitHub PR Markdown, self-contained HTML, or JSON.
#[must_use]
pub fn render_dataset_diff(report: &DatasetDiffReport, fmt: DiffFormat) -> String {
    match fmt {
        DiffFormat::Terminal => {
            let mut out = String::new();
            let delta = report.right_rows as isize - report.left_rows as isize;
            let _ = writeln!(
                out,
                "dana diff: {} ({} rows) -> {} ({} rows, delta {:+})",
                report.left_label, report.left_rows, report.right_label, report.right_rows, delta
            );
            if !report.schema_changes.is_empty() {
                out.push_str("Schema changes:\n");
                for sc in &report.schema_changes {
                    let _ = writeln!(
                        out,
                        "  {} {}: {} -> {}",
                        sc.kind, sc.column, sc.left, sc.right
                    );
                }
            }
            if let Some(ref kd) = report.key_diff {
                let _ = writeln!(
                    out,
                    "Row diff: +{} inserted, -{} deleted, ~{} updated",
                    kd.inserted, kd.deleted, kd.updated
                );
                for s in &kd.sample_changes {
                    let _ = writeln!(out, "  {s}");
                }
            }
            if !report.drift.is_empty() {
                out.push_str(if report.drift_sampled {
                    "Statistical drift (sampled distributions):\n"
                } else {
                    "Statistical drift:\n"
                });
                for d in &report.drift {
                    let _ = writeln!(
                        out,
                        "  {}: KS={:.3} PSI={:.3} mean={:.3}->{:.3} hist={} -> {}",
                        d.column,
                        d.ks_stat,
                        d.psi,
                        d.left_mean,
                        d.right_mean,
                        d.left_hist,
                        d.right_hist
                    );
                }
            }
            if !report.privacy_regressions.is_empty() {
                out.push_str("Privacy regressions:\n");
                for r in &report.privacy_regressions {
                    let _ = writeln!(out, "  ! {r}");
                }
            }
            out
        }
        DiffFormat::Markdown => {
            let mut out = String::new();
            let delta = report.right_rows as isize - report.left_rows as isize;
            let _ = writeln!(
                out,
                "## Dana Diff: `{}` → `{}`\n",
                report.left_label, report.right_label
            );
            let _ = writeln!(
                out,
                "- **Rows:** {} → {} (`{:+}`)",
                report.left_rows, report.right_rows, delta
            );
            if let Some(ref kd) = report.key_diff {
                let _ = writeln!(
                    out,
                    "- **Key diff:** +{} inserted, -{} deleted, ~{} updated",
                    kd.inserted, kd.deleted, kd.updated
                );
            }
            if !report.drift.is_empty() {
                if report.drift_sampled {
                    out.push_str("\nDistribution metrics are sampled.\n");
                }
                out.push_str("\n| Column | KS | PSI | Mean (L → R) | Histogram |\n| --- | ---: | ---: | ---: | --- |\n");
                for d in &report.drift {
                    let _ = writeln!(
                        out,
                        "| `{}` | {:.3} | {:.3} | {:.3} → {:.3} | `{}` → `{}` |",
                        d.column,
                        d.ks_stat,
                        d.psi,
                        d.left_mean,
                        d.right_mean,
                        d.left_hist,
                        d.right_hist
                    );
                }
            }
            if !report.privacy_regressions.is_empty() {
                out.push_str("\n### Privacy Regressions\n");
                for r in &report.privacy_regressions {
                    let _ = writeln!(out, "- {r}");
                }
            }
            out
        }
        DiffFormat::Html => {
            let md = render_dataset_diff(report, DiffFormat::Terminal);
            format!(
                "<!DOCTYPE html><html><head><meta charset=\"utf-8\"><title>Dana Diff</title><style>body{{font-family:system-ui,sans-serif;max-width:960px;margin:2rem auto;padding:0 1rem}}pre{{background:#f6f8fa;padding:1rem;border-radius:6px;overflow:auto}}</style></head><body><h1>Dana Diff</h1><pre>{}</pre></body></html>\n",
                html_escape(&md)
            )
        }
        DiffFormat::Json => {
            let mut fields = vec![
                (
                    "left".to_string(),
                    JsonValue::Str(report.left_label.clone()),
                ),
                (
                    "right".to_string(),
                    JsonValue::Str(report.right_label.clone()),
                ),
                (
                    "left_rows".to_string(),
                    JsonValue::Number(report.left_rows.to_string()),
                ),
                (
                    "right_rows".to_string(),
                    JsonValue::Number(report.right_rows.to_string()),
                ),
                (
                    "schema_changes".to_string(),
                    JsonValue::Array(
                        report
                            .schema_changes
                            .iter()
                            .map(|sc| {
                                JsonValue::Object(vec![
                                    ("column".to_string(), JsonValue::Str(sc.column.clone())),
                                    ("kind".to_string(), JsonValue::Str(sc.kind.clone())),
                                    ("left".to_string(), JsonValue::Str(sc.left.clone())),
                                    ("right".to_string(), JsonValue::Str(sc.right.clone())),
                                ])
                            })
                            .collect(),
                    ),
                ),
                (
                    "drift".to_string(),
                    JsonValue::Array(
                        report
                            .drift
                            .iter()
                            .map(|d| {
                                JsonValue::Object(vec![
                                    ("column".to_string(), JsonValue::Str(d.column.clone())),
                                    (
                                        "ks".to_string(),
                                        JsonValue::Number(format!("{:.6}", d.ks_stat)),
                                    ),
                                    (
                                        "psi".to_string(),
                                        JsonValue::Number(format!("{:.6}", d.psi)),
                                    ),
                                    (
                                        "left_mean".to_string(),
                                        JsonValue::Number(format!("{:.6}", d.left_mean)),
                                    ),
                                    (
                                        "right_mean".to_string(),
                                        JsonValue::Number(format!("{:.6}", d.right_mean)),
                                    ),
                                ])
                            })
                            .collect(),
                    ),
                ),
                (
                    "privacy_regressions".to_string(),
                    JsonValue::Array(
                        report
                            .privacy_regressions
                            .iter()
                            .map(|r| JsonValue::Str(r.clone()))
                            .collect(),
                    ),
                ),
            ];
            if report.drift_sampled {
                fields.push(("drift_sampled".to_string(), JsonValue::Bool(true)));
            }
            let obj = JsonValue::Object(fields);
            format!("{}\n", to_json_compact(&obj))
        }
    }
}

/// Render a [`ScriptPrivacyDiff`] in terminal, Markdown, HTML, or JSON format.
#[must_use]
pub fn render_script_privacy_diff(report: &ScriptPrivacyDiff, fmt: DiffFormat) -> String {
    match fmt {
        DiffFormat::Json => {
            let obj = JsonValue::Object(vec![
                (
                    "script".to_string(),
                    JsonValue::Str(report.script_path.clone()),
                ),
                ("rev1".to_string(), JsonValue::Str(report.rev1.clone())),
                ("rev2".to_string(), JsonValue::Str(report.rev2.clone())),
                (
                    "regressions".to_string(),
                    JsonValue::Array(
                        report
                            .regressions
                            .iter()
                            .map(|r| JsonValue::Str(r.clone()))
                            .collect(),
                    ),
                ),
                (
                    "notes".to_string(),
                    JsonValue::Array(
                        report
                            .notes
                            .iter()
                            .map(|n| JsonValue::Str(n.clone()))
                            .collect(),
                    ),
                ),
            ]);
            format!("{}\n", to_json_compact(&obj))
        }
        DiffFormat::Markdown => {
            let mut out = String::new();
            let _ = writeln!(
                out,
                "## Privacy Diff: `{}` (`{}` → `{}`)\n",
                report.script_path, report.rev1, report.rev2
            );
            if report.regressions.is_empty() {
                out.push_str("- No privacy regressions detected.\n");
            } else {
                for r in &report.regressions {
                    let _ = writeln!(out, "- **Regression:** {r}");
                }
            }
            for n in &report.notes {
                let _ = writeln!(out, "- {n}");
            }
            out
        }
        DiffFormat::Html => {
            let text = render_script_privacy_diff(report, DiffFormat::Terminal);
            format!(
                "<!DOCTYPE html><html><head><meta charset=\"utf-8\"><title>Dana Privacy Diff</title></head><body><pre>{}</pre></body></html>\n",
                html_escape(&text)
            )
        }
        DiffFormat::Terminal => {
            let mut out = String::new();
            let _ = writeln!(
                out,
                "dana diff --git {}..{} -- {}",
                report.rev1, report.rev2, report.script_path
            );
            if report.regressions.is_empty() {
                out.push_str("  no privacy regressions detected\n");
            } else {
                for r in &report.regressions {
                    let _ = writeln!(out, "  ! REGRESSION: {r}");
                }
            }
            for n in &report.notes {
                let _ = writeln!(out, "  + {n}");
            }
            out
        }
    }
}

fn html_escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

struct DriftSample {
    observations: Vec<f64>,
    count: usize,
    sum: f64,
    stride: usize,
    stratum: usize,
    next: usize,
    rng: crate::formats::fake::DeterministicRng,
}

impl DriftSample {
    fn new(rows: usize) -> Self {
        let stride = rows.div_ceil(4096).max(1);
        let mut rng = crate::formats::fake::DeterministicRng::seed_from_u64(17329);
        let next = rng.next_u64() as usize % stride;
        Self {
            observations: Vec::new(),
            count: 0,
            sum: 0.0,
            stride,
            stratum: 0,
            next,
            rng,
        }
    }

    fn update(&mut self, values: Vec<f64>) {
        let end = self.count + values.len();
        while self.next < end {
            self.observations.push(values[self.next - self.count]);
            self.stratum += self.stride;
            self.next = self.stratum + self.rng.next_u64() as usize % self.stride;
        }
        self.count = end;
        self.sum += values.into_iter().sum::<f64>();
    }
}

struct DiffRows {
    receiver: Receiver<Batch>,
    batch: Option<Batch>,
    row: usize,
    key: usize,
    repeats: usize,
    unordered: bool,
}

impl DiffRows {
    fn new(receiver: Receiver<Batch>, key: usize) -> Self {
        let batch = receiver.recv().ok();
        Self {
            receiver,
            batch,
            row: 0,
            key,
            repeats: 0,
            unordered: false,
        }
    }

    fn advance(&mut self) {
        let Some(batch) = self.batch.as_ref() else {
            return;
        };
        let key = &batch.cols[self.key];
        let next = self.row + 1;
        let order = if next < batch.len {
            let order = cmp_col_cells(key, self.row, key, next);
            self.row = next;
            order
        } else {
            let batch = self.receiver.recv().ok();
            let order = batch.as_ref().map_or(Ordering::Less, |b| {
                cmp_col_cells(key, self.row, &b.cols[self.key], 0)
            });
            self.batch = batch;
            self.row = 0;
            order
        };
        self.repeats += usize::from(order == Ordering::Equal);
        self.unordered |= order == Ordering::Greater;
    }
}

fn diff_column_equal(a: &Column, ar: usize, b: &Column, br: usize) -> bool {
    if a.validity.is_none() && b.validity.is_none() {
        match (&a.data, &b.data) {
            (ColumnData::Int(xs), ColumnData::Decimal(ys)) => {
                return i128::from(xs[ar]) * DEC_SCALE == ys[br];
            }
            (ColumnData::Decimal(xs), ColumnData::Int(ys)) => {
                return xs[ar] == i128::from(ys[br]) * DEC_SCALE;
            }
            _ => {}
        }
    }
    eq_col_cells(a, ar, b, br)
        || format_public_cell(&a.get_val(ar)) == format_public_cell(&b.get_val(br))
}

fn merge_diff(
    left: &mut DiffRows,
    right: &mut DiffRows,
    cols: &[(String, usize, usize, TagSet)],
    key_tags: &TagSet,
    key_name: &str,
) -> Result<Option<KeyRowDiff>, String> {
    let display_key = |key: &Column, row| {
        if key_tags.is_empty() {
            format_public_cell(&key.get_val(row))
        } else {
            redact_tags(key_tags)
        }
    };
    let mut changed = Vec::new();
    let mut added = Vec::new();
    let mut inserted = 0;
    let mut deleted = 0;
    let mut updated = 0;
    loop {
        let (lb, rb) = match (&left.batch, &right.batch) {
            (None, None) => break,
            (lb, rb) => (lb.as_ref(), rb.as_ref()),
        };
        let order = match (lb, rb) {
            (Some(l), Some(r)) => {
                cmp_col_cells(&l.cols[left.key], left.row, &r.cols[right.key], right.row)
            }
            (Some(_), None) => Ordering::Less,
            _ => Ordering::Greater,
        };
        match order {
            Ordering::Less => {
                deleted += 1;
                if let Some(l) = lb
                    && changed.len() < SAMPLE_LIMIT
                {
                    changed.push(format!(
                        "- key={}",
                        display_key(&l.cols[left.key], left.row)
                    ));
                }
                left.advance();
            }
            Ordering::Greater => {
                inserted += 1;
                if let Some(r) = rb
                    && added.len() < SAMPLE_LIMIT
                {
                    added.push(format!(
                        "+ key={}",
                        display_key(&r.cols[right.key], right.row)
                    ));
                }
                right.advance();
            }
            Ordering::Equal => {
                if let (Some(l), Some(r)) = (lb, rb) {
                    let mut details = Vec::new();
                    let mut has_change = false;
                    for (name, li, ri, hidden) in cols {
                        let (lc, rc) = (&l.cols[*li], &r.cols[*ri]);
                        if !diff_column_equal(lc, left.row, rc, right.row) {
                            has_change = true;
                            if changed.len() < SAMPLE_LIMIT {
                                let (lv, rv) = if hidden.is_empty() {
                                    (
                                        format_public_cell(&lc.get_val(left.row)),
                                        format_public_cell(&rc.get_val(right.row)),
                                    )
                                } else {
                                    let marker = redact_tags(hidden);
                                    (marker.clone(), marker)
                                };
                                details.push(format!("{name}: {lv} -> {rv}"));
                            } else {
                                break;
                            }
                        }
                    }
                    if has_change {
                        updated += 1;
                        if changed.len() < SAMPLE_LIMIT {
                            changed.push(format!(
                                "~ key={}: {}",
                                display_key(&l.cols[left.key], left.row),
                                details.join(", ")
                            ));
                        }
                    }
                }
                left.advance();
                right.advance();
            }
        }
        if left.unordered || right.unordered {
            return Ok(None);
        }
    }
    let repeats: Vec<_> = [("left", left.repeats), ("right", right.repeats)]
        .into_iter()
        .filter(|(_, n)| *n > 0)
        .map(|(side, n)| format!("{n} row(s) repeat an earlier key in the {side} source"))
        .collect();
    if !repeats.is_empty() {
        return Err(format!(
            "key column \x60{key_name}\x60 is not unique: {}",
            repeats.join(", ")
        ));
    }
    Ok(Some(KeyRowDiff {
        inserted,
        deleted,
        updated,
        sample_changes: changed
            .into_iter()
            .chain(added)
            .take(SAMPLE_LIMIT)
            .collect(),
    }))
}

struct DiffSide<'a> {
    source: &'a LoadedSource,
    rows: usize,
    numeric: &'a [String],
    key: Option<&'a str>,
    sort: bool,
}

impl DiffSide<'_> {
    fn produce(self, sender: SyncSender<Batch>) -> Result<Vec<DriftSample>, String> {
        use crate::core::syntax::SortDir;
        use crate::vm::ops::{OpExecConfig, VmMode};
        use crate::vm::spill::ExternalSorter;

        let mut sketches = self
            .numeric
            .iter()
            .map(|_| DriftSample::new(self.rows))
            .collect::<Vec<_>>();
        let mut sorter = self.key.filter(|_| self.sort).map(|key| {
            let cfg = OpExecConfig {
                batch_size: BATCH_SIZE,
                parallel_threshold_rows: usize::MAX,
                max_threads: Some(1),
                mode: VmMode::ExecSurface,
                pseudonymize_mode: Default::default(),
            };
            ExternalSorter::new(
                self.source.table.cols.clone(),
                &[(key.to_string(), SortDir::Asc)],
                None,
                cfg,
                2 * 1024 * 1024,
            )
        });
        let send = |batch: Batch| {
            sender
                .send(batch)
                .map_err(|_| std::io::Error::other("diff reader closed"))
        };
        let mut rows = 0;
        crate::formats::glob::visit_inferred_csv(self.source, Some(3), |table| {
            rows += table.total_rows();
            for (name, stats) in self.numeric.iter().zip(&mut sketches) {
                stats.update(extract_numeric_col_vm(&table, name)?);
            }
            if let Some(sorter) = &mut sorter {
                sorter.push(table.batches).map_err(|e| e.to_string())?;
            } else if self.key.is_some() {
                table
                    .batches
                    .into_iter()
                    .filter(|batch| !batch.is_empty())
                    .try_for_each(&send)
                    .map_err(|e| e.to_string())?;
            }
            Ok(())
        })?;
        if rows != self.rows {
            return Err("CSV row count changed during diff".to_string());
        }
        if let Some(sorter) = sorter {
            sorter.finish_into(send).map_err(|e| e.to_string())?;
        }
        Ok(sketches)
    }
}

fn stream_diff(
    left: &str,
    right: &str,
    base: &Path,
    key: Option<&str>,
    allowed: &TagSet,
) -> Option<Result<DatasetDiffReport, String>> {
    use crate::formats::glob::{instant_csv_file, large_csv_source, load_csv_preview};
    let opts = InstantLoadOpts::default();
    instant_csv_file(left, base, &opts)?;
    instant_csv_file(right, base, &opts)?;
    if !large_csv_source(left, base) && !large_csv_source(right, base) {
        return None;
    }
    let (l, lrows) = match load_csv_preview(left, base, &opts, 0)? {
        Ok(source) => source,
        Err(e) => return Some(Err(e)),
    };
    let (r, rrows) = match load_csv_preview(right, base, &opts, 0)? {
        Ok(source) => source,
        Err(e) => return Some(Err(e)),
    };
    let keys = key.and_then(|k| Some((k, l.table.find_col_idx(k)?, r.table.find_col_idx(k)?)));
    if let Some((_, li, ri)) = keys
        && (l.table.cols[li].ty != r.table.cols[ri].ty || l.table.cols[li].ty.is_option())
    {
        return None;
    }
    Some((|| {
        let mut report = diff_datasets(&l, &r, None, allowed)?;
        report.left_rows = lrows;
        report.right_rows = rrows;
        report.drift_sampled = true;
        let common: Vec<_> = l
            .table
            .cols
            .iter()
            .enumerate()
            .filter_map(|(li, c)| {
                let ri = r.table.find_col_idx(&c.name)?;
                let hidden = c.tags.union(&r.table.cols[ri].tags).diff(allowed);
                Some((c.name.clone(), li, ri, hidden))
            })
            .collect();
        let numeric = |ty: &ScalarTy| {
            matches!(
                base_of_scalar(ty),
                ScalarTy::Int | ScalarTy::Decimal | ScalarTy::Float | ScalarTy::Duration
            )
        };
        let names: Vec<_> = common
            .iter()
            .filter(|(_, li, ri, hidden)| {
                hidden.is_empty()
                    && numeric(&l.table.cols[*li].ty)
                    && numeric(&r.table.cols[*ri].ty)
            })
            .map(|(name, _, _, _)| name.clone())
            .collect();
        let compared: Vec<_> = common
            .into_iter()
            .filter(|(_, li, _, _)| keys.is_none_or(|(_, k, _)| *li != k))
            .collect();
        for sort in [false, true] {
            let (lr, rr, key_diff) = std::thread::scope(|scope| {
                let (ltx, lrx) = sync_channel(4);
                let (rtx, rrx) = sync_channel(4);
                let lside = DiffSide {
                    source: &l,
                    rows: lrows,
                    numeric: &names,
                    key: keys.map(|(k, _, _)| k),
                    sort,
                };
                let rside = DiffSide {
                    source: &r,
                    rows: rrows,
                    numeric: &names,
                    key: keys.map(|(k, _, _)| k),
                    sort,
                };
                let lh = scope.spawn(move || lside.produce(ltx));
                let rh = scope.spawn(move || rside.produce(rtx));
                let diff = if let Some((k, li, ri)) = keys {
                    let tags = l.table.cols[li]
                        .tags
                        .union(&r.table.cols[ri].tags)
                        .diff(allowed);
                    merge_diff(
                        &mut DiffRows::new(lrx, li),
                        &mut DiffRows::new(rrx, ri),
                        &compared,
                        &tags,
                        k,
                    )
                } else {
                    Ok(None)
                };
                let joined = |result: std::thread::Result<Result<Vec<DriftSample>, String>>| {
                    result
                        .map_err(|_| "CSV diff worker panicked".to_string())
                        .and_then(|value| value)
                };
                (joined(lh.join()), joined(rh.join()), diff)
            });
            report.key_diff = key_diff?;
            if keys.is_some() && report.key_diff.is_none() && !sort {
                continue;
            }
            if keys.is_some() && report.key_diff.is_none() {
                return Err("could not order CSV diff keys".to_string());
            }
            for ((name, a), b) in names.into_iter().zip(lr?).zip(rr?) {
                if a.observations.len() < 2 || b.observations.len() < 2 {
                    continue;
                }
                let xs = &a.observations;
                let ys = &b.observations;
                let min = xs.iter().chain(ys).copied().fold(f64::INFINITY, f64::min);
                let max = xs
                    .iter()
                    .chain(ys)
                    .copied()
                    .fold(f64::NEG_INFINITY, f64::max);
                report.drift.push(ColumnDrift {
                    column: name,
                    ks_stat: two_sample_ks(xs, ys),
                    psi: compute_psi(xs, ys, 10),
                    left_mean: a.sum / a.count as f64,
                    right_mean: b.sum / b.count as f64,
                    left_hist: unicode_hist(xs, min, max),
                    right_hist: unicode_hist(ys, min, max),
                });
            }
            return Ok(report);
        }
        Err("could not scan CSV sources".to_string())
    })())
}
