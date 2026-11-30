//! Privacy-aware dataset & script regression diff (`dana diff`).
//!
//! Supports schema diffs, `--key` row-level insert/update/delete diffs (sensitive cells redacted),
//! KS/PSI/histogram statistical drift (Shared Contract #3 with `driftkeel`), `--git REV1 REV2`
//! privacy-regression diffing on `.dana` scripts, and terminal / Markdown / HTML / JSON output.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::base::SourceMap;
use crate::check::{check_resolved_with_lock, resolve_module_in_dir};
use crate::core::syntax::{Policy, TagSet};
use crate::formats::glob::{InstantLoadOpts, LoadedSource, load_instant_source};
use crate::formats::json::{JsonValue, to_json_compact};
use crate::oracle::cli::parse_comma_tags;
use crate::oracle::value::{
    TableVal, Val, redact_tags, render_decimal, render_public_val, unwrap_numeric_float,
};
use crate::stats::profile::format_scalar_ty_name;
use crate::syntax::{
    CallArg, Expr, ExprKind, FnStmt, Module, Stmt, StmtKind, TopItem, TypeArg, TypeKind,
    parse_module,
};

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
        let left = match load_instant_source(&positionals[0], &cwd, &opts) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("dana diff: left source: {e}");
                return 1;
            }
        };
        let right = match load_instant_source(&positionals[1], &cwd, &opts) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("dana diff: right source: {e}");
                return 1;
            }
        };
        let report = diff_datasets(&left, &right, key_col.as_deref(), &allowed_show);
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
#[must_use]
pub fn diff_datasets(
    left: &LoadedSource,
    right: &LoadedSource,
    key_col: Option<&str>,
    allowed_show: &TagSet,
) -> DatasetDiffReport {
    let ltv = &left.table;
    let rtv = &right.table;

    let mut schema_changes = Vec::new();
    let mut privacy_regressions = Vec::new();
    let lmap: HashMap<&str, usize> = ltv
        .cols
        .iter()
        .enumerate()
        .map(|(i, c)| (c.name.as_str(), i))
        .collect();
    let rmap: HashMap<&str, usize> = rtv
        .cols
        .iter()
        .enumerate()
        .map(|(i, c)| (c.name.as_str(), i))
        .collect();

    for lc in &ltv.cols {
        if let Some(&ri) = rmap.get(lc.name.as_str()) {
            let rc = &rtv.cols[ri];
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
    for rc in &rtv.cols {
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

    let key_diff = key_col.and_then(|k| compute_key_diff(ltv, rtv, k, allowed_show));

    let mut drift = Vec::new();
    for (li, lc) in ltv.cols.iter().enumerate() {
        let Some(&ri) = rmap.get(lc.name.as_str()) else {
            continue;
        };
        let rc = &rtv.cols[ri];
        if !lc.tags.diff(allowed_show).is_empty() || !rc.tags.diff(allowed_show).is_empty() {
            continue;
        }
        let lvals: Vec<f64> = ltv
            .rows
            .iter()
            .filter_map(|r| r.cells.get(li).and_then(unwrap_numeric_float))
            .filter(|v| v.is_finite())
            .collect();
        let rvals: Vec<f64> = rtv
            .rows
            .iter()
            .filter_map(|r| r.cells.get(ri).and_then(unwrap_numeric_float))
            .filter(|v| v.is_finite())
            .collect();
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

    DatasetDiffReport {
        left_label: left.spec.clone(),
        right_label: right.spec.clone(),
        left_rows: ltv.rows.len(),
        right_rows: rtv.rows.len(),
        schema_changes,
        key_diff,
        drift,
        privacy_regressions,
    }
}

fn compute_key_diff(
    ltv: &TableVal,
    rtv: &TableVal,
    key_name: &str,
    allowed_show: &TagSet,
) -> Option<KeyRowDiff> {
    let lki = ltv.cols.iter().position(|c| c.name == key_name)?;
    let rki = rtv.cols.iter().position(|c| c.name == key_name)?;
    let key_redacted = !ltv.cols[lki].tags.diff(allowed_show).is_empty()
        || !rtv.cols[rki].tags.diff(allowed_show).is_empty();

    let mut lrows: BTreeMap<String, usize> = BTreeMap::new();
    for (ri, r) in ltv.rows.iter().enumerate() {
        let k = cell_plain(r.cells.get(lki));
        lrows.insert(k, ri);
    }
    let mut rrows: BTreeMap<String, usize> = BTreeMap::new();
    for (ri, r) in rtv.rows.iter().enumerate() {
        let k = cell_plain(r.cells.get(rki));
        rrows.insert(k, ri);
    }

    let common_cols: Vec<(String, usize, usize, TagSet)> = ltv
        .cols
        .iter()
        .enumerate()
        .filter_map(|(li, lc)| {
            let ri = rtv.cols.iter().position(|rc| rc.name == lc.name)?;
            Some((lc.name.clone(), li, ri, lc.tags.union(&rtv.cols[ri].tags)))
        })
        .collect();

    let mut inserted = 0usize;
    let mut deleted = 0usize;
    let mut updated = 0usize;
    let mut sample_changes = Vec::new();

    for (k, &li) in &lrows {
        let display_k = if key_redacted {
            redact_tags(
                &ltv.cols[lki]
                    .tags
                    .union(&rtv.cols[rki].tags)
                    .diff(allowed_show),
            )
        } else {
            k.clone()
        };
        if let Some(&ri) = rrows.get(k) {
            let mut diffs = Vec::new();
            for (cname, lci, rci, tags) in &common_cols {
                let lv = cell_plain(ltv.rows[li].cells.get(*lci));
                let rv = cell_plain(rtv.rows[ri].cells.get(*rci));
                if lv != rv {
                    let unallowed = tags.diff(allowed_show);
                    if unallowed.is_empty() {
                        diffs.push(format!("{cname}: {lv} -> {rv}"));
                    } else {
                        let m = redact_tags(&unallowed);
                        diffs.push(format!("{cname}: {m} -> {m}"));
                    }
                }
            }
            if !diffs.is_empty() {
                updated += 1;
                if sample_changes.len() < 15 {
                    sample_changes.push(format!("~ key={display_k}: {}", diffs.join(", ")));
                }
            }
        } else {
            deleted += 1;
            if sample_changes.len() < 15 {
                sample_changes.push(format!("- key={display_k}"));
            }
        }
    }
    for k in rrows.keys() {
        if !lrows.contains_key(k) {
            inserted += 1;
            if sample_changes.len() < 15 {
                let display_k = if key_redacted {
                    redact_tags(
                        &ltv.cols[lki]
                            .tags
                            .union(&rtv.cols[rki].tags)
                            .diff(allowed_show),
                    )
                } else {
                    k.clone()
                };
                sample_changes.push(format!("+ key={display_k}"));
            }
        }
    }

    Some(KeyRowDiff {
        inserted,
        deleted,
        updated,
        sample_changes,
    })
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
        if a[i] <= b[j] {
            let v = a[i];
            while i < a.len() && a[i] == v {
                i += 1;
            }
        } else {
            let v = b[j];
            while j < b.len() && b[j] == v {
                j += 1;
            }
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

fn cell_plain(v: Option<&Val>) -> String {
    match v {
        None | Some(Val::OptNone) => "none".to_string(),
        Some(Val::OptSome(inner)) => cell_plain(Some(inner)),
        Some(Val::Decimal(d)) => render_decimal(d),
        Some(Val::Text(s)) => s.clone(),
        Some(other) => render_public_val(other),
    }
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
                out.push_str("Statistical drift:\n");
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
            let obj = JsonValue::Object(vec![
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
            ]);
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
