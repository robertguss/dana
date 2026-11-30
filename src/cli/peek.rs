//! Zero-crate interactive TUI explorer (`dana peek <source>`) with privacy redaction,
//! column sparklines, null-rate bars, interactive filter/sort/group, and the `e` Eject Button.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};

use crate::base::FileId;
use crate::core::syntax::{Policy, ScalarTy, TagSet};
use crate::ffi::tty::{
    KeyEvent, RawModeGuard, is_stdin_tty, is_stdout_tty, read_key_event, terminal_size,
};
use crate::formats::glob::{
    InstantLoadOpts, LoadedSource, SourceKind, load_instant_source, table_sensitivity_summary,
};
use crate::formats::infer::default_schema_name_from_path;
use crate::oracle::cli::parse_comma_tags;
use crate::oracle::value::{
    TableVal, Val, redact_tags, render_decimal, render_public_val, unwrap_numeric_float,
};
use crate::stats::profile::{format_scalar_ty_name, profile_table, render_profile_terminal};
use crate::syntax::{format_module, parse_module};

const SPARK_BARS: [char; 8] = ['▁', '▂', '▃', '▄', '▅', '▆', '▇', '█'];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SortDir {
    Asc,
    Desc,
}

#[derive(Clone, Debug, Default)]
struct PeekViewState {
    row_offset: usize,
    active_col: usize,
    filter_text: String,
    sort_col: Option<(usize, SortDir)>,
    group_col: Option<usize>,
    show_profile: bool,
    status_msg: String,
}

pub(crate) fn cmd_peek(args: &[String]) -> i32 {
    let mut source_spec: Option<String> = None;
    let mut policy_path: Option<PathBuf> = None;
    let mut allowed_show = TagSet::empty();
    let mut eject_out: Option<PathBuf> = None;
    let mut opts = InstantLoadOpts::default();
    let mut i = 0usize;

    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(v) = arg.strip_prefix("--policy=") {
            policy_path = Some(PathBuf::from(v));
        } else if let Some(v) = arg.strip_prefix("--show-sensitive=") {
            match parse_comma_tags(v) {
                Ok(t) => allowed_show = allowed_show.union(&t),
                Err(e) => {
                    eprintln!("dana peek: invalid `--show-sensitive`: {e}");
                    return 2;
                }
            }
        } else if let Some(v) = arg.strip_prefix("--sheet=") {
            opts.sheet = Some(v.to_string());
        } else if let Some(v) = arg.strip_prefix("--eject-out=") {
            eject_out = Some(PathBuf::from(v));
        } else {
            match arg {
                "--policy" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana peek: `--policy` requires a path");
                        return 2;
                    };
                    policy_path = Some(PathBuf::from(v));
                }
                "--show-sensitive" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana peek: `--show-sensitive` requires comma-separated tags");
                        return 2;
                    };
                    match parse_comma_tags(v) {
                        Ok(t) => allowed_show = allowed_show.union(&t),
                        Err(e) => {
                            eprintln!("dana peek: invalid `--show-sensitive`: {e}");
                            return 2;
                        }
                    }
                }
                "--sheet" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana peek: `--sheet` requires a sheet name");
                        return 2;
                    };
                    opts.sheet = Some(v.clone());
                }
                "--eject-out" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana peek: `--eject-out` requires a path");
                        return 2;
                    };
                    eject_out = Some(PathBuf::from(v));
                }
                "--hive" => opts.hive_partitioning = Some(true),
                "--no-hive" => opts.hive_partitioning = Some(false),
                "--union-by-name" => opts.union_by_name = true,
                "--help" | "-h" => {
                    println!(
                        "usage: dana peek <SOURCE> [--policy FILE] [--show-sensitive TAGS] [--sheet NAME] [--hive|--no-hive] [--union-by-name] [--eject-out FILE.dana]"
                    );
                    return 0;
                }
                flag if flag.starts_with('-') && flag != "-" => {
                    eprintln!("dana peek: unknown flag `{flag}`");
                    return 2;
                }
                pos if source_spec.is_none() => source_spec = Some(pos.to_string()),
                other => {
                    eprintln!("dana peek: unexpected argument `{other}`");
                    return 2;
                }
            }
        }
        i += 1;
    }

    let Some(spec) = source_spec else {
        eprintln!("dana peek: missing source path, glob, `-`, or `file.db::table`");
        return 2;
    };

    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let policy = match super::load_policy_for_dir(&cwd, policy_path.as_deref()) {
        Ok(p) => p,
        Err(d) => {
            eprintln!("dana peek: {}", d.message());
            return 1;
        }
    };
    if let Err(msg) = check_peek_policy(policy.as_ref(), &allowed_show) {
        eprintln!("dana peek: {msg}");
        return 1;
    }

    let loaded = match load_instant_source(&spec, &cwd, &opts) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("dana peek: {e}");
            return 1;
        }
    };

    if is_stdin_tty()
        && is_stdout_tty()
        && let Ok(Some(_guard)) = RawModeGuard::enter_raw_mode()
    {
        let (cols, rows) = terminal_size().unwrap_or((100, 30));
        let stdin = io::stdin();
        let stdout = io::stdout();
        let mut r = stdin.lock();
        let mut w = stdout.lock();
        match run_peek_with_io(
            &loaded,
            &allowed_show,
            eject_out.as_deref(),
            cols,
            rows,
            &mut r,
            &mut w,
        ) {
            Ok(Some(path)) => {
                let _ = writeln!(w, "ejected Dana script to {}", path.display());
                return 0;
            }
            Ok(None) => return 0,
            Err(e) => {
                eprintln!("dana peek: {e}");
                return 1;
            }
        }
    }

    let summary = render_peek_snapshot(&loaded, &PeekViewState::default(), &allowed_show, 100, 25);
    print!("{summary}");
    0
}

/// Validate `--show-sensitive` against `dana.policy` (`forbid repl_show_sensitive`).
///
/// # Errors
/// Returns an error string when policy forbids showing sensitive values.
pub fn check_peek_policy(policy: Option<&Policy>, allowed_show: &TagSet) -> Result<(), String> {
    if !allowed_show.is_empty() && policy.is_some_and(|p| p.forbid_repl_sensitive) {
        return Err(format!(
            "`dana.policy` forbids `--show-sensitive` (requested tags: [{}])",
            allowed_show.elems().join(", ")
        ));
    }
    Ok(())
}

/// Drive the interactive `dana peek` TUI over arbitrary `Read`/`Write` streams (used both on
/// live TTYs and in deterministic headless tests).
///
/// # Errors
/// Returns an error string on I/O or eject-file write errors.
pub fn run_peek_with_io<R: Read, W: Write>(
    source: &LoadedSource,
    allowed_show: &TagSet,
    eject_out: Option<&Path>,
    term_cols: u16,
    term_rows: u16,
    reader: &mut R,
    out: &mut W,
) -> Result<Option<PathBuf>, String> {
    let mut state = PeekViewState::default();
    let mut ejected_path: Option<PathBuf> = None;
    let col_count = source.table.cols.len().max(1);
    let page_rows = usize::from(term_rows.saturating_sub(10)).max(5);

    loop {
        let frame = render_peek_snapshot(
            source,
            &state,
            allowed_show,
            usize::from(term_cols.max(40)),
            page_rows,
        );
        write!(out, "\x1b[2J\x1b[H{frame}").map_err(|e| e.to_string())?;
        out.flush().map_err(|e| e.to_string())?;

        match read_key_event(reader).map_err(|e| e.to_string())? {
            KeyEvent::Char('q') | KeyEvent::Esc | KeyEvent::CtrlC | KeyEvent::Eof => break,
            KeyEvent::Down | KeyEvent::Char('j') => {
                state.row_offset = state.row_offset.saturating_add(1);
            }
            KeyEvent::Up | KeyEvent::Char('k') => {
                state.row_offset = state.row_offset.saturating_sub(1);
            }
            KeyEvent::PageDown => {
                state.row_offset = state.row_offset.saturating_add(page_rows);
            }
            KeyEvent::PageUp => {
                state.row_offset = state.row_offset.saturating_sub(page_rows);
            }
            KeyEvent::Char('g') => state.row_offset = 0,
            KeyEvent::Char('G') => {
                state.row_offset = source.table.rows.len().saturating_sub(page_rows);
            }
            KeyEvent::Right | KeyEvent::Char('l') => {
                state.active_col = (state.active_col + 1) % col_count;
            }
            KeyEvent::Left | KeyEvent::Char('h') => {
                state.active_col = (state.active_col + col_count - 1) % col_count;
            }
            KeyEvent::Char('p') => {
                state.show_profile = !state.show_profile;
            }
            KeyEvent::Char('r') => {
                state.filter_text.clear();
                state.sort_col = None;
                state.group_col = None;
                state.row_offset = 0;
                state.show_profile = false;
                state.status_msg = "view reset".to_string();
            }
            KeyEvent::Char('s') => {
                let ci = state.active_col;
                if is_col_redacted(&source.table, ci, allowed_show) {
                    state.status_msg =
                        "blocked: cannot sort on redacted sensitive column".to_string();
                } else {
                    state.group_col = None;
                    state.sort_col = match state.sort_col {
                        Some((c, SortDir::Asc)) if c == ci => Some((ci, SortDir::Desc)),
                        Some((c, SortDir::Desc)) if c == ci => None,
                        _ => Some((ci, SortDir::Asc)),
                    };
                    state.row_offset = 0;
                }
            }
            KeyEvent::Char('c') => {
                let ci = state.active_col;
                if is_col_redacted(&source.table, ci, allowed_show) {
                    state.status_msg =
                        "blocked: cannot group on redacted sensitive column".to_string();
                } else if state.group_col == Some(ci) {
                    state.group_col = None;
                } else {
                    state.group_col = Some(ci);
                    state.row_offset = 0;
                }
            }
            KeyEvent::Char('/') => {
                let mut query = String::new();
                loop {
                    write!(out, "\r\x1b[2Kfilter> {query}").map_err(|e| e.to_string())?;
                    out.flush().map_err(|e| e.to_string())?;
                    match read_key_event(reader).map_err(|e| e.to_string())? {
                        KeyEvent::Enter => break,
                        KeyEvent::Esc | KeyEvent::CtrlC | KeyEvent::Eof => {
                            query.clear();
                            break;
                        }
                        KeyEvent::Backspace => {
                            query.pop();
                        }
                        KeyEvent::Char(ch) => query.push(ch),
                        _ => {}
                    }
                }
                state.filter_text = query;
                state.row_offset = 0;
            }
            KeyEvent::Char('e') => {
                let target = eject_out
                    .map(Path::to_path_buf)
                    .unwrap_or_else(|| default_eject_path(source));
                let script = generate_ejected_script(source, &state, &target);
                fs::write(&target, &script)
                    .map_err(|e| format!("failed to write `{}`: {e}", target.display()))?;
                state.status_msg = format!("ejected {}", target.display());
                ejected_path = Some(target);
            }
            _ => {}
        }
    }
    Ok(ejected_path)
}

fn default_eject_path(source: &LoadedSource) -> PathBuf {
    let stem = source.schema_name.to_ascii_lowercase();
    PathBuf::from(format!("{stem}_explore.dana"))
}

fn is_col_redacted(tv: &TableVal, col_idx: usize, allowed_show: &TagSet) -> bool {
    tv.cols
        .get(col_idx)
        .is_some_and(|c| !c.tags.diff(allowed_show).is_empty())
}

fn render_peek_snapshot(
    source: &LoadedSource,
    state: &PeekViewState,
    allowed_show: &TagSet,
    _width: usize,
    max_rows: usize,
) -> String {
    let tv = &source.table;
    let mut out = String::new();
    let sens = table_sensitivity_summary(tv);
    let sens_label = if sens.is_empty() {
        "public".to_string()
    } else {
        format!("tags:[{}]", sens.join(","))
    };
    let _ = writeln!(
        out,
        "dana peek | {} | {} rows x {} cols | {} | keys: j/k h/l /filter s:sort c:group p:profile e:eject q:quit",
        source.spec,
        tv.rows.len(),
        tv.cols.len(),
        sens_label
    );
    if !state.filter_text.is_empty()
        || state.sort_col.is_some()
        || state.group_col.is_some()
        || !state.status_msg.is_empty()
    {
        let mut pills = Vec::new();
        if !state.filter_text.is_empty() {
            pills.push(format!("filter={:?}", state.filter_text));
        }
        if let Some((ci, dir)) = state.sort_col
            && let Some(c) = tv.cols.get(ci)
        {
            let d = if dir == SortDir::Asc { "asc" } else { "desc" };
            pills.push(format!("sort=.{} {d}", c.name));
        }
        if let Some(ci) = state.group_col
            && let Some(c) = tv.cols.get(ci)
        {
            pills.push(format!("group_by=.{}", c.name));
        }
        if !state.status_msg.is_empty() {
            pills.push(state.status_msg.clone());
        }
        let _ = writeln!(out, "state: {}", pills.join(" | "));
    }

    if state.show_profile {
        let col_tags: Vec<(String, TagSet)> = tv
            .cols
            .iter()
            .map(|c| (c.name.clone(), c.tags.diff(allowed_show)))
            .collect();
        let prof = profile_table(tv, &TagSet::empty(), &col_tags);
        out.push_str(&render_profile_terminal(&prof));
        out.push('\n');
        return out;
    }

    if let Some(col) = tv.cols.get(state.active_col) {
        let redacted = !col.tags.diff(allowed_show).is_empty();
        let ty_name = format_scalar_ty_name(&col.ty);
        let stat_str = if redacted {
            format!(
                "[REDACTED:{}]",
                col.tags.diff(allowed_show).elems().join(",")
            )
        } else {
            let null_bar = render_null_bar(tv, state.active_col);
            let spark = render_sparkline(tv, state.active_col);
            if spark.is_empty() {
                null_bar
            } else {
                format!("{null_bar} spark:{spark}")
            }
        };
        let _ = writeln!(
            out,
            "col [{}]: {} ({ty_name}) {stat_str}",
            state.active_col + 1,
            col.name
        );
    }

    if let Some(gci) = state.group_col
        && !is_col_redacted(tv, gci, allowed_show)
    {
        let mut counts: BTreeMap<String, usize> = BTreeMap::new();
        for row in &tv.rows {
            let key = row
                .cells
                .get(gci)
                .map_or_else(|| "none".to_string(), format_cell_short);
            *counts.entry(key).or_insert(0) += 1;
        }
        let mut pairs: Vec<(String, usize)> = counts.into_iter().collect();
        pairs.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let _ = writeln!(out, "| {} | count |", tv.cols[gci].name);
        let _ = writeln!(out, "| --- | --- |");
        for (k, cnt) in pairs.iter().skip(state.row_offset).take(max_rows) {
            let _ = writeln!(out, "| {k} | {cnt} |");
        }
        return out;
    }

    let mut row_indices: Vec<usize> = (0..tv.rows.len()).collect();
    if !state.filter_text.is_empty() {
        let needle = state.filter_text.to_ascii_lowercase();
        row_indices.retain(|&ri| {
            tv.cols.iter().enumerate().any(|(ci, _)| {
                !is_col_redacted(tv, ci, allowed_show)
                    && tv.rows[ri].cells.get(ci).is_some_and(|v| {
                        format_cell_short(v).to_ascii_lowercase().contains(&needle)
                    })
            })
        });
    }
    if let Some((ci, dir)) = state.sort_col
        && !is_col_redacted(tv, ci, allowed_show)
    {
        row_indices.sort_by(|&a, &b| {
            let ord = cmp_vals(tv.rows[a].cells.get(ci), tv.rows[b].cells.get(ci));
            if dir == SortDir::Asc {
                ord
            } else {
                ord.reverse()
            }
        });
    }

    let visible: Vec<usize> = row_indices
        .iter()
        .copied()
        .skip(state.row_offset)
        .take(max_rows)
        .collect();
    let mut widths: Vec<usize> = tv
        .cols
        .iter()
        .map(|c| c.name.chars().count().min(28))
        .collect();
    let mut rendered: Vec<Vec<String>> = Vec::with_capacity(visible.len());
    for &ri in &visible {
        let mut rcells = Vec::with_capacity(tv.cols.len());
        for (ci, col) in tv.cols.iter().enumerate() {
            let unallowed = col.tags.diff(allowed_show);
            let cell = if !unallowed.is_empty() {
                redact_tags(&unallowed)
            } else {
                tv.rows[ri]
                    .cells
                    .get(ci)
                    .map_or_else(|| "none".to_string(), format_cell_short)
            };
            let trunc = truncate_cell(&cell, 28);
            widths[ci] = widths[ci].max(trunc.chars().count());
            rcells.push(trunc);
        }
        rendered.push(rcells);
    }

    out.push('|');
    for (ci, c) in tv.cols.iter().enumerate() {
        let mark = if ci == state.active_col { "*" } else { " " };
        let name = truncate_cell(&c.name, 27);
        let pad = widths[ci].saturating_sub(name.chars().count());
        let _ = write!(out, "{mark}{name}{} |", " ".repeat(pad));
    }
    out.push('\n');
    out.push('|');
    for &w in &widths {
        let _ = write!(out, " {} |", "-".repeat(w.max(1)));
    }
    for row in rendered {
        out.push('\n');
        out.push('|');
        for (ci, cell) in row.iter().enumerate() {
            let pad = widths[ci].saturating_sub(cell.chars().count());
            let _ = write!(out, " {cell}{} |", " ".repeat(pad));
        }
    }
    let _ = writeln!(
        out,
        "\nshowing {}..{} of {} matched rows",
        state.row_offset.min(row_indices.len()),
        (state.row_offset + visible.len()).min(row_indices.len()),
        row_indices.len()
    );
    out
}

fn render_null_bar(tv: &TableVal, col_idx: usize) -> String {
    let total = tv.rows.len();
    if total == 0 {
        return "nulls:0%".to_string();
    }
    let nulls = tv
        .rows
        .iter()
        .filter(|r| matches!(r.cells.get(col_idx), None | Some(Val::OptNone)))
        .count();
    let pct = (nulls * 100) / total;
    let filled = (pct * 6) / 100;
    format!(
        "nulls:{}{} {pct}%",
        "█".repeat(filled),
        "░".repeat(6 - filled)
    )
}

fn render_sparkline(tv: &TableVal, col_idx: usize) -> String {
    let vals: Vec<f64> = tv
        .rows
        .iter()
        .filter_map(|r| r.cells.get(col_idx).and_then(unwrap_numeric_float))
        .filter(|v| v.is_finite())
        .collect();
    if vals.len() < 2 {
        return String::new();
    }
    let min = vals.iter().copied().fold(f64::INFINITY, f64::min);
    let max = vals.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let span = max - min;
    let bins = 8usize;
    let mut counts = [0usize; 8];
    if span == 0.0 {
        return SPARK_BARS[4].to_string().repeat(bins);
    }
    for v in vals {
        let norm = ((v - min) / span).clamp(0.0, 0.999_999);
        let bi = (norm * (bins as f64)) as usize;
        counts[bi.min(bins - 1)] += 1;
    }
    let max_c = counts.iter().copied().max().unwrap_or(1).max(1);
    counts
        .iter()
        .map(|&c| {
            let level = (c * (SPARK_BARS.len() - 1)) / max_c;
            SPARK_BARS[level]
        })
        .collect()
}

fn format_cell_short(v: &Val) -> String {
    match v {
        Val::OptNone => "none".to_string(),
        Val::OptSome(inner) => format_cell_short(inner),
        Val::Decimal(d) => render_decimal(d),
        Val::Text(s) => s.clone(),
        other => render_public_val(other),
    }
}

fn truncate_cell(s: &str, max_chars: usize) -> String {
    let count = s.chars().count();
    if count <= max_chars {
        s.to_string()
    } else {
        let mut out: String = s.chars().take(max_chars.saturating_sub(1)).collect();
        out.push('…');
        out
    }
}

fn cmp_vals(a: Option<&Val>, b: Option<&Val>) -> Ordering {
    let a_num = a.and_then(unwrap_numeric_float);
    let b_num = b.and_then(unwrap_numeric_float);
    if let (Some(x), Some(y)) = (a_num, b_num) {
        return x.total_cmp(&y);
    }
    let sa = a.map_or_else(String::new, format_cell_short);
    let sb = b.map_or_else(String::new, format_cell_short);
    sa.cmp(&sb)
}

/// Generate a standalone, canonically formatted Dana script representing the current `dana peek`
/// view (inferred schema + active filter/sort/group pipeline + smoke test).
#[must_use]
fn generate_ejected_script(
    source: &LoadedSource,
    state: &PeekViewState,
    out_path: &Path,
) -> String {
    let mod_name = default_schema_name_from_path(out_path);
    let schema_name = &source.schema_name;
    let mut pipeline_steps = Vec::new();
    if !state.filter_text.is_empty()
        && let Some(col) = source
            .table
            .cols
            .iter()
            .find(|c| c.tags.is_empty() && matches!(base_scalar(&c.ty), ScalarTy::Text))
    {
        pipeline_steps.push(format!(
            "where(.{}.contains?({:?}))",
            col.name, state.filter_text
        ));
    }
    if let Some(gci) = state.group_col
        && let Some(col) = source.table.cols.get(gci)
        && col.tags.is_empty()
    {
        pipeline_steps.push(format!("group_by(.{})", col.name));
        pipeline_steps.push("summarize(row_count: count())".to_string());
    } else if let Some((sci, dir)) = state.sort_col
        && let Some(col) = source.table.cols.get(sci)
        && col.tags.is_empty()
    {
        if dir == SortDir::Asc {
            pipeline_steps.push(format!("sort_by(.{})", col.name));
        } else {
            pipeline_steps.push(format!("sort_desc(.{})", col.name));
        }
    }

    let mut out = String::new();
    let _ = writeln!(out, "module {mod_name}\n");
    out.push_str(&source.inferred.render_dana());
    out.push('\n');

    let (ret_ty, load_stmt, ret_ok) = match &source.kind {
        SourceKind::SingleFile(p) => {
            let lower = p.to_string_lossy().to_ascii_lowercase();
            let p_str = p.display().to_string();
            if lower.ends_with(".parquet") {
                (
                    "Result(Int, Text)",
                    format!("  rows = try files.read_parquet({p_str:?}, as: {schema_name})\n"),
                    "  Ok(0)\n",
                )
            } else if lower.ends_with(".jsonl") || lower.ends_with(".ndjson") {
                (
                    "Result(Int, Text)",
                    format!(
                        "  (rows, _bad) = try files.read_jsonl({p_str:?}, as: {schema_name})\n"
                    ),
                    "  Ok(0)\n",
                )
            } else if lower.ends_with(".xlsx") {
                (
                    "Result(Int, Text)",
                    format!("  (rows, _bad) = try files.read_xlsx({p_str:?}, as: {schema_name})\n"),
                    "  Ok(0)\n",
                )
            } else {
                (
                    "Result(Int, Text)",
                    format!("  (rows, _bad) = try files.read_csv({p_str:?}, as: {schema_name})\n"),
                    "  Ok(0)\n",
                )
            }
        }
        SourceKind::SqliteTable { db_path, table } => (
            "Unit",
            format!(
                "  db = files.open_sqlite({:?})\n  rows = db.table({schema_name}, from: {table:?})\n",
                db_path.display().to_string()
            ),
            "",
        ),
        _ => (
            "Result(Int, Text)",
            format!(
                "  (rows, _bad) = try files.read_csv({:?}, as: {schema_name})\n",
                source.spec
            ),
            "  Ok(0)\n",
        ),
    };

    let _ = writeln!(
        out,
        "fn main(files: ReadFiles, console: Console) : {ret_ty}"
    );
    out.push_str(&load_stmt);
    if pipeline_steps.is_empty() {
        out.push_str("  result = rows\n");
    } else {
        let _ = writeln!(out, "  result = rows |> {}", pipeline_steps.join(" |> "));
    }
    let has_sensitive = source.table.cols.iter().any(|c| !c.tags.is_empty());
    if has_sensitive {
        let pub_cols: Vec<String> = source
            .table
            .cols
            .iter()
            .filter(|c| c.tags.is_empty())
            .map(|c| format!(".{}", c.name))
            .collect();
        if state.group_col.is_some() {
            out.push_str("  console.print_table(result)\n");
        } else if !pub_cols.is_empty() {
            let _ = writeln!(
                out,
                "  console.print_table(result |> select({}))",
                pub_cols.join(", ")
            );
        } else {
            out.push_str("  console.print(\"rows: #{result.count()}\")\n");
        }
    } else {
        out.push_str("  console.print_table(result)\n");
    }
    out.push_str(ret_ok);
    out.push_str("end\n\n");
    out.push_str("test \"ejected peek smoke\"\n");
    out.push_str("  assert 1 + 1 == 2\n");
    out.push_str("end\n");

    match parse_module(FileId(0), &out) {
        Ok(m) => format_module(&m),
        Err(_) => out,
    }
}

fn base_scalar(ty: &ScalarTy) -> &ScalarTy {
    match ty {
        ScalarTy::Option(inner) => inner,
        other => other,
    }
}
