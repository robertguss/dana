//! Zero-crate interactive TUI explorer (`dana peek <source>`) with privacy redaction,
//! column sparklines, null-rate bars, interactive filter/sort/group, and the `e` Eject Button.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};

use crate::cli::graduate::{GraduateSource, graduate_pipeline};
use crate::core::syntax::{ColSpec, Policy, ScalarTy, TagSet};
use crate::ffi::tty::{
    KeyEvent, RawModeGuard, is_stdin_tty, is_stdout_tty, read_key_event, terminal_size,
};
use crate::formats::glob::{
    InstantLoadOpts, LoadedSource, load_instant_source, table_sensitivity_summary,
};
use crate::formats::infer::dana_string_literal;
use crate::oracle::cli::parse_comma_tags;
use crate::oracle::value::{Val, redact_tags};
use crate::repl::format_public_cell;
use crate::stats::extract_numeric_col_vm;
use crate::stats::profile::{format_scalar_ty_name, profile_vm_table, render_profile_terminal};
use crate::vm::batch::Column;
use crate::vm::instant::ROWS;
use crate::vm::key::cmp_col_cells;
use crate::vm::ops::VmTable;

const SPARK_BARS: [char; 8] = ['▁', '▂', '▃', '▄', '▅', '▆', '▇', '█'];

type RowPos = (u32, u16);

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

    if !(is_stdin_tty() && is_stdout_tty())
        && let Some(preview) = crate::formats::glob::load_csv_preview(&spec, &cwd, &opts, 2048)
    {
        return match preview {
            Ok((source, total_rows)) => {
                let rendered = render_peek_snapshot(
                    &source,
                    &PeekViewState::default(),
                    &allowed_show,
                    total_rows,
                    25,
                );
                print!("{rendered}");
                0
            }
            Err(e) => {
                eprintln!("dana peek: {e}");
                1
            }
        };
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

    let summary = render_peek_snapshot(
        &loaded,
        &PeekViewState::default(),
        &allowed_show,
        loaded.table.total_rows(),
        25,
    );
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
    _term_cols: u16,
    term_rows: u16,
    reader: &mut R,
    out: &mut W,
) -> Result<Option<PathBuf>, String> {
    let mut state = PeekViewState::default();
    let mut ejected_path: Option<PathBuf> = None;
    let cols = &source.table.cols;
    let col_count = cols.len().max(1);
    let page_rows = usize::from(term_rows.saturating_sub(10)).max(5);

    loop {
        let frame = render_peek_snapshot(
            source,
            &state,
            allowed_show,
            source.table.total_rows(),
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
                state.row_offset = source.table.total_rows().saturating_sub(page_rows);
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
                if is_col_redacted(cols, ci, allowed_show) {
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
                if is_col_redacted(cols, ci, allowed_show) {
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
                let script = GraduateSource::from_loaded(ROWS, source, None).and_then(|src| {
                    graduate_pipeline(
                        &target,
                        vec![src],
                        &view_pipeline(source, &state),
                        Path::new("."),
                        None,
                    )
                });
                match script {
                    Ok(script) => {
                        fs::write(&target, &script)
                            .map_err(|e| format!("failed to write `{}`: {e}", target.display()))?;
                        state.status_msg = format!("ejected {}", target.display());
                        ejected_path = Some(target);
                    }
                    Err(e) => state.status_msg = format!("eject blocked: {e}"),
                }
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

fn is_col_redacted(cols: &[ColSpec], col_idx: usize, allowed_show: &TagSet) -> bool {
    cols.get(col_idx)
        .is_some_and(|c| !c.tags.diff(allowed_show).is_empty())
}

fn row_positions(table: &VmTable) -> Vec<RowPos> {
    let mut out = Vec::with_capacity(table.total_rows());
    for (bi, b) in table.batches.iter().enumerate() {
        for &r in &b.active_indices() {
            out.push((bi as u32, r));
        }
    }
    out
}

fn col_at(table: &VmTable, pos: RowPos, col_idx: usize) -> &Column {
    &table.batches[pos.0 as usize].cols[col_idx]
}

fn cell_at(table: &VmTable, pos: RowPos, col_idx: usize) -> Val {
    col_at(table, pos, col_idx).get_val(usize::from(pos.1))
}

fn render_peek_snapshot(
    source: &LoadedSource,
    state: &PeekViewState,
    allowed_show: &TagSet,
    total_rows: usize,
    max_rows: usize,
) -> String {
    let mut out = String::new();
    let table = &*source.table;
    let cols = &table.cols;
    let sens = table_sensitivity_summary(cols);
    let sens_label = if sens.is_empty() {
        "public".to_string()
    } else {
        format!("tags:[{}]", sens.join(","))
    };
    let _ = writeln!(
        out,
        "dana peek | {} | {} rows x {} cols | {} | keys: j/k h/l /filter s:sort c:group p:profile e:eject q:quit",
        source.spec,
        total_rows,
        cols.len(),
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
            && let Some(c) = cols.get(ci)
        {
            let d = if dir == SortDir::Asc { "asc" } else { "desc" };
            pills.push(format!("sort=.{} {d}", c.name));
        }
        if let Some(ci) = state.group_col
            && let Some(c) = cols.get(ci)
        {
            pills.push(format!("group_by=.{}", c.name));
        }
        if !state.status_msg.is_empty() {
            pills.push(state.status_msg.clone());
        }
        let _ = writeln!(out, "state: {}", pills.join(" | "));
    }

    if state.show_profile {
        let col_tags: Vec<(String, TagSet)> = cols
            .iter()
            .map(|c| (c.name.clone(), c.tags.diff(allowed_show)))
            .collect();
        let prof = profile_vm_table(table, &TagSet::empty(), &col_tags);
        out.push_str(&render_profile_terminal(&prof));
        out.push('\n');
        return out;
    }

    let rows = row_positions(table);
    if let Some(col) = cols.get(state.active_col) {
        let redacted = !col.tags.diff(allowed_show).is_empty();
        let ty_name = format_scalar_ty_name(&col.ty);
        let stat_str = if redacted {
            format!(
                "[REDACTED:{}]",
                col.tags.diff(allowed_show).elems().join(",")
            )
        } else {
            let null_bar = render_null_bar(table, &rows, state.active_col);
            let spark = render_sparkline(table, &col.name);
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
        && !is_col_redacted(cols, gci, allowed_show)
    {
        let mut counts: BTreeMap<String, usize> = BTreeMap::new();
        for &pos in &rows {
            let key = format_public_cell(&cell_at(table, pos, gci));
            *counts.entry(key).or_insert(0) += 1;
        }
        let mut pairs: Vec<(String, usize)> = counts.into_iter().collect();
        pairs.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let _ = writeln!(out, "| {} | count |", cols[gci].name);
        let _ = writeln!(out, "| --- | --- |");
        for (k, cnt) in pairs.iter().skip(state.row_offset).take(max_rows) {
            let _ = writeln!(out, "| {k} | {cnt} |");
        }
        return out;
    }

    let mut matched = rows;
    if !state.filter_text.is_empty() {
        let needle = state.filter_text.to_ascii_lowercase();
        matched.retain(|&pos| {
            (0..cols.len()).any(|ci| {
                !is_col_redacted(cols, ci, allowed_show)
                    && format_public_cell(&cell_at(table, pos, ci))
                        .to_ascii_lowercase()
                        .contains(&needle)
            })
        });
    }
    if let Some((ci, dir)) = state.sort_col
        && !is_col_redacted(cols, ci, allowed_show)
    {
        matched.sort_by(|&a, &b| {
            let ord = cmp_col_cells(
                col_at(table, a, ci),
                usize::from(a.1),
                col_at(table, b, ci),
                usize::from(b.1),
            );
            if dir == SortDir::Asc {
                ord
            } else {
                ord.reverse()
            }
        });
    }

    let visible: Vec<RowPos> = matched
        .iter()
        .copied()
        .skip(state.row_offset)
        .take(max_rows)
        .collect();
    let mut widths: Vec<usize> = cols
        .iter()
        .map(|c| c.name.chars().count().min(28))
        .collect();
    let mut rendered: Vec<Vec<String>> = Vec::with_capacity(visible.len());
    for &pos in &visible {
        let mut rcells = Vec::with_capacity(cols.len());
        for (ci, col) in cols.iter().enumerate() {
            let unallowed = col.tags.diff(allowed_show);
            let cell = if !unallowed.is_empty() {
                redact_tags(&unallowed)
            } else {
                format_public_cell(&cell_at(table, pos, ci))
            };
            let trunc = truncate_cell(&cell, 28);
            widths[ci] = widths[ci].max(trunc.chars().count());
            rcells.push(trunc);
        }
        rendered.push(rcells);
    }

    out.push('|');
    for (ci, c) in cols.iter().enumerate() {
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
        state.row_offset.min(matched.len()),
        (state.row_offset + visible.len()).min(matched.len()),
        matched.len()
    );
    out
}

fn render_null_bar(table: &VmTable, rows: &[RowPos], col_idx: usize) -> String {
    let total = rows.len();
    if total == 0 {
        return "nulls:0%".to_string();
    }
    let nulls = rows
        .iter()
        .filter(|&&pos| col_at(table, pos, col_idx).is_null(usize::from(pos.1)))
        .count();
    let pct = (nulls * 100) / total;
    let filled = (pct * 6) / 100;
    format!(
        "nulls:{}{} {pct}%",
        "█".repeat(filled),
        "░".repeat(6 - filled)
    )
}

fn render_sparkline(table: &VmTable, col_name: &str) -> String {
    let vals = extract_numeric_col_vm(table, col_name).unwrap_or_default();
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

fn view_pipeline(source: &LoadedSource, state: &PeekViewState) -> String {
    let mut pipeline_steps = Vec::new();
    if !state.filter_text.is_empty()
        && let Some(col) = source
            .table
            .cols
            .iter()
            .find(|c| c.tags.is_empty() && matches!(base_scalar(&c.ty), ScalarTy::Text))
    {
        pipeline_steps.push(format!(
            "where(.{}.contains?({}))",
            col.name,
            dana_string_literal(&state.filter_text)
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

    pipeline_steps
        .iter()
        .map(|step| format!("|> {step} "))
        .collect()
}

fn base_scalar(ty: &ScalarTy) -> &ScalarTy {
    match ty {
        ScalarTy::Option(inner) => inner,
        other => other,
    }
}
