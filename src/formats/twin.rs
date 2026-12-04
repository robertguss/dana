//! Aggregate-only multi-table Gaussian-copula synthetic twin extractor & synthesizer (`dana twin`).
//!
//! Profiles source tables with thresholded text and optional Laplace noise on selected
//! statistics (not a differential-privacy guarantee). Generates correlated synthetic rows using
//! pure-Rust Cholesky Gaussian copulas and links generated foreign keys.

use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::f64::consts::PI;
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufWriter, Read, Write};
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};

use crate::core::bigint::{BigInt, DEC_SCALE};
use crate::core::syntax::{AggKind, ColSpec, Float64, ScalarTy, TagSet};
use crate::db::{open_connection, quote_sql_ident};
use crate::ffi::crypto::os_random_bytes;
use crate::ffi::sqlite::{SqliteConn, SqliteOpenMode};
use crate::formats::crypto::{Sha256, sha256 as sha256_bytes, to_hex_lower};
use crate::formats::csv::{push_csv_escaped, render_csv_cell, sanitize_csv_formula_cell};
use crate::formats::fake::DeterministicRng;
use crate::formats::glob::{InstantLoadOpts, load_instant_source, load_instant_twin_source};
use crate::formats::json::{JsonValue, to_json_compact};
use crate::formats::parquet::{
    ParquetCompression, ParquetWriteOptions, write_parquet_vm_table_bytes_with_options,
};
use crate::formats::time::{format_iso_date, format_iso_timestamp};
use crate::oracle::value::{
    TableRow, Val, render_decimal, render_public_val, unwrap_numeric_float,
};
use crate::vm::batch::{BATCH_SIZE, Batch, Column};
use crate::vm::ops::VmTable;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TwinOutputFormat {
    Sqlite,
    Parquet,
    Csv,
}

impl TwinOutputFormat {
    /// Parse `"sqlite"`, `"parquet"`, or `"csv"`.
    ///
    /// # Errors
    /// Returns an error string on unsupported format names.
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "sqlite" | "db" => Ok(Self::Sqlite),
            "parquet" => Ok(Self::Parquet),
            "csv" => Ok(Self::Csv),
            other => Err(format!(
                "unsupported twin output format `{other}` (expected sqlite, parquet, or csv)"
            )),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SensitiveSynthKind {
    Email,
    Phone,
    Ssn,
    PersonName,
    CreditCard,
    SecretToken,
    IdCode,
    GenericText,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum TemplateChar {
    Digit,
    Upper,
    Lower,
    Literal(char),
}

#[derive(Clone)]
pub struct SourceHashes(CollisionIndex);

#[derive(Clone)]
enum CollisionIndex {
    Exact(Vec<u64>),
    Filter(Vec<u64>),
}

impl std::fmt::Debug for SourceHashes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("SourceHashes(..)")
    }
}

impl SourceHashes {
    fn holds(&self, v: &Val) -> bool {
        match &self.0 {
            CollisionIndex::Exact(hashes) => hashes.binary_search(&(value_hash(v) as u64)).is_ok(),
            CollisionIndex::Filter(bits) => match v {
                Val::Text(text) => collision_bits(text, bits.len())
                    .into_iter()
                    .all(|i| bits[i / 64] & (1 << (i % 64)) != 0),
                other => collision_bits(&render_public_val(other), bits.len())
                    .into_iter()
                    .all(|i| bits[i / 64] & (1 << (i % 64)) != 0),
            },
        }
    }
}

#[derive(Clone, Debug)]
pub enum ColMarginal {
    Numeric {
        min: f64,
        max: f64,
        mean: f64,
        stddev: f64,
        quantiles: Vec<f64>,
    },
    Categorical {
        categories: Vec<(String, f64)>,
    },
    TextFormat {
        templates: Vec<Vec<TemplateChar>>,
        cumulative_shares: Vec<f64>,
    },
    SyntheticSensitive {
        kind: SensitiveSynthKind,
        avg_len: usize,
        source_hashes: SourceHashes,
    },
    Temporal {
        min_val: i64,
        max_val: i64,
        is_timestamp: bool,
        weekday_weights: [f64; 7],
    },
    Boolean {
        true_rate: f64,
    },
}

#[derive(Clone, Debug)]
pub struct ColTwinProfile {
    pub name: String,
    pub ty: ScalarTy,
    pub tags: Vec<String>,
    pub nullable: bool,
    pub null_rate: f64,
    pub unique: bool,
    integer_bounds: Option<(i64, i64)>,
    is_key: bool,
    pub marginal: ColMarginal,
}

#[derive(Clone, Debug)]
pub struct FkSpec {
    pub child_table: String,
    pub child_col: String,
    pub parent_table: String,
    pub parent_col: String,
}

#[derive(Clone, Debug)]
pub struct FkProfile {
    pub spec: FkSpec,
    pub overlap_rate: f64,
    pub fanout_mean: f64,
    pub fanout_stddev: f64,
    pub dependent_cols: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct TableTwinProfile {
    pub name: String,
    pub row_count: usize,
    pub cols: Vec<ColTwinProfile>,
    pub numeric_col_indices: Vec<usize>,
    pub corr_matrix: Vec<Vec<f64>>,
}

#[derive(Clone, Debug)]
pub struct TwinProfile {
    pub min_group_size: usize,
    pub epsilon: Option<f64>,
    pub tables: Vec<TableTwinProfile>,
    pub foreign_keys: Vec<FkProfile>,
    profile_sample_rows: Option<usize>,
}

#[derive(Clone, Debug)]
pub struct TwinExtractOpts {
    pub min_group_size: usize,
    pub epsilon: Option<f64>,
    pub explicit_fks: Vec<FkSpec>,
}

impl Default for TwinExtractOpts {
    fn default() -> Self {
        Self {
            min_group_size: 5,
            epsilon: None,
            explicit_fks: Vec::new(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct TwinSynthOpts {
    pub seed: u64,
    pub row_override: Option<usize>,
    pub scale: f64,
    pub format: TwinOutputFormat,
    pub single_file: bool,
}

impl Default for TwinSynthOpts {
    fn default() -> Self {
        Self {
            seed: 42,
            row_override: None,
            scale: 1.0,
            format: TwinOutputFormat::Sqlite,
            single_file: false,
        }
    }
}

#[derive(Clone, Debug)]
pub struct TwinArtifactResult {
    pub out_path: PathBuf,
    pub manifest_path: PathBuf,
    pub tables: Vec<(String, usize)>,
    pub manifest_json: String,
}

/// Extract an aggregate-only [`TwinProfile`] from one or more in-memory `(table_name, VmTable)`
/// sources without copying any raw sensitive records.
///
/// # Errors
/// Returns an error if the noise budget or statistics cannot be represented, or if the
/// operating system's cryptographic random source fails.
pub fn extract_multi_table_profile(
    sources: &[(String, Arc<VmTable>)],
    opts: &TwinExtractOpts,
) -> Result<TwinProfile, String> {
    let min_k = opts.min_group_size.max(2);
    let col_count = sources
        .iter()
        .map(|(_, t)| t.cols.len())
        .sum::<usize>()
        .max(1);
    let eps_col = opts
        .epsilon
        .map(|eps| {
            let share = eps / col_count as f64;
            if !share.is_finite() || share * (0.40 / 11.0) < f64::MIN_POSITIVE {
                return Err("twin epsilon is outside the supported noise budget range".to_string());
            }
            Ok(share)
        })
        .transpose()?;
    let mut tables = Vec::with_capacity(sources.len());
    for (name, tv) in sources {
        tables.push(extract_table_profile(name, tv, min_k, eps_col)?);
    }

    let mut fk_specs = opts.explicit_fks.clone();
    if fk_specs.is_empty() && sources.len() > 1 {
        let table_names: HashMap<String, &str> = sources
            .iter()
            .map(|(n, _)| (n.to_ascii_lowercase(), n.as_str()))
            .collect();
        for (child_name, child_tv) in sources {
            for col in &child_tv.cols {
                if let Some(stem) = col.name.strip_suffix("_id") {
                    let candidates = [stem.to_string(), format!("{stem}s")];
                    for cand in candidates {
                        if let Some(&parent_name) = table_names.get(&cand)
                            && parent_name != child_name
                            && sources
                                .iter()
                                .find(|(n, _)| n == parent_name)
                                .is_some_and(|(_, ptv)| ptv.cols.iter().any(|c| c.name == "id"))
                        {
                            fk_specs.push(FkSpec {
                                child_table: child_name.clone(),
                                child_col: col.name.clone(),
                                parent_table: parent_name.to_string(),
                                parent_col: "id".to_string(),
                            });
                            break;
                        }
                    }
                }
            }
        }
    }

    for spec in &fk_specs {
        for table in &mut tables {
            for col in &mut table.cols {
                col.is_key |= (table.name == spec.parent_table && col.name == spec.parent_col)
                    || (table.name == spec.child_table && col.name == spec.child_col);
            }
        }
    }
    let mut foreign_keys = Vec::new();
    for spec in fk_specs {
        if let (Some((_, child_tv)), Some((_, parent_tv))) = (
            sources.iter().find(|(n, _)| n == &spec.child_table),
            sources.iter().find(|(n, _)| n == &spec.parent_table),
        ) && let Some(fk_prof) = extract_fk_profile(&spec, child_tv, parent_tv)
        {
            foreign_keys.push(fk_prof);
        }
    }

    Ok(TwinProfile {
        min_group_size: min_k,
        epsilon: opts.epsilon,
        tables,
        foreign_keys,
        profile_sample_rows: None,
    })
}

fn column_vals(tv: &VmTable, ci: usize) -> impl Iterator<Item = Val> + '_ {
    tv.batches.iter().flat_map(move |b| {
        b.active_indices()
            .into_iter()
            .filter_map(move |r| b.cols.get(ci).map(|c| c.get_val(usize::from(r))))
    })
}

fn present(v: &Val) -> Option<&Val> {
    match v {
        Val::OptNone => None,
        Val::OptSome(inner) => Some(inner),
        other => Some(other),
    }
}

fn value_hash(v: &Val) -> u128 {
    let digest = sha256_bytes(render_public_val(v).as_bytes());
    let mut half = [0u8; 16];
    half.copy_from_slice(&digest[..16]);
    u128::from_le_bytes(half)
}

fn null_count_and_distinctness(tv: &VmTable, ci: usize) -> (usize, bool) {
    let mut null_count = 0usize;
    let mut seen = Some(HashSet::new());
    for v in column_vals(tv, ci) {
        if matches!(v, Val::OptNone) {
            null_count += 1;
            seen = None;
        } else if let Some(hashes) = &mut seen
            && !hashes.insert(value_hash(&v))
        {
            seen = None;
        }
    }
    (null_count, seen.is_some())
}

fn extract_table_profile(
    name: &str,
    tv: &VmTable,
    min_k: usize,
    eps_col: Option<f64>,
) -> Result<TableTwinProfile, String> {
    let n = tv.total_rows();
    let mut cols = Vec::with_capacity(tv.cols.len());
    let mut numeric_col_indices = Vec::new();
    let mut numeric_series: Vec<Vec<Option<f64>>> = Vec::new();

    for (ci, col) in tv.cols.iter().enumerate() {
        let tags = col.tags.elems().to_vec();
        let is_sensitive = !tags.is_empty();
        let nullable = col.ty.is_option();
        let (null_count, distinct) = null_count_and_distinctness(tv, ci);
        let null_rate = if n == 0 {
            0.0
        } else {
            let raw = (null_count as f64) / (n as f64);
            if let Some(ec) = eps_col {
                (raw + sample_laplace(noise_scale(1.0, ec * 0.15, n)?)?).clamp(0.0, 1.0)
            } else {
                raw
            }
        };
        let unique = n >= 2 && distinct;

        let base_ty = unwrap_opt_ty(&col.ty);
        let eps_body = eps_col.map(|ec| ec * 0.85);
        let mut integer_bounds = None;
        let marginal = if is_sensitive {
            let mut total_len = 0usize;
            let mut cnt = 0usize;
            let mut hashes = Vec::new();
            for v in column_vals(tv, ci) {
                if let Some(inner) = present(&v) {
                    total_len += render_public_val(&v).len();
                    cnt += 1;
                    hashes.push(value_hash(inner) as u64);
                }
            }
            hashes.sort_unstable();
            ColMarginal::SyntheticSensitive {
                kind: infer_sensitive_synth_kind(&col.name, &tags),
                avg_len: total_len.checked_div(cnt).unwrap_or(12).clamp(4, 40),
                source_hashes: SourceHashes(CollisionIndex::Exact(hashes)),
            }
        } else {
            match base_ty {
                ScalarTy::Int | ScalarTy::Decimal | ScalarTy::Float => {
                    let mut series = Vec::with_capacity(n);
                    let mut vals = Vec::new();
                    for v in column_vals(tv, ci) {
                        if let Some(Val::Int(value)) = present(&v)
                            && let Some(value) = value.to_i64()
                        {
                            extend_integer_bounds(&mut integer_bounds, value);
                        }
                        let f = unwrap_numeric_float(&v).filter(|x| x.is_finite());
                        series.push(f);
                        if let Some(x) = f {
                            vals.push(x);
                        }
                    }
                    numeric_col_indices.push(ci);
                    numeric_series.push(series);
                    build_numeric_marginal(&mut vals, eps_col)?
                }
                ScalarTy::Bool => {
                    let mut t_cnt = 0usize;
                    let mut total = 0usize;
                    for v in column_vals(tv, ci) {
                        if let Some(Val::Bool(b)) = present(&v) {
                            total += 1;
                            if *b {
                                t_cnt += 1;
                            }
                        }
                    }
                    let raw_rate = if total == 0 {
                        0.5
                    } else {
                        (t_cnt as f64) / (total as f64)
                    };
                    let rate = if let Some(eb) = eps_body
                        && total > 0
                    {
                        (raw_rate + sample_laplace(noise_scale(1.0, eb, total)?)?).clamp(0.0, 1.0)
                    } else {
                        raw_rate
                    };
                    ColMarginal::Boolean { true_rate: rate }
                }
                ScalarTy::Date | ScalarTy::Timestamp => {
                    let is_ts = matches!(base_ty, ScalarTy::Timestamp);
                    let mut vals = Vec::new();
                    let mut wk = [1.0_f64; 7];
                    for cell in column_vals(tv, ci) {
                        let raw = match present(&cell) {
                            Some(Val::Date(d)) => d.to_i64(),
                            Some(Val::Timestamp(ts)) => ts.to_i64(),
                            _ => None,
                        };
                        if let Some(v) = raw {
                            vals.push(v);
                            let day = if is_ts {
                                v.div_euclid(86_400_000_000)
                            } else {
                                v
                            };
                            let wd = ((day.rem_euclid(7) + 4) % 7) as usize;
                            wk[wd] += 1.0;
                        }
                    }
                    vals.sort_unstable();
                    let true_min = vals.first().copied().unwrap_or(20_000);
                    let true_max = vals.last().copied().unwrap_or(20_030);
                    let (min_val, max_val) = match eps_body {
                        Some(eb) if !vals.is_empty() => {
                            let clip_idx = if vals.len() >= 10 {
                                (vals.len() / 20).max(1)
                            } else {
                                0
                            };
                            let clip_lo = vals[clip_idx];
                            let clip_hi = vals[vals.len() - 1 - clip_idx];
                            let span = (clip_hi.abs_diff(clip_lo) as f64).max(1.0);
                            let scale = noise_scale(span, eb * 0.5, vals.len())?;
                            let perturb = |v: i64| -> Result<i64, String> {
                                let shifted =
                                    v.saturating_add(sample_laplace(scale)?.round() as i64);
                                // Stay inside the ISO date/timestamp formatter's four-digit years.
                                let first_day = crate::formats::time::days_from_civil(0, 1, 1);
                                let last_day = crate::formats::time::days_from_civil(9999, 12, 31);
                                let (min, max) = if is_ts {
                                    let day_us = 86_400_000_000_i64;
                                    (first_day * day_us, (last_day + 1) * day_us - 1)
                                } else {
                                    (first_day, last_day)
                                };
                                Ok(shifted.clamp(min, max))
                            };
                            let (lo, hi) = (perturb(clip_lo)?, perturb(clip_hi)?);
                            (lo.min(hi), lo.max(hi))
                        }
                        _ => (true_min, true_max),
                    };
                    ColMarginal::Temporal {
                        min_val,
                        max_val,
                        is_timestamp: is_ts,
                        weekday_weights: wk,
                    }
                }
                _ => text_marginal(tv, ci, &col.name, min_k, eps_body)?,
            }
        };

        cols.push(ColTwinProfile {
            name: col.name.clone(),
            ty: col.ty.clone(),
            tags,
            nullable,
            null_rate,
            unique,
            integer_bounds: integer_bounds.filter(|_| unique),
            is_key: id_column_name(&col.name) || dense_integer_range(integer_bounds, n),
            marginal,
        });
    }

    let corr_matrix = compute_gaussian_copula_corr(&numeric_series, n);

    Ok(TableTwinProfile {
        name: name.to_string(),
        row_count: n,
        cols,
        numeric_col_indices,
        corr_matrix,
    })
}

fn noisy_count(cnt: usize, epsilon: Option<f64>) -> Result<f64, String> {
    if let Some(eps) = epsilon {
        let noisy =
            (cnt as i64).saturating_add(sample_discrete_laplace(noise_scale(1.0, eps, 1)?)?);
        Ok(noisy.max(1) as f64)
    } else {
        Ok(cnt as f64)
    }
}

fn normalize_weights<T>(weighted: &mut [(T, f64)]) {
    let total_w: f64 = weighted.iter().map(|(_, w)| *w).sum::<f64>().max(1.0);
    for (_, w) in weighted {
        *w /= total_w;
    }
}

fn text_marginal(
    tv: &VmTable,
    ci: usize,
    col_name: &str,
    min_k: usize,
    epsilon: Option<f64>,
) -> Result<ColMarginal, String> {
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    for v in column_vals(tv, ci) {
        if let Some(inner) = present(&v) {
            let s = match inner {
                Val::Text(t) => t.clone(),
                other => render_public_val(other),
            };
            *counts.entry(s).or_insert(0) += 1;
        }
    }
    let mut kept: Vec<(String, f64)> = Vec::new();
    let mut suppressed = 0usize;
    for (k, &cnt) in &counts {
        if cnt >= min_k {
            kept.push((k.clone(), noisy_count(cnt, epsilon)?));
        } else {
            suppressed += cnt;
        }
    }
    if kept.is_empty()
        && let Some(format) = text_format(&counts, min_k, epsilon)?
    {
        return Ok(format);
    }
    if suppressed > 0 && kept.is_empty() {
        kept.push((format!("synthetic_{col_name}_value"), suppressed as f64));
    } else if suppressed >= min_k {
        kept.push(("_other".to_string(), suppressed as f64));
    }
    normalize_weights(&mut kept);
    Ok(ColMarginal::Categorical { categories: kept })
}

fn char_class(ch: char) -> TemplateChar {
    if ch.is_ascii_digit() {
        TemplateChar::Digit
    } else if ch.is_ascii_uppercase() {
        TemplateChar::Upper
    } else if ch.is_ascii_lowercase() {
        TemplateChar::Lower
    } else {
        TemplateChar::Literal(ch)
    }
}

fn text_format(
    counts: &BTreeMap<String, usize>,
    min_k: usize,
    epsilon: Option<f64>,
) -> Result<Option<ColMarginal>, String> {
    let mut shapes: BTreeMap<Vec<TemplateChar>, (usize, Vec<TemplateChar>)> = BTreeMap::new();
    for (value, &cnt) in counts {
        let (rows, template) = shapes
            .entry(value.chars().map(char_class).collect())
            .or_insert_with(|| (0, value.chars().map(TemplateChar::Literal).collect()));
        *rows += cnt;
        for (slot, ch) in template.iter_mut().zip(value.chars()) {
            if *slot != TemplateChar::Literal(ch) {
                *slot = char_class(ch);
            }
        }
    }
    let mut weighted: Vec<(Vec<TemplateChar>, f64)> = shapes
        .into_values()
        .filter(|(rows, _)| *rows >= min_k)
        .map(|(rows, template)| Ok((template, noisy_count(rows, epsilon)?)))
        .collect::<Result<_, String>>()?;
    if weighted.is_empty() {
        return Ok(None);
    }
    weighted.sort_by(|a, b| b.1.total_cmp(&a.1));
    normalize_weights(&mut weighted);
    let mut share = 0.0;
    let (templates, cumulative_shares) = weighted
        .into_iter()
        .map(|(template, weight)| {
            share += weight;
            (template, share)
        })
        .unzip();
    Ok(Some(ColMarginal::TextFormat {
        templates,
        cumulative_shares,
    }))
}

fn build_numeric_marginal(vals: &mut [f64], eps_col: Option<f64>) -> Result<ColMarginal, String> {
    if vals.is_empty() {
        return Ok(ColMarginal::Numeric {
            min: 0.0,
            max: 1.0,
            mean: 0.5,
            stddev: 0.25,
            quantiles: vec![0.0, 1.0],
        });
    }
    vals.sort_by(f64::total_cmp);
    let n = vals.len();
    let true_min = vals[0];
    let true_max = vals[n - 1];
    let raw_mean = finite_twin_stat(vals.iter().sum::<f64>() / (n as f64))?;
    let var = vals.iter().map(|v| (v - raw_mean).powi(2)).sum::<f64>() / (n as f64);
    let stddev = finite_twin_stat(var.sqrt())?;

    let (min, max, clip_lo, clip_hi) = if let Some(ec) = eps_col {
        let clip_idx = if n >= 20 { n / 20 } else { 0 };
        let c_lo = vals[clip_idx];
        let c_hi = vals[n - 1 - clip_idx];
        let span = finite_twin_stat(c_hi - c_lo)?.max(1e-9);
        let scale = noise_scale(span, ec * 0.125, n)?;
        let lo = finite_twin_stat(c_lo + sample_laplace(scale)?.clamp(-span, span))?;
        let hi = finite_twin_stat(c_hi + sample_laplace(scale)?.clamp(-span, span))?;
        (lo.min(hi), lo.max(hi), c_lo, c_hi)
    } else {
        (true_min, true_max, true_min, true_max)
    };

    let span = finite_twin_stat(max - min)?.max(1e-9);
    let mean = if let Some(ec) = eps_col {
        let clipped = finite_twin_stat(
            vals.iter().map(|&v| v.clamp(clip_lo, clip_hi)).sum::<f64>() / (n as f64),
        )?;
        (clipped + sample_laplace(noise_scale(span, ec * 0.20, n)?)?).clamp(min, max)
    } else {
        raw_mean
    };

    let quantile_scale = eps_col
        .map(|ec| noise_scale(span, ec * (0.40 / 11.0), n))
        .transpose()?;
    let mut quantiles = Vec::with_capacity(11);
    for step in 0..=10 {
        let pos = ((step as f64) / 10.0) * ((n - 1) as f64);
        let lo = pos.floor() as usize;
        let hi = pos.ceil() as usize;
        let frac = pos - (lo as f64);
        let mut q = finite_twin_stat(
            vals[lo].clamp(clip_lo, clip_hi) * (1.0 - frac)
                + vals[hi].clamp(clip_lo, clip_hi) * frac,
        )?;
        if let Some(scale) = quantile_scale {
            q = (q + sample_laplace(scale)?).clamp(min, max);
        }
        quantiles.push(q);
    }
    quantiles.sort_by(f64::total_cmp);
    Ok(ColMarginal::Numeric {
        min,
        max,
        mean,
        stddev,
        quantiles,
    })
}

fn finite_twin_stat(value: f64) -> Result<f64, String> {
    if value.is_finite() {
        Ok(value)
    } else {
        Err("twin numeric statistics exceed the supported finite range".to_string())
    }
}

fn extract_fk_profile(spec: &FkSpec, child_tv: &VmTable, parent_tv: &VmTable) -> Option<FkProfile> {
    let cci = child_tv.find_col_idx(&spec.child_col)?;
    let pci = parent_tv.find_col_idx(&spec.parent_col)?;
    let parent_keys: HashSet<String> = column_vals(parent_tv, pci)
        .filter(|v| !matches!(v, Val::OptNone))
        .map(|v| render_public_val(&v))
        .collect();
    if parent_keys.is_empty() {
        return None;
    }
    let mut child_counts: HashMap<String, usize> = HashMap::new();
    let mut matched = 0usize;
    let mut non_null = 0usize;
    for v in column_vals(child_tv, cci) {
        if !matches!(v, Val::OptNone) {
            non_null += 1;
            let k = render_public_val(&v);
            if parent_keys.contains(&k) {
                matched += 1;
                *child_counts.entry(k).or_insert(0) += 1;
            }
        }
    }
    let overlap_rate = if non_null == 0 {
        1.0
    } else {
        (matched as f64) / (non_null as f64)
    };
    let fanout_mean = (matched as f64) / (parent_keys.len() as f64);
    let fanout_var = parent_keys
        .iter()
        .map(|k| {
            let cnt = *child_counts.get(k).unwrap_or(&0) as f64;
            (cnt - fanout_mean).powi(2)
        })
        .sum::<f64>()
        / (parent_keys.len() as f64);
    Some(FkProfile {
        spec: spec.clone(),
        overlap_rate,
        fanout_mean,
        fanout_stddev: fanout_var.sqrt(),
        dependent_cols: dependent_cols(spec, child_tv, cci, parent_tv, pci),
    })
}

fn dependent_cols(
    spec: &FkSpec,
    child_tv: &VmTable,
    child_key: usize,
    parent_tv: &VmTable,
    parent_key: usize,
) -> Vec<String> {
    if spec.child_table == spec.parent_table {
        return Vec::new();
    }
    let mirrored = |(ci, col): (usize, &ColSpec)| {
        let pi = parent_tv.find_col_idx(&col.name)?;
        let parent_col = &parent_tv.cols[pi];
        (ci != child_key
            && pi != parent_key
            && unwrap_opt_ty(&col.ty) == unwrap_opt_ty(&parent_col.ty)
            && col.tags == parent_col.tags
            && mirrors_parent(child_tv, child_key, ci, parent_tv, parent_key, pi))
        .then(|| col.name.clone())
    };
    child_tv
        .cols
        .iter()
        .enumerate()
        .filter_map(mirrored)
        .collect()
}

fn key_and_value_hashes(
    tv: &VmTable,
    key_ci: usize,
    value_ci: usize,
) -> impl Iterator<Item = (u128, Option<u128>)> + '_ {
    column_vals(tv, key_ci)
        .zip(column_vals(tv, value_ci))
        .filter_map(|(key, value)| {
            Some((value_hash(present(&key)?), present(&value).map(value_hash)))
        })
}

fn mirrors_parent(
    child_tv: &VmTable,
    child_key: usize,
    child_col: usize,
    parent_tv: &VmTable,
    parent_key: usize,
    parent_col: usize,
) -> bool {
    let parent: HashMap<u128, Option<u128>> =
        key_and_value_hashes(parent_tv, parent_key, parent_col).collect();
    let mut child: HashMap<u128, Option<u128>> = HashMap::new();
    let (mut joined, mut equal) = (0usize, 0usize);
    for (key, value) in key_and_value_hashes(child_tv, child_key, child_col) {
        if *child.entry(key).or_insert(value) != value {
            return false;
        }
        if let Some(parent_value) = parent.get(&key) {
            joined += 1;
            equal += usize::from(*parent_value == value);
        }
    }
    joined > 0 && equal * 100 >= joined * 99
}

fn compute_gaussian_copula_corr(series: &[Vec<Option<f64>>], n: usize) -> Vec<Vec<f64>> {
    let k = series.len();
    if k == 0 {
        return Vec::new();
    }
    let mut normal_scores: Vec<Vec<Option<f64>>> = Vec::with_capacity(k);
    for col in series {
        let mut indexed: Vec<(usize, f64)> = col
            .iter()
            .enumerate()
            .filter_map(|(i, v)| v.map(|x| (i, x)))
            .collect();
        indexed.sort_by(|a, b| a.1.total_cmp(&b.1));
        let m = indexed.len();
        let mut z = vec![None; n];
        for (rank, (row_idx, _)) in indexed.into_iter().enumerate() {
            let p = ((rank as f64) + 0.5) / ((m as f64) + 1.0);
            z[row_idx] = Some(norm_inv_cdf(p));
        }
        normal_scores.push(z);
    }

    let mut corr = vec![vec![0.0_f64; k]; k];
    for i in 0..k {
        corr[i][i] = 1.0;
        for j in (i + 1)..k {
            let mut xs = Vec::new();
            let mut ys = Vec::new();
            for pair in normal_scores[i].iter().zip(&normal_scores[j]) {
                if let (Some(x), Some(y)) = pair {
                    xs.push(*x);
                    ys.push(*y);
                }
            }
            let r_ij = pearson_corr(&xs, &ys).clamp(-0.98, 0.98);
            corr[i][j] = r_ij;
            corr[j][i] = r_ij;
        }
    }
    corr
}

fn pearson_corr(xs: &[f64], ys: &[f64]) -> f64 {
    let n = xs.len().min(ys.len());
    if n < 2 {
        return 0.0;
    }
    let mx = xs[..n].iter().sum::<f64>() / (n as f64);
    let my = ys[..n].iter().sum::<f64>() / (n as f64);
    let mut num = 0.0;
    let mut dx2 = 0.0;
    let mut dy2 = 0.0;
    for i in 0..n {
        let dx = xs[i] - mx;
        let dy = ys[i] - my;
        num += dx * dy;
        dx2 += dx * dx;
        dy2 += dy * dy;
    }
    let den = (dx2 * dy2).sqrt();
    if den <= 1e-12 { 0.0 } else { num / den }
}

/// Pure-Rust Cholesky lower-triangular factor `L` such that `L * L^T ≈ corr` (applying shrinkage
/// regularization if needed to guarantee positive-definiteness).
#[must_use]
pub fn cholesky_lower(corr: &[Vec<f64>]) -> Vec<Vec<f64>> {
    let n = corr.len();
    if n == 0 {
        return Vec::new();
    }
    for shrink in [0.0_f64, 0.02, 0.05, 0.15, 0.35, 0.70, 1.0] {
        let mut l = vec![vec![0.0_f64; n]; n];
        let mut ok = true;
        for i in 0..n {
            for j in 0..=i {
                let a_ij = if i == j {
                    1.0
                } else {
                    corr[i][j] * (1.0 - shrink)
                };
                let mut sum = 0.0;
                for (a, b) in l[i][..j].iter().zip(&l[j][..j]) {
                    sum += a * b;
                }
                if i == j {
                    let diag = a_ij - sum;
                    if diag <= 1e-10 {
                        ok = false;
                        break;
                    }
                    l[i][j] = diag.sqrt();
                } else {
                    l[i][j] = (a_ij - sum) / l[j][j];
                }
            }
            if !ok {
                break;
            }
        }
        if ok {
            return l;
        }
    }
    let mut eye = vec![vec![0.0_f64; n]; n];
    for (i, row) in eye.iter_mut().enumerate() {
        row[i] = 1.0;
    }
    eye
}

fn create_private_dir(path: &Path) -> io::Result<()> {
    #[cfg(unix)]
    {
        fs::DirBuilder::new().mode(0o700).create(path)
    }
    #[cfg(not(unix))]
    fs::create_dir(path)
}

fn ensure_private_dir(path: &Path) -> io::Result<()> {
    if path.as_os_str().is_empty() || path.is_dir() {
        return Ok(());
    }
    if let Some(parent) = path.parent() {
        ensure_private_dir(parent)?;
    }
    match create_private_dir(path) {
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists && path.is_dir() => Ok(()),
        result => result,
    }
}

struct TwinStaging(PathBuf);

impl TwinStaging {
    fn new(parent: &Path) -> Result<Self, String> {
        for _ in 0..16 {
            let mut nonce = [0; 16];
            os_random_bytes(&mut nonce)?;
            let path = parent.join(format!(".dana-twin-{}", to_hex_lower(&nonce)));
            match create_private_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
                Err(e) => return Err(format!("{}: {e}", path.display())),
            }
        }
        Err("could not allocate a private twin staging directory".to_string())
    }

    fn reserve(&self, dst: &Path) -> Result<PathBuf, String> {
        let name = dst.file_name().ok_or("missing twin destination filename")?;
        let path = self.0.join(name);
        let mut options = OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        options.mode(0o600);
        let file = options
            .open(&path)
            .map_err(|e| format!("{}: {e}", dst.display()))?;
        #[cfg(unix)]
        file.set_permissions(fs::Permissions::from_mode(0o600))
            .map_err(|e| format!("{}: {e}", dst.display()))?;
        drop(file);
        Ok(path)
    }
}

impl Drop for TwinStaging {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Synthesize a coherent multi-table synthetic twin from an aggregate-only [`TwinProfile`]
/// and write the output artifact plus its JSON manifest.
///
/// # Errors
/// Returns an error on invalid artifact paths or if writing or publishing an artifact fails.
pub fn synthesize_twin(
    profile: &TwinProfile,
    out_path: &Path,
    opts: &TwinSynthOpts,
) -> Result<TwinArtifactResult, String> {
    synthesize_twin_checked(profile, out_path, opts, |dst| Ok(dst.to_path_buf()))
}

pub(crate) fn synthesize_twin_checked(
    profile: &TwinProfile,
    out_path: &Path,
    opts: &TwinSynthOpts,
    mut check_destination: impl FnMut(&Path) -> Result<PathBuf, String>,
) -> Result<TwinArtifactResult, String> {
    if out_path.as_os_str().is_empty() || out_path.components().any(|c| c == Component::ParentDir) {
        return Err("twin output path cannot be empty or contain `..`".to_string());
    }
    let mut names = HashSet::new();
    for table in &profile.tables {
        if !names.insert(&table.name) {
            return Err(format!("duplicate twin table name `{}`", table.name));
        }
    }
    let ordered = topo_order_twin_tables(profile);
    let table_ext = match opts.format {
        TwinOutputFormat::Sqlite => None,
        TwinOutputFormat::Parquet => Some("parquet"),
        TwinOutputFormat::Csv => Some("csv"),
    };
    let one_file = opts.single_file || table_ext.is_none();
    if let Some(ext) = table_ext
        && opts.single_file
        && ordered.len() != 1
    {
        return Err(format!(
            "`{}` names one {ext} file, but this twin has {} tables; pass `--format {ext}` and a directory for `--out` to write one file for each table",
            out_path.display(),
            ordered.len()
        ));
    }
    let (manifest_path, mut destinations) = if one_file {
        (
            out_path.with_extension("twin-manifest.json"),
            vec![out_path.to_path_buf()],
        )
    } else {
        let ext = table_ext.ok_or("twin bundle needs a file extension")?;
        let mut paths = Vec::with_capacity(ordered.len() + 1);
        for table in &ordered {
            let name = &table.name;
            if name.contains(['/', '\\', ':', '\0'])
                || !matches!(
                    Path::new(name).components().next(),
                    Some(Component::Normal(_))
                )
            {
                return Err(format!("invalid twin bundle table filename `{name}`"));
            }
            paths.push(out_path.join(format!("{name}.{ext}")));
        }
        (out_path.join("twin-manifest.json"), paths)
    };
    destinations.push(manifest_path.clone());
    let mut filenames = HashSet::new();
    let mut checked = Vec::with_capacity(destinations.len());
    for dst in &destinations {
        let name = dst.file_name().ok_or("missing twin destination filename")?;
        if !filenames.insert(name.to_ascii_lowercase()) {
            return Err(format!("conflicting twin destination `{}`", dst.display()));
        }
        let path = check_destination(dst)?;
        match fs::symlink_metadata(&path) {
            Ok(meta) if meta.is_dir() => {
                return Err(format!(
                    "twin destination `{}` is a directory",
                    dst.display()
                ));
            }
            Ok(_) => {}
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(format!("{}: {e}", dst.display())),
        }
        checked.push(path);
    }

    let dir = checked[0].parent().ok_or("missing twin output directory")?;
    if checked.iter().any(|path| path.parent() != Some(dir)) {
        return Err("twin destinations resolve to different output directories".to_string());
    }
    ensure_private_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let staging = TwinStaging::new(dir)?;
    let staged = destinations
        .iter()
        .map(|dst| staging.reserve(dst))
        .collect::<Result<Vec<_>, _>>()?;
    let mut generator = TwinGenerator {
        profile,
        opts,
        rng: DeterministicRng::seed_from_u64(opts.seed),
        pk_pools: HashMap::new(),
        zero_real_sensitive_records: true,
    };
    let mut tables = Vec::with_capacity(ordered.len());
    let mut artifacts = Vec::new();
    match table_ext {
        None => {
            let partial = &staged[0];
            let row_counts = write_twin_sqlite(partial, &ordered, &mut generator)?;
            tables.extend(ordered.into_iter().zip(row_counts));
            artifacts.push((out_path.display().to_string(), sha256_file(partial)?));
        }
        Some(_) => {
            for ((tprof, dst), partial) in ordered.into_iter().zip(&destinations).zip(&staged) {
                let (rows, hash) = if opts.format == TwinOutputFormat::Csv {
                    write_twin_csv(partial, tprof, &mut generator)?
                } else {
                    write_twin_parquet(partial, tprof, &mut generator)?
                };
                tables.push((tprof, rows));
                artifacts.push((dst.display().to_string(), hash));
            }
        }
    }

    let manifest_json = build_twin_manifest_json(
        profile,
        &tables,
        &artifacts,
        opts,
        generator.zero_real_sensitive_records,
    );
    let manifest_partial = staged.last().ok_or("missing staged twin manifest")?;
    fs::write(manifest_partial, &manifest_json)
        .map_err(|e| format!("{}: {e}", manifest_partial.display()))?;
    for (partial, dst) in staged.iter().zip(checked) {
        fs::rename(partial, &dst).map_err(|e| format!("{}: {e}", dst.display()))?;
    }

    Ok(TwinArtifactResult {
        out_path: out_path.to_path_buf(),
        manifest_path,
        tables: tables
            .into_iter()
            .map(|(tprof, rows)| (tprof.name.clone(), rows))
            .collect(),
        manifest_json,
    })
}

#[derive(Default)]
struct ParentPool {
    keys: Vec<Val>,
    dependents: BTreeMap<String, (usize, Vec<Val>)>,
}

struct ParentLink<'a> {
    overlap_rate: f64,
    fanout_mean: f64,
    fanout_stddev: f64,
    keys: &'a [Val],
    dependents: Vec<(usize, &'a [Val])>,
}

struct TwinGenerator<'a> {
    profile: &'a TwinProfile,
    opts: &'a TwinSynthOpts,
    rng: DeterministicRng,
    pk_pools: HashMap<(String, String), ParentPool>,
    zero_real_sensitive_records: bool,
}

impl TwinGenerator<'_> {
    fn table(
        &mut self,
        tprof: &TableTwinProfile,
        mut write_rows: impl FnMut(&[TableRow]) -> Result<(), String>,
    ) -> Result<usize, String> {
        let n_rows = self.opts.row_override.unwrap_or_else(|| {
            ((tprof.row_count as f64) * self.opts.scale)
                .round()
                .max(1.0) as usize
        });
        let fks = &self.profile.foreign_keys;
        let col_idx = |name: &String| tprof.cols.iter().position(|c| c.name == *name);
        let mut pools: BTreeMap<usize, ParentPool> = BTreeMap::new();
        for fk in fks.iter().filter(|fk| fk.spec.parent_table == tprof.name) {
            if let Some(key_ci) = col_idx(&fk.spec.parent_col) {
                let pool = pools.entry(key_ci).or_default();
                for (name, ci) in fk
                    .dependent_cols
                    .iter()
                    .filter_map(|name| Some((name, col_idx(name)?)))
                {
                    pool.dependents
                        .entry(name.clone())
                        .or_insert((ci, Vec::new()));
                }
            }
        }
        self.zero_real_sensitive_records &=
            synthesize_single_table(tprof, n_rows, fks, &self.pk_pools, &mut self.rng, |rows| {
                for (&key_ci, pool) in &mut pools {
                    for row in rows {
                        if let Some(key) = present(&row.cells[key_ci]) {
                            pool.keys.push(key.clone());
                            for (ci, vals) in pool.dependents.values_mut() {
                                vals.push(row.cells[*ci].clone());
                            }
                        }
                    }
                }
                write_rows(rows)
            })?;
        for (key_ci, pool) in pools {
            self.pk_pools
                .insert((tprof.name.clone(), tprof.cols[key_ci].name.clone()), pool);
        }
        Ok(n_rows)
    }
}

fn topo_order_twin_tables(profile: &TwinProfile) -> Vec<&TableTwinProfile> {
    let mut placed: HashSet<&str> = HashSet::new();
    let mut out = Vec::with_capacity(profile.tables.len());
    for _ in 0..profile.tables.len() {
        for t in &profile.tables {
            if placed.contains(t.name.as_str()) {
                continue;
            }
            let parents_ready = profile
                .foreign_keys
                .iter()
                .filter(|fk| fk.spec.child_table == t.name && fk.spec.parent_table != t.name)
                .all(|fk| placed.contains(fk.spec.parent_table.as_str()));
            if parents_ready {
                placed.insert(t.name.as_str());
                out.push(t);
            }
        }
    }
    for t in &profile.tables {
        if placed.insert(t.name.as_str()) {
            out.push(t);
        }
    }
    out
}

fn parent_link<'a>(
    tprof: &TableTwinProfile,
    col: &ColTwinProfile,
    fks: &[FkProfile],
    pk_pools: &'a HashMap<(String, String), ParentPool>,
) -> Option<ParentLink<'a>> {
    let fk = fks
        .iter()
        .find(|fk| fk.spec.child_table == tprof.name && fk.spec.child_col == col.name)?;
    let pool = pk_pools
        .get(&(fk.spec.parent_table.clone(), fk.spec.parent_col.clone()))
        .filter(|pool| !pool.keys.is_empty())?;
    Some(ParentLink {
        overlap_rate: fk.overlap_rate,
        fanout_mean: fk.fanout_mean,
        fanout_stddev: fk.fanout_stddev,
        keys: &pool.keys,
        dependents: fk
            .dependent_cols
            .iter()
            .filter_map(|name| {
                let ci = tprof.cols.iter().position(|c| c.name == *name)?;
                Some((ci, pool.dependents.get(name)?.1.as_slice()))
            })
            .collect(),
    })
}

// Fit an integer population, not random parent weights. Drawing with replacement
// from weights would add multinomial variance on top of the intended fanout.
fn fanout_counts(parents: usize, matches: usize, mean: f64, stddev: f64) -> Vec<usize> {
    let mut counts = vec![0; parents];
    if matches == 0 {
        return counts;
    }
    let total = matches as f64;
    let population_mean = total / parents as f64;
    let cv = if mean > 0.0 { stddev / mean } else { 0.0 };
    // E[count²] = mean² + variance; retain the relative dispersion at the
    // requested scale, subject to the integer and fixed-total constraints.
    let target = parents as f64 * population_mean.powi(2) * (1.0 + cv.powi(2));
    let max_active = parents.min(matches);
    let balanced_squares = |active: usize| {
        let (base, extra) = (matches / active, matches % active);
        (active - extra) as f64 * (base as f64).powi(2) + extra as f64 * (base as f64 + 1.0).powi(2)
    };
    let mut active = ((parents as f64 / (1.0 + cv.powi(2))).ceil() as usize).clamp(1, max_active);
    while active < max_active && balanced_squares(active) > target {
        active += 1;
    }
    let (base, extra) = (matches / active, matches % active);
    for (i, count) in counts[..active].iter_mut().enumerate() {
        *count = base + usize::from(i < extra);
    }
    if active > 1 {
        // Bridge adjacent balanced populations by transferring a whole number
        // of draws from the smallest positive count to the largest.
        let first = counts[0];
        let last = counts[active - 1];
        let gap = target - balanced_squares(active);
        let extra_squares = |n: usize| 2.0 * n as f64 * ((first - last) as f64 + n as f64);
        let (mut lo, mut hi) = (0, last);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if extra_squares(mid) < gap {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        if lo > 0 && (extra_squares(lo - 1) - gap).abs() <= (extra_squares(lo) - gap).abs() {
            lo -= 1;
        }
        counts[0] += lo;
        counts[active - 1] -= lo;
    }
    counts
}

fn draw_index(rng: &mut DeterministicRng, bound: usize) -> usize {
    let n = bound as u64;
    let cutoff = n.wrapping_neg() % n;
    loop {
        let draw = rng.next_u64();
        if draw >= cutoff {
            return (draw % n) as usize;
        }
    }
}

enum FkDraw {
    Null,
    Parent(usize),
    Unmatched,
}

struct FkDraws {
    nulls: usize,
    unmatched: usize,
    // Subtree totals sample the remaining parent quotas without replacement.
    tree: Vec<usize>,
}

impl FkDraws {
    fn new(link: &ParentLink<'_>, rows: usize, null_rate: f64, rng: &mut DeterministicRng) -> Self {
        let nulls = (((rows as f64) * null_rate).round() as usize).min(rows);
        let present = rows - nulls;
        let matched = (((present as f64) * link.overlap_rate).round() as usize).min(present);
        let mut counts = fanout_counts(
            link.keys.len(),
            matched,
            link.fanout_mean,
            link.fanout_stddev,
        );
        for i in (1..counts.len()).rev() {
            counts.swap(i, draw_index(rng, i + 1));
        }
        let leaves = counts.len().next_power_of_two();
        let mut tree = vec![0; leaves * 2];
        tree[leaves..leaves + counts.len()].copy_from_slice(&counts);
        for i in (1..leaves).rev() {
            tree[i] = tree[2 * i] + tree[2 * i + 1];
        }
        Self {
            nulls,
            unmatched: present - matched,
            tree,
        }
    }

    fn draw(&mut self, rng: &mut DeterministicRng) -> FkDraw {
        let mut rank = draw_index(rng, self.nulls + self.unmatched + self.tree[1]);
        if rank < self.nulls {
            self.nulls -= 1;
            return FkDraw::Null;
        }
        rank -= self.nulls;
        if rank >= self.tree[1] {
            self.unmatched -= 1;
            return FkDraw::Unmatched;
        }
        let leaves = self.tree.len() / 2;
        let mut i = 1;
        while i < leaves {
            self.tree[i] -= 1;
            i *= 2;
            if rank >= self.tree[i] {
                rank -= self.tree[i];
                i += 1;
            }
        }
        self.tree[i] -= 1;
        FkDraw::Parent(i - leaves)
    }
}

fn extend_integer_bounds(bounds: &mut Option<(i64, i64)>, value: i64) {
    *bounds = Some(bounds.map_or((value, value), |(min, max)| {
        (min.min(value), max.max(value))
    }));
}

fn dense_integer_range(bounds: Option<(i64, i64)>, rows: usize) -> bool {
    bounds.is_some_and(|(min, max)| {
        matches!(min, 0 | 1) && u128::from(min.abs_diff(max)) < 2 * rows as u128
    })
}

fn id_column_name(name: &str) -> bool {
    name == "id" || name.ends_with("_id") || name.ends_with("_key")
}

struct IntegerDraws {
    bounds: (i64, i64),
    free: BTreeMap<i64, i64>,
}

impl IntegerDraws {
    fn new(bounds: (i64, i64)) -> Self {
        Self {
            bounds,
            free: BTreeMap::from([bounds]),
        }
    }

    fn take(&mut self, value: i64) -> bool {
        let Some((&start, &end)) = self.free.range(..=value).next_back() else {
            return false;
        };
        if value > end {
            return false;
        }
        self.free.remove(&start);
        if start < value {
            self.free.insert(start, value - 1);
        }
        if value < end {
            self.free.insert(value + 1, end);
        }
        true
    }

    fn sample(&mut self, quantiles: &[f64], u: f64) -> Option<i64> {
        let first =
            (interp_quantiles(quantiles, u).round() as i64).clamp(self.bounds.0, self.bounds.1);
        if self.take(first) {
            return Some(first);
        }
        let left = self.free.range(..first).next_back().map(|(_, &end)| end);
        let right = self.free.range(first..).next().map(|(&start, _)| start);
        let value = left
            .into_iter()
            .chain(right)
            .min_by_key(|v| v.abs_diff(first))?;
        self.take(value).then_some(value)
    }
}

fn synthesize_single_table(
    tprof: &TableTwinProfile,
    n_rows: usize,
    fks: &[FkProfile],
    pk_pools: &HashMap<(String, String), ParentPool>,
    rng: &mut DeterministicRng,
    mut write_rows: impl FnMut(&[TableRow]) -> Result<(), String>,
) -> Result<bool, String> {
    let mut zero_real_sensitive_records = true;
    let regeneration_step = n_rows.max(tprof.row_count);
    let k = tprof.numeric_col_indices.len();
    let chol = cholesky_lower(&tprof.corr_matrix);
    let mut num_pos_map = vec![None; tprof.cols.len()];
    for (pos, &ci) in tprof.numeric_col_indices.iter().enumerate() {
        num_pos_map[ci] = Some(pos);
    }

    let cum_weights: Vec<Vec<f64>> = tprof
        .cols
        .iter()
        .map(|col| match &col.marginal {
            ColMarginal::Categorical { categories } => categories
                .iter()
                .scan(0.0, |acc, (_, w)| {
                    *acc += *w;
                    Some(*acc)
                })
                .collect(),
            _ => Vec::new(),
        })
        .collect();

    let links: Vec<Option<ParentLink<'_>>> = tprof
        .cols
        .iter()
        .map(|col| parent_link(tprof, col, fks, pk_pools))
        .collect();
    let mut fk_draws: Vec<Option<FkDraws>> = links
        .iter()
        .zip(&tprof.cols)
        .map(|(link, col)| {
            let null_rate = if col.nullable { col.null_rate } else { 0.0 };
            link.as_ref()
                .map(|link| FkDraws::new(link, n_rows, null_rate, rng))
        })
        .collect();
    let mut parent_rows: Vec<(&ParentLink<'_>, usize)> = Vec::new();

    let mut integer_draws: Vec<_> = tprof
        .cols
        .iter()
        .map(|col| {
            col.integer_bounds
                .filter(|_| col.unique && !col.is_key)
                .map(IntegerDraws::new)
        })
        .collect();

    let mut rows = Vec::with_capacity(n_rows.min(BATCH_SIZE));
    let mut indep = vec![0.0_f64; k];
    let mut corr_u = vec![0.5_f64; k];
    for row_idx in 0..n_rows {
        for value in &mut indep {
            *value = sample_std_normal(rng);
        }
        for i in 0..k {
            let mut z = 0.0;
            for j in 0..=i {
                z += chol[i][j] * indep[j];
            }
            corr_u[i] = norm_cdf(z).clamp(1e-6, 1.0 - 1e-6);
        }

        let mut cells = Vec::with_capacity(tprof.cols.len());
        for (ci, col) in tprof.cols.iter().enumerate() {
            if let (Some(link), Some(draws)) = (&links[ci], &mut fk_draws[ci]) {
                match draws.draw(rng) {
                    FkDraw::Null => {
                        cells.push(Val::OptNone);
                        continue;
                    }
                    FkDraw::Parent(idx) => {
                        cells.push(wrap_opt(link.keys[idx].clone(), col.nullable));
                        parent_rows.push((link, idx));
                        continue;
                    }
                    FkDraw::Unmatched => {}
                }
            } else if col.nullable && next_unit_f64(rng) < col.null_rate {
                cells.push(Val::OptNone);
                continue;
            }

            if col.is_key && col.unique && *unwrap_opt_ty(&col.ty) == ScalarTy::Int {
                cells.push(wrap_opt(
                    Val::Int(BigInt::from((row_idx + 1) as i64)),
                    col.nullable,
                ));
                continue;
            }

            let base_v = match &col.marginal {
                ColMarginal::Numeric { quantiles, .. } => {
                    let u = num_pos_map[ci].map_or_else(|| next_unit_f64(rng), |pos| corr_u[pos]);
                    if let Some(draws) = &mut integer_draws[ci] {
                        let value = draws.sample(quantiles, u).ok_or_else(|| {
                            format!(
                                "not enough distinct integers in the twin range for `{}.{}`",
                                tprof.name, col.name
                            )
                        })?;
                        Val::Int(BigInt::from(value))
                    } else {
                        let val_f = interp_quantiles(quantiles, u);
                        float_to_typed_val(val_f, unwrap_opt_ty(&col.ty))
                    }
                }
                ColMarginal::Categorical { categories } => {
                    let picked =
                        pick_weighted_category(categories, &cum_weights[ci], next_unit_f64(rng));
                    Val::Text(picked)
                }
                ColMarginal::TextFormat {
                    templates,
                    cumulative_shares,
                } => Val::Text(template_text(
                    templates,
                    cumulative_shares,
                    col.unique,
                    row_idx + 1,
                    rng,
                )),
                ColMarginal::SyntheticSensitive { kind, .. } => {
                    synthesize_sensitive_val(*kind, row_idx + 1, rng, unwrap_opt_ty(&col.ty))
                }
                ColMarginal::Temporal {
                    min_val,
                    max_val,
                    is_timestamp,
                    ..
                } => {
                    let span = max_val.abs_diff(*min_val);
                    let draw = rng.next_u64();
                    let offset = span.checked_add(1).map_or(draw, |len| draw % len);
                    let v = (*min_val as i128 + offset as i128) as i64;
                    if *is_timestamp {
                        Val::Timestamp(BigInt::from(v))
                    } else {
                        Val::Date(BigInt::from(v))
                    }
                }
                ColMarginal::Boolean { true_rate } => Val::Bool(next_unit_f64(rng) < *true_rate),
            };
            cells.push(wrap_opt(base_v, col.nullable));
        }
        for (link, idx) in parent_rows.drain(..) {
            for &(ci, vals) in &link.dependents {
                if integer_draws[ci].is_some() {
                    continue;
                }
                let nullable = tprof.cols[ci].nullable;
                match present(&vals[idx]) {
                    Some(v) => cells[ci] = wrap_opt(v.clone(), nullable),
                    None if nullable => cells[ci] = Val::OptNone,
                    None => {}
                }
            }
        }
        for (cell, col) in cells.iter_mut().zip(&tprof.cols) {
            let ColMarginal::SyntheticSensitive {
                kind,
                source_hashes,
                ..
            } = &col.marginal
            else {
                continue;
            };
            let mut attempt = 0;
            while present(cell).is_some_and(|v| source_hashes.holds(v)) {
                if attempt == REGENERATION_ATTEMPTS {
                    if matches!(source_hashes.0, CollisionIndex::Filter(_)) {
                        return Err("could not generate a value outside the sensitive source membership filter".to_string());
                    }
                    zero_real_sensitive_records = false;
                    break;
                }
                attempt += 1;
                *cell = wrap_opt(
                    synthesize_sensitive_val(
                        *kind,
                        row_idx + 1 + attempt * regeneration_step,
                        rng,
                        unwrap_opt_ty(&col.ty),
                    ),
                    col.nullable,
                );
            }
        }
        rows.push(TableRow {
            cells,
            group_meta: None,
        });
        if rows.len() == BATCH_SIZE {
            write_rows(&rows)?;
            rows.clear();
        }
    }
    if !rows.is_empty() {
        write_rows(&rows)?;
    }
    Ok(zero_real_sensitive_records)
}

fn wrap_opt(v: Val, nullable: bool) -> Val {
    if nullable {
        Val::OptSome(Box::new(v))
    } else {
        v
    }
}

fn unwrap_opt_ty(ty: &ScalarTy) -> &ScalarTy {
    match ty {
        ScalarTy::Option(inner) => inner,
        other => other,
    }
}

fn interp_quantiles(quantiles: &[f64], u: f64) -> f64 {
    if quantiles.is_empty() {
        return 0.0;
    }
    if quantiles.len() == 1 {
        return quantiles[0];
    }
    let pos = u.clamp(0.0, 1.0) * ((quantiles.len() - 1) as f64);
    let lo = pos.floor() as usize;
    let hi = pos.ceil() as usize;
    let frac = pos - (lo as f64);
    quantiles[lo] * (1.0 - frac) + quantiles[hi] * frac
}

fn float_to_typed_val(f: f64, ty: &ScalarTy) -> Val {
    match ty {
        ScalarTy::Int => Val::Int(BigInt::from(f.round() as i64)),
        ScalarTy::Decimal => {
            let cents = (f * 100.0).round() as i128;
            Val::Decimal(BigInt::from(cents) * BigInt::from(DEC_SCALE / 100))
        }
        ScalarTy::Float => Val::Float(Float64::from_f64(f)),
        _ => Val::Text(format!("{f:.2}")),
    }
}

fn pick_weighted_category(cats: &[(String, f64)], cum_weights: &[f64], u: f64) -> String {
    let idx = cum_weights
        .partition_point(|&acc| acc < u)
        .min(cats.len().saturating_sub(1));
    cats.get(idx)
        .map_or_else(|| "synthetic".to_string(), |(l, _)| l.clone())
}

fn template_text(
    templates: &[Vec<TemplateChar>],
    cumulative_shares: &[f64],
    unique: bool,
    row_number: usize,
    rng: &mut DeterministicRng,
) -> String {
    let template = |i: usize| templates.get(i).map_or(&[][..], Vec::as_slice);
    if !unique {
        let u = next_unit_f64(rng);
        let picked = cumulative_shares
            .partition_point(|&share| share < u)
            .min(templates.len().saturating_sub(1));
        return fill_template(template(picked), |radix| rng.next_u64() % radix);
    }
    let mut rest = row_number as u64;
    let mut text = fill_template(template(0), |radix| {
        let digit = rest % radix;
        rest /= radix;
        digit
    });
    if rest > 0 {
        text.push_str(&row_number.to_string());
    }
    text
}

fn fill_template(template: &[TemplateChar], mut pick: impl FnMut(u64) -> u64) -> String {
    let mut chars: Vec<char> = template
        .iter()
        .rev()
        .map(|&slot| {
            let (first, radix) = match slot {
                TemplateChar::Digit => (b'0', 10),
                TemplateChar::Upper => (b'A', 26),
                TemplateChar::Lower => (b'a', 26),
                TemplateChar::Literal(ch) => return ch,
            };
            char::from(first + pick(radix) as u8)
        })
        .collect();
    chars.reverse();
    chars.into_iter().collect()
}

const REGENERATION_ATTEMPTS: usize = 16;

fn infer_sensitive_synth_kind(col_name: &str, tags: &[String]) -> SensitiveSynthKind {
    let lower = col_name.to_ascii_lowercase();
    if tags.iter().any(|t| t == "secret") || lower.contains("token") || lower.contains("secret") {
        SensitiveSynthKind::SecretToken
    } else if tags.iter().any(|t| t == "financial") || lower.contains("card") {
        SensitiveSynthKind::CreditCard
    } else if lower.contains("email") {
        SensitiveSynthKind::Email
    } else if lower.contains("phone") || lower.contains("mobile") {
        SensitiveSynthKind::Phone
    } else if lower.contains("ssn") {
        SensitiveSynthKind::Ssn
    } else if lower.contains("name") {
        SensitiveSynthKind::PersonName
    } else if lower.contains("id") || lower == "sid" {
        SensitiveSynthKind::IdCode
    } else {
        SensitiveSynthKind::GenericText
    }
}

fn synthesize_sensitive_val(
    kind: SensitiveSynthKind,
    seq: usize,
    rng: &mut DeterministicRng,
    ty: &ScalarTy,
) -> Val {
    if matches!(ty, ScalarTy::Int) {
        return Val::Int(BigInt::from(900_000 + seq as i64));
    }
    let r = (rng.next_u64() % 9000) + 1000;
    let s = match kind {
        SensitiveSynthKind::Email => format!("synth_user_{seq}_{r}@example.invalid"),
        SensitiveSynthKind::Phone => format!("+1-555-010-{r:04}"),
        SensitiveSynthKind::Ssn => format!("900-00-{r:04}"),
        SensitiveSynthKind::PersonName => format!("Synthetic Person {seq}"),
        SensitiveSynthKind::CreditCard => format!("4000-0000-0000-{r:04}"),
        SensitiveSynthKind::SecretToken => format!("synth_fake_tok_{seq:06}_{r:04}"),
        SensitiveSynthKind::IdCode => format!("SYNTH-ID-{seq:06}"),
        SensitiveSynthKind::GenericText => format!("synth_redacted_{seq}_{r}"),
    };
    Val::Text(s)
}

fn noise_unit() -> Result<f64, String> {
    let mut raw = [0u8; 8];
    os_random_bytes(&mut raw)?;
    // Exactly representable midpoints in (0, 1), including at both ends.
    let bits = u64::from_le_bytes(raw) >> 12;
    Ok(((bits as f64) + 0.5) / ((1u64 << 52) as f64))
}

fn next_unit_f64(rng: &mut DeterministicRng) -> f64 {
    let bits = rng.next_u64() >> 11;
    ((bits as f64) + 0.5) / ((1u64 << 53) as f64)
}

fn sample_std_normal(rng: &mut DeterministicRng) -> f64 {
    let u1 = next_unit_f64(rng).clamp(1e-12, 1.0 - 1e-12);
    let u2 = next_unit_f64(rng);
    (-2.0 * u1.ln()).sqrt() * (2.0 * PI * u2).cos()
}

fn noise_scale(sensitivity: f64, budget: f64, n: usize) -> Result<f64, String> {
    let scale = (sensitivity / (n as f64)) / budget;
    // The largest magnitude inverse-CDF variate from noise_unit() is less than 37.
    if (f64::MIN_POSITIVE..=(f64::MAX / 37.0)).contains(&scale) {
        Ok(scale)
    } else {
        Err("twin noise scale is outside the supported finite range".to_string())
    }
}

fn sample_laplace(scale: f64) -> Result<f64, String> {
    let u = noise_unit()? - 0.5;
    Ok(-scale * u.signum() * (-2.0 * u.abs()).ln_1p())
}

fn sample_discrete_laplace(scale: f64) -> Result<i64, String> {
    // Difference of independent geometric draws. Use log(p) = -1/scale
    // directly, avoiding a probability rounded to 0 or 1.
    let g1 = (-noise_unit()?.ln() * scale).floor();
    let g2 = (-noise_unit()?.ln() * scale).floor();
    Ok((g1 - g2) as i64)
}

fn norm_cdf(z: f64) -> f64 {
    let x = z / std::f64::consts::SQRT_2;
    let sign = if x < 0.0 { -1.0 } else { 1.0 };
    let ax = x.abs();
    let t = 1.0 / (1.0 + 0.327_591_1 * ax);
    let poly = (((((1.061_405_429 * t - 1.453_152_027) * t) + 1.421_413_741) * t - 0.284_496_736)
        * t
        + 0.254_829_592)
        * t;
    let erf = sign * (1.0 - poly * (-ax * ax).exp());
    0.5 * (1.0 + erf)
}

fn norm_inv_cdf(p: f64) -> f64 {
    let p = p.clamp(1e-9, 1.0 - 1e-9);
    const A: [f64; 6] = [
        -3.969_683_028_665_376e1,
        2.209_460_984_245_205e2,
        -2.759_285_104_469_687e2,
        1.383_577_518_672_69e2,
        -3.066_479_806_614_716e1,
        2.506_628_277_459_239e0,
    ];
    const B: [f64; 5] = [
        -5.447_609_879_822_406e1,
        1.615_858_368_580_409e2,
        -1.556_989_798_598_866e2,
        6.680_131_188_771_972e1,
        -1.328_068_155_288_572e1,
    ];
    const C: [f64; 6] = [
        -7.784_894_002_430_293e-3,
        -3.223_964_580_411_365e-1,
        -2.400_758_277_161_838e0,
        -2.549_732_539_343_734e0,
        4.374_664_141_464_968e0,
        2.938_163_982_698_783e0,
    ];
    const D: [f64; 4] = [
        7.784_695_709_041_462e-3,
        3.224_671_290_700_398e-1,
        2.445_134_137_142_996e0,
        3.754_408_661_907_416e0,
    ];
    let p_low = 0.024_25;
    let p_high = 1.0 - p_low;
    if p < p_low {
        let q = (-2.0 * p.ln()).sqrt();
        (((((C[0] * q + C[1]) * q + C[2]) * q + C[3]) * q + C[4]) * q + C[5])
            / ((((D[0] * q + D[1]) * q + D[2]) * q + D[3]) * q + 1.0)
    } else if p <= p_high {
        let q = p - 0.5;
        let r = q * q;
        (((((A[0] * r + A[1]) * r + A[2]) * r + A[3]) * r + A[4]) * r + A[5]) * q
            / (((((B[0] * r + B[1]) * r + B[2]) * r + B[3]) * r + B[4]) * r + 1.0)
    } else {
        let q = (-2.0 * (1.0 - p).ln()).sqrt();
        -(((((C[0] * q + C[1]) * q + C[2]) * q + C[3]) * q + C[4]) * q + C[5])
            / ((((D[0] * q + D[1]) * q + D[2]) * q + D[3]) * q + 1.0)
    }
}

fn write_twin_sqlite(
    partial: &Path,
    tables: &[&TableTwinProfile],
    generator: &mut TwinGenerator<'_>,
) -> Result<Vec<usize>, String> {
    let path = partial.to_str().ok_or("SQLite twin path is not UTF-8")?;
    let conn =
        SqliteConn::open_path(path, SqliteOpenMode::ReadWriteCreate).map_err(|e| e.to_string())?;
    conn.execute_batch(
        "PRAGMA journal_mode=OFF; PRAGMA synchronous=OFF; PRAGMA cache_size=-4096; BEGIN TRANSACTION;",
    )
    .map_err(|e| e.to_string())?;
    let mut row_counts = Vec::with_capacity(tables.len());
    for tprof in tables {
        let col_defs: Vec<String> = tprof
            .cols
            .iter()
            .map(|c| {
                let sql_ty = match unwrap_opt_ty(&c.ty) {
                    ScalarTy::Int => "INTEGER",
                    ScalarTy::Bool => "BOOLEAN",
                    ScalarTy::Date => "DATE",
                    ScalarTy::Timestamp => "TIMESTAMP",
                    ScalarTy::Decimal => "DECIMAL_TEXT",
                    ScalarTy::Float => "REAL",
                    ScalarTy::Bytes => "BLOB",
                    _ => "TEXT",
                };
                let not_null = if c.ty.is_option() { "" } else { " NOT NULL" };
                format!("{} {sql_ty}{not_null}", quote_sql_ident(&c.name))
            })
            .collect();
        let create = format!(
            "CREATE TABLE {} ({});",
            quote_sql_ident(&tprof.name),
            col_defs.join(", ")
        );
        conn.execute_batch(&create).map_err(|e| e.to_string())?;
        let placeholders = vec!["?"; tprof.cols.len()].join(", ");
        let insert = format!(
            "INSERT INTO {} VALUES ({placeholders})",
            quote_sql_ident(&tprof.name)
        );
        let mut stmt = conn.prepare(&insert).map_err(|e| e.to_string())?;
        row_counts.push(generator.table(tprof, |rows| {
            for row in rows {
                for (ci, cell) in row.cells.iter().enumerate() {
                    bind_sqlite_val(&mut stmt, (ci + 1) as i32, cell)?;
                }
                while stmt.step().map_err(|e| e.to_string())? == crate::ffi::StepResult::Row {}
                stmt.reset().map_err(|e| e.to_string())?;
            }
            Ok(())
        })?);
    }
    conn.execute_batch("COMMIT;").map_err(|e| e.to_string())?;
    File::open(partial)
        .and_then(|f| f.sync_all())
        .map_err(|e| e.to_string())?;
    Ok(row_counts)
}

fn sha256_file(path: &Path) -> Result<String, String> {
    let io_err = |e: std::io::Error| format!("{}: {e}", path.display());
    let mut file = File::open(path).map_err(io_err)?;
    let mut hasher = Sha256::new();
    let mut buf = vec![0u8; 64 * 1024];
    loop {
        let n = file.read(&mut buf).map_err(io_err)?;
        if n == 0 {
            return Ok(to_hex_lower(&hasher.finalize()));
        }
        hasher.update(&buf[..n]);
    }
}

fn bind_sqlite_val(stmt: &mut crate::ffi::SqliteStmt, idx: i32, v: &Val) -> Result<(), String> {
    match v {
        Val::OptNone | Val::Unit => stmt.bind_null(idx).map_err(|e| e.to_string()),
        Val::OptSome(inner) => bind_sqlite_val(stmt, idx, inner),
        Val::Bool(b) => stmt
            .bind_int64(idx, i64::from(*b))
            .map_err(|e| e.to_string()),
        Val::Int(n) => stmt
            .bind_int64(idx, n.to_i64().unwrap_or(0))
            .map_err(|e| e.to_string()),
        Val::Date(n) => stmt
            .bind_text(idx, &format_iso_date(n.to_i64().unwrap_or(0)))
            .map_err(|e| e.to_string()),
        Val::Timestamp(n) => stmt
            .bind_text(idx, &format_iso_timestamp(n.to_i64().unwrap_or(0)))
            .map_err(|e| e.to_string()),
        Val::Float(f) => stmt.bind_double(idx, f.to_f64()).map_err(|e| e.to_string()),
        Val::Decimal(d) => stmt
            .bind_text(idx, &render_decimal(d))
            .map_err(|e| e.to_string()),
        Val::Text(s) => stmt.bind_text(idx, s).map_err(|e| e.to_string()),
        Val::Bytes(b) => stmt.bind_blob(idx, b).map_err(|e| e.to_string()),
        other => stmt
            .bind_text(idx, &render_public_val(other))
            .map_err(|e| e.to_string()),
    }
}

fn write_twin_csv(
    partial: &Path,
    tprof: &TableTwinProfile,
    generator: &mut TwinGenerator<'_>,
) -> Result<(usize, String), String> {
    let io_err = |e: std::io::Error| format!("{}: {e}", partial.display());
    let mut file = BufWriter::new(File::create(partial).map_err(io_err)?);
    let mut hasher = Sha256::new();
    let mut write = |text: String| {
        hasher.update(text.as_bytes());
        file.write_all(text.as_bytes()).map_err(io_err)
    };
    let mut header = String::new();
    push_csv_line(
        &mut header,
        tprof
            .cols
            .iter()
            .map(|c| sanitize_csv_formula_cell(&c.name)),
    );
    write(header)?;
    let rows = generator.table(tprof, |rows| {
        let mut text = String::new();
        for row in rows {
            push_csv_line(
                &mut text,
                row.cells.iter().map(|cell| match present(cell) {
                    Some(Val::Text(s)) => sanitize_csv_formula_cell(s),
                    _ => Cow::Owned(render_csv_cell(cell)),
                }),
            );
        }
        write(text)
    })?;
    file.flush().map_err(io_err)?;
    Ok((rows, to_hex_lower(&hasher.finalize())))
}

fn push_csv_line<'a>(out: &mut String, fields: impl Iterator<Item = Cow<'a, str>>) {
    for (i, field) in fields.enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_csv_escaped(out, &field, b',');
    }
    out.push('\n');
}

fn write_twin_parquet(
    partial: &Path,
    tprof: &TableTwinProfile,
    generator: &mut TwinGenerator<'_>,
) -> Result<(usize, String), String> {
    let cols: Vec<ColSpec> = tprof
        .cols
        .iter()
        .map(|c| ColSpec {
            name: c.name.clone(),
            ty: c.ty.clone(),
            tags: TagSet::of_list(c.tags.clone()),
            bucketed: false,
            agg_kind: AggKind::Raw,
        })
        .collect();
    let mut batches = Vec::new();
    let rows = generator.table(tprof, |rows| {
        batches.push(Batch {
            cols: cols
                .iter()
                .enumerate()
                .map(|(ci, spec)| Column::from_table_rows(spec.clone(), rows, ci))
                .collect(),
            len: rows.len(),
            selection: None,
            group_meta: None,
        });
        Ok(())
    })?;
    let bytes = write_parquet_vm_table_bytes_with_options(
        &VmTable { cols, batches },
        ParquetWriteOptions {
            compression: ParquetCompression::Uncompressed,
            ..ParquetWriteOptions::default()
        },
    )?;
    fs::write(partial, &bytes).map_err(|e| format!("{}: {e}", partial.display()))?;
    Ok((rows, to_hex_lower(&sha256_bytes(&bytes))))
}

fn build_twin_manifest_json(
    profile: &TwinProfile,
    tables: &[(&TableTwinProfile, usize)],
    artifacts: &[(String, String)],
    opts: &TwinSynthOpts,
    zero_real_sensitive_records: bool,
) -> String {
    let tables_json: Vec<JsonValue> = tables
        .iter()
        .map(|(prof, rows)| {
            let sens_cols: Vec<JsonValue> = prof
                .cols
                .iter()
                .filter(|c| !c.tags.is_empty())
                .map(|c| JsonValue::Str(c.name.clone()))
                .collect();
            JsonValue::Object(vec![
                ("name".to_string(), JsonValue::Str(prof.name.clone())),
                ("rows".to_string(), JsonValue::Number(rows.to_string())),
                (
                    "cols".to_string(),
                    JsonValue::Number(prof.cols.len().to_string()),
                ),
                (
                    "synthesized_sensitive_cols".to_string(),
                    JsonValue::Array(sens_cols),
                ),
            ])
        })
        .collect();
    let artifacts_json: Vec<JsonValue> = artifacts
        .iter()
        .map(|(p, h)| {
            JsonValue::Object(vec![
                ("path".to_string(), JsonValue::Str(p.clone())),
                ("sha256".to_string(), JsonValue::Str(h.clone())),
            ])
        })
        .collect();
    let mut fields = vec![
        (
            "schema_version".to_string(),
            JsonValue::Str("dana.twin.v1".to_string()),
        ),
        (
            "zero_real_sensitive_records".to_string(),
            JsonValue::Bool(zero_real_sensitive_records),
        ),
        (
            "min_group_size".to_string(),
            JsonValue::Number(profile.min_group_size.to_string()),
        ),
        ("tables".to_string(), JsonValue::Array(tables_json)),
        ("artifacts".to_string(), JsonValue::Array(artifacts_json)),
    ];
    if let Some(sample) = profile.profile_sample_rows {
        fields.push((
            "profile_sample_rows".to_string(),
            JsonValue::Number(sample.to_string()),
        ));
    }
    if let Some(eps) = profile.epsilon {
        fields.push((
            "noise_source".to_string(),
            JsonValue::Str("openssl-csprng".to_string()),
        ));
        fields.push(("epsilon".to_string(), JsonValue::Number(eps.to_string())));
    } else {
        fields.push(("seed".to_string(), JsonValue::Number(opts.seed.to_string())));
    }
    format!("{}\n", to_json_compact(&JsonValue::Object(fields)))
}

/// Load all tables from a SQLite/Postgres URI or a list of instant source specs for `dana twin`.
///
/// # Errors
/// Returns an error string if DB introspection or source loading fails.
pub fn load_twin_sources(
    db_uri: Option<&str>,
    source_specs: &[String],
    base_dir: &Path,
) -> Result<Vec<(String, Arc<VmTable>)>, String> {
    collect_twin_sources(db_uri, source_specs, |spec, _| {
        load_instant_source(spec, base_dir, &InstantLoadOpts::default())
    })
}

pub(crate) fn load_twin_profile(
    db_uri: Option<&str>,
    source_specs: &[String],
    base_dir: &Path,
    opts: &TwinExtractOpts,
) -> Result<TwinProfile, String> {
    let mut keys = HashMap::new();
    let sources = collect_twin_sources(db_uri, source_specs, |spec, table| {
        let mut cols = Vec::new();
        let loaded = load_instant_twin_source(spec, base_dir, &mut cols)?;
        if !cols.is_empty() {
            let name =
                table.map_or_else(|| loaded.schema_name.to_ascii_lowercase(), str::to_string);
            keys.insert(name, cols);
        }
        Ok(loaded)
    })?;
    let mut profile = extract_multi_table_profile(&sources, opts)?;
    for table in &mut profile.tables {
        if let Some(cols) = keys.get(&table.name) {
            for col in &mut table.cols {
                col.is_key |= cols.contains(&col.name);
            }
        }
    }
    Ok(profile)
}

fn collect_twin_sources(
    db_uri: Option<&str>,
    source_specs: &[String],
    mut load: impl FnMut(&str, Option<&str>) -> Result<crate::formats::glob::LoadedSource, String>,
) -> Result<Vec<(String, Arc<VmTable>)>, String> {
    let mut out = Vec::new();
    if let Some(uri) = db_uri {
        let mut conn = open_connection(uri).map_err(|e| e.to_string())?;
        let locked = conn
            .introspect_schema("TwinSrc")
            .map_err(|e| e.to_string())?;
        drop(conn);
        for tbl in locked.tables {
            let spec = format!("{uri}::{}", tbl.name);
            let loaded = load(&spec, Some(&tbl.name))?;
            out.push((tbl.name, loaded.table));
        }
    }
    for spec in source_specs {
        let loaded = load(spec, None)?;
        let tname = loaded.schema_name.to_ascii_lowercase();
        out.push((tname, loaded.table));
    }
    if out.is_empty() {
        return Err("no source tables provided (pass `--db URI` or `--from PATH`)".to_string());
    }
    Ok(out)
}

fn collision_bits(text: &str, words: usize) -> [usize; 4] {
    use crate::vm::key::FastHasher;
    use std::hash::Hasher;

    let mut hash = FastHasher::new();
    hash.write(text.as_bytes());
    let h = hash.finish_u64();
    let step = h.rotate_left(31) | 1;
    std::array::from_fn(|i| (h.wrapping_add(step.wrapping_mul(i as u64)) as usize) % (words * 64))
}

enum DigitWidth {
    Unknown,
    Fixed(usize),
    Mixed,
}

struct SourceColumnStats {
    nulls: usize,
    last_int: Option<i64>,
    integer_bounds: Option<(i64, i64)>,
    ascending: bool,
    descending: bool,
    collision_filter: Option<Vec<u64>>,
    digits: DigitWidth,
}

impl SourceColumnStats {
    fn visit(&mut self, column: &Column) {
        use crate::vm::batch::ColumnData;
        let valid = |row| {
            column
                .validity
                .as_ref()
                .is_none_or(|bitmap| bitmap.is_valid(row))
        };
        self.nulls += column
            .validity
            .as_ref()
            .map_or(0, |bm| column.data.len() - bm.count_valid());
        if let ColumnData::Int(values) = &column.data
            && (self.collision_filter.is_none() || self.ascending || self.descending)
        {
            for (_, &value) in values.iter().enumerate().filter(|(row, _)| valid(*row)) {
                if self.collision_filter.is_none() {
                    extend_integer_bounds(&mut self.integer_bounds, value);
                }
                if let Some(last) = self.last_int {
                    self.ascending &= last < value;
                    self.descending &= last > value;
                }
                self.last_int = Some(value);
            }
        }
        if !matches!(self.digits, DigitWidth::Mixed) {
            for row in (0..column.data.len()).filter(|&r| valid(r)) {
                let Some(text) = column.data.text_at(row) else {
                    self.digits = DigitWidth::Mixed;
                    break;
                };
                let width = text.len();
                if width == 0
                    || !text.as_bytes().iter().all(u8::is_ascii_digit)
                    || matches!(self.digits, DigitWidth::Fixed(n) if n != width)
                {
                    self.digits = DigitWidth::Mixed;
                    break;
                }
                self.digits = DigitWidth::Fixed(width);
            }
        }
        if let Some(filter) = self.collision_filter.as_mut() {
            for row in (0..column.data.len()).filter(|&r| valid(r)) {
                let indexes = if let Some(text) = column.data.text_at(row) {
                    collision_bits(text, filter.len())
                } else {
                    let value = column.data.get_raw_val(row);
                    let text = render_public_val(&value);
                    collision_bits(&text, filter.len())
                };
                for i in indexes {
                    filter[i / 64] |= 1 << (i % 64);
                }
            }
        }
    }
}

pub(crate) fn extract_streamed_csv_twin(
    spec: &str,
    base: &Path,
    opts: &TwinExtractOpts,
    sample_seed: u64,
) -> Option<Result<TwinProfile, String>> {
    use crate::formats::glob::{large_csv_source, load_csv_preview, visit_inferred_csv};

    if opts.epsilon.is_some() || !opts.explicit_fks.is_empty() || !large_csv_source(spec, base) {
        return None;
    }
    Some((|| {
        let (source, total) = load_csv_preview(spec, base, &InstantLoadOpts::default(), 0)
            .ok_or_else(|| "could not infer the CSV source".to_string())??;
        let cols = &source.table.cols;
        let tagged = cols.iter().filter(|c| !c.tags.is_empty()).count().max(1);
        let words = (1048576 / tagged).max(1);
        let mut stats: Vec<_> = cols
            .iter()
            .map(|c| SourceColumnStats {
                nulls: 0,
                last_int: None,
                integer_bounds: None,
                ascending: true,
                descending: true,
                collision_filter: (!c.tags.is_empty()).then(|| vec![0; words]),
                digits: if c.tags.is_empty() && *unwrap_opt_ty(&c.ty) == ScalarTy::Text {
                    DigitWidth::Unknown
                } else {
                    DigitWidth::Mixed
                },
            })
            .collect();
        let file_size = match &source.kind {
            crate::formats::glob::SourceKind::SingleFile(path) => {
                fs::metadata(path).map_err(|e| e.to_string())?.len() as usize
            }
            _ => 0,
        };
        let average_bytes = file_size.div_ceil(total.max(1)).max(1);
        let sample_limit = (131072 / cols.len().max(1))
            .clamp(1, 16384)
            .min((4 * 1024 * 1024 / average_bytes).max(1));
        let stride = total.div_ceil(sample_limit).max(1);
        let mut rng = DeterministicRng::seed_from_u64(sample_seed ^ 0x91c9_642b_3ea8_5e7d);
        let mut stratum = 0;
        let mut next = (rng.next_u64() as usize) % stride.min(total.max(1));
        let mut seen = 0;
        let mut sample = Vec::new();

        visit_inferred_csv(&source, Some(4), |table| {
            for mut batch in table.batches {
                for (state, column) in stats.iter_mut().zip(&batch.cols) {
                    state.visit(column);
                }
                let end = seen + batch.len;
                let mut selection = Vec::new();
                while next < end {
                    selection.push((next - seen) as u16);
                    stratum += stride;
                    next = if stratum < total {
                        stratum + (rng.next_u64() as usize) % stride.min(total - stratum)
                    } else {
                        usize::MAX
                    };
                }
                seen = end;
                if !selection.is_empty() {
                    batch.selection = Some(selection);
                    sample.push(batch.compact());
                }
            }
            Ok(())
        })?;
        if seen != total {
            return Err("CSV row count changed while building the twin profile".to_string());
        }
        let sampled = VmTable {
            cols: cols.clone(),
            batches: sample,
        };
        let mut profile = extract_multi_table_profile(
            &[(source.schema_name.to_ascii_lowercase(), Arc::new(sampled))],
            opts,
        )?;
        let table = profile
            .tables
            .first_mut()
            .ok_or_else(|| "missing twin table".to_string())?;
        profile.profile_sample_rows = Some(table.row_count);
        table.row_count = total;
        for (col, stat) in table.cols.iter_mut().zip(stats) {
            col.null_rate = stat.nulls as f64 / total.max(1) as f64;
            let candidate = col.unique && stat.last_int.is_some();
            col.unique = total >= 2
                && stat.nulls == 0
                && stat.last_int.is_some()
                && (stat.ascending
                    || stat.descending
                    || candidate && unique_csv_integer(&source, &col.name)?);
            col.integer_bounds = stat.integer_bounds.filter(|_| col.unique);
            col.is_key =
                id_column_name(&col.name) || dense_integer_range(stat.integer_bounds, total);
            if let DigitWidth::Fixed(width) = stat.digits
                && total - stat.nulls >= opts.min_group_size.max(2)
            {
                col.marginal = ColMarginal::TextFormat {
                    templates: vec![vec![TemplateChar::Digit; width]],
                    cumulative_shares: vec![1.0],
                };
            }
            match &mut col.marginal {
                ColMarginal::SyntheticSensitive { source_hashes, .. } => {
                    if let Some(filter) = stat.collision_filter {
                        *source_hashes = SourceHashes(CollisionIndex::Filter(filter));
                    }
                }
                ColMarginal::TextFormat { templates, .. } => {
                    for template in templates {
                        for slot in template {
                            if let TemplateChar::Literal(ch) = *slot {
                                *slot = char_class(ch);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(profile)
    })())
}

fn unique_csv_integer(
    source: &crate::formats::glob::LoadedSource,
    key: &str,
) -> Result<bool, String> {
    use crate::core::syntax::SortDir;
    use crate::vm::batch::ColumnData;
    use crate::vm::ops::{OpExecConfig, VmMode};
    use crate::vm::spill::ExternalSorter;

    let idx = source
        .table
        .find_col_idx(key)
        .ok_or_else(|| "missing twin key column".to_string())?;
    let key = [key.to_string()];
    let cfg = OpExecConfig {
        batch_size: BATCH_SIZE,
        parallel_threshold_rows: usize::MAX,
        max_threads: Some(1),
        mode: VmMode::ExecSurface,
        pseudonymize_mode: Default::default(),
    };
    let mut sorter = ExternalSorter::new(
        vec![source.table.cols[idx].clone()],
        &[(key[0].clone(), SortDir::Asc)],
        None,
        cfg,
        2 * 1024 * 1024,
    );
    crate::formats::glob::visit_projected_csv(source, &key, Some(4), |table| {
        sorter.push(table.batches).map_err(|e| e.to_string())
    })?;
    let mut last = None;
    let mut unique = true;
    sorter
        .finish_into(|batch| {
            let column = &batch.cols[0];
            if column
                .validity
                .as_ref()
                .is_some_and(|b| b.count_valid() != batch.len)
            {
                unique = false;
            }
            if let ColumnData::Int(values) = &column.data {
                unique &=
                    last != values.first().copied() && values.windows(2).all(|v| v[0] != v[1]);
                last = values.last().copied();
            }
            Ok(())
        })
        .map_err(|e| e.to_string())?;
    Ok(unique)
}
