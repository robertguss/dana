//! Aggregate-only multi-table Gaussian-copula synthetic twin extractor & synthesizer (`dana twin`).
//!
//! Reads source tables strictly via `dana.policy`-compliant aggregates (`min_group_size` + optional
//! Laplace DP noise) — never copying raw sensitive rows into the extracted [`TwinProfile`] or
//! synthesized output — and preserves cross-column correlations via pure-Rust Cholesky Gaussian
//! copulas and multi-table foreign-key referential integrity.

use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::f64::consts::PI;
use std::fs::{self, File};
use std::io::{BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::core::bigint::{BigInt, DEC_SCALE};
use crate::core::syntax::{AggKind, ColSpec, Float64, ScalarTy, TagSet};
use crate::db::{open_connection, quote_sql_ident};
use crate::ffi::sqlite::{SqliteConn, SqliteOpenMode};
use crate::formats::crypto::{Sha256, sha256 as sha256_bytes, to_hex_lower};
use crate::formats::csv::{push_csv_escaped, render_csv_cell, sanitize_csv_formula_cell};
use crate::formats::fake::DeterministicRng;
use crate::formats::glob::{InstantLoadOpts, load_instant_source};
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
    pub seed: u64,
    pub explicit_fks: Vec<FkSpec>,
}

impl Default for TwinExtractOpts {
    fn default() -> Self {
        Self {
            min_group_size: 5,
            epsilon: None,
            seed: 42,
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
#[must_use]
pub fn extract_multi_table_profile(
    sources: &[(String, Arc<VmTable>)],
    opts: &TwinExtractOpts,
) -> TwinProfile {
    let min_k = opts.min_group_size.max(2);
    let mut rng = if opts.epsilon.is_some() {
        NoiseRng::Csprng
    } else {
        NoiseRng::Deterministic(DeterministicRng::seed_from_u64(
            opts.seed ^ 0x51a7_c0de_f00d_beef,
        ))
    };
    let mut tables = Vec::with_capacity(sources.len());
    for (name, tv) in sources {
        tables.push(extract_table_profile(
            name,
            tv,
            min_k,
            opts.epsilon,
            &mut rng,
        ));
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

    TwinProfile {
        min_group_size: min_k,
        epsilon: opts.epsilon,
        tables,
        foreign_keys,
        profile_sample_rows: None,
    }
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
    epsilon: Option<f64>,
    rng: &mut NoiseRng,
) -> TableTwinProfile {
    let n = tv.total_rows();
    let mut cols = Vec::with_capacity(tv.cols.len());
    let mut numeric_col_indices = Vec::new();
    let mut numeric_series: Vec<Vec<Option<f64>>> = Vec::new();

    let public_col_count = tv.cols.iter().filter(|c| c.tags.is_empty()).count().max(1);
    let eps_col = epsilon.map(|eps| (eps / (public_col_count as f64)).max(1e-6));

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
                let eps_null = (ec * 0.15).max(1e-6);
                (raw + sample_snapping_laplace(rng, 1.0 / (eps_null * (n.max(1) as f64)), 0.0, 1.0))
                    .clamp(0.0, 1.0)
            } else {
                raw
            }
        };
        let unique = n >= 2 && distinct;

        let base_ty = unwrap_opt_ty(&col.ty);
        let eps_body = eps_col.map(|ec| (ec * 0.85).max(1e-6));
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
                        let f = unwrap_numeric_float(&v).filter(|x| x.is_finite());
                        series.push(f);
                        if let Some(x) = f {
                            vals.push(x);
                        }
                    }
                    numeric_col_indices.push(ci);
                    numeric_series.push(series);
                    build_numeric_marginal(&mut vals, eps_body, rng)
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
                        (raw_rate
                            + sample_snapping_laplace(rng, 1.0 / (eb * (total as f64)), 0.0, 1.0))
                        .clamp(0.0, 1.0)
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
                            let wd = (day + 4).rem_euclid(7) as usize;
                            wk[wd] += 1.0;
                        }
                    }
                    vals.sort_unstable();
                    let true_min = vals.first().copied().unwrap_or(20_000);
                    let true_max = vals.last().copied().unwrap_or(true_min + 30);
                    let (min_val, max_val) = match eps_body {
                        Some(eb) if !vals.is_empty() => {
                            let clip_idx = if vals.len() >= 10 {
                                (vals.len() / 20).max(1)
                            } else {
                                0
                            };
                            let clip_lo = vals[clip_idx];
                            let clip_hi = vals[vals.len() - 1 - clip_idx];
                            let span = (clip_hi.saturating_sub(clip_lo) as f64).max(1.0);
                            let eps_bound = (eb * 0.5).max(1e-6);
                            let scale = (span / (eps_bound * (vals.len() as f64))).max(1.0);
                            let mut lo =
                                clip_lo.saturating_add(sample_discrete_laplace(rng, scale));
                            let mut hi =
                                clip_hi.saturating_add(sample_discrete_laplace(rng, scale));
                            if true_min < true_max && lo == true_min {
                                let nudge = sample_discrete_laplace(rng, scale).abs().max(1);
                                lo = lo.saturating_add(nudge);
                            }
                            if true_min < true_max && hi == true_max {
                                let nudge = sample_discrete_laplace(rng, scale).abs().max(1);
                                hi = hi.saturating_sub(nudge);
                            }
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
                _ => text_marginal(tv, ci, &col.name, min_k, eps_body, rng),
            }
        };

        cols.push(ColTwinProfile {
            name: col.name.clone(),
            ty: col.ty.clone(),
            tags,
            nullable,
            null_rate,
            unique,
            marginal,
        });
    }

    let corr_matrix = compute_gaussian_copula_corr(&numeric_series, n);

    TableTwinProfile {
        name: name.to_string(),
        row_count: n,
        cols,
        numeric_col_indices,
        corr_matrix,
    }
}

fn noisy_count(cnt: usize, epsilon: Option<f64>, rng: &mut NoiseRng) -> f64 {
    if let Some(eps) = epsilon {
        let noisy = (cnt as i64).saturating_add(sample_discrete_laplace(rng, 1.0 / eps.max(1e-6)));
        (noisy.max(1)) as f64
    } else {
        cnt as f64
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
    rng: &mut NoiseRng,
) -> ColMarginal {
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
            kept.push((k.clone(), noisy_count(cnt, epsilon, rng)));
        } else {
            suppressed += cnt;
        }
    }
    if kept.is_empty()
        && let Some(format) = text_format(&counts, min_k, epsilon, rng)
    {
        return format;
    }
    if suppressed > 0 && kept.is_empty() {
        kept.push((format!("synthetic_{col_name}_value"), suppressed as f64));
    } else if suppressed >= min_k {
        kept.push(("_other".to_string(), suppressed as f64));
    }
    normalize_weights(&mut kept);
    ColMarginal::Categorical { categories: kept }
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
    rng: &mut NoiseRng,
) -> Option<ColMarginal> {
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
        .map(|(rows, template)| (template, noisy_count(rows, epsilon, rng)))
        .collect();
    if weighted.is_empty() {
        return None;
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
    Some(ColMarginal::TextFormat {
        templates,
        cumulative_shares,
    })
}

fn build_numeric_marginal(
    vals: &mut [f64],
    epsilon: Option<f64>,
    rng: &mut NoiseRng,
) -> ColMarginal {
    if vals.is_empty() {
        return ColMarginal::Numeric {
            min: 0.0,
            max: 1.0,
            mean: 0.5,
            stddev: 0.25,
            quantiles: vec![0.0, 1.0],
        };
    }
    vals.sort_by(f64::total_cmp);
    let n = vals.len();
    let true_min = vals[0];
    let true_max = vals[n - 1];
    let raw_mean = vals.iter().sum::<f64>() / (n as f64);
    let var = vals.iter().map(|v| (v - raw_mean).powi(2)).sum::<f64>() / (n.max(1) as f64);
    let stddev = var.sqrt();

    let (min, max, clip_lo, clip_hi, span) = if let Some(eb) = epsilon {
        let clip_idx = if n >= 20 { n / 20 } else { 0 };
        let c_lo = vals[clip_idx];
        let c_hi = vals[n - 1 - clip_idx];
        let c_span = (c_hi - c_lo).abs().max(1e-9);
        let eps_bound = (eb * (0.125 / 0.85)).max(1e-6);
        let scale = c_span / (eps_bound * (n as f64));
        let lo = c_lo + sample_snapping_laplace(rng, scale, -c_span, c_span);
        let hi = c_hi + sample_snapping_laplace(rng, scale, -c_span, c_span);
        let ord_lo = lo.min(hi);
        let ord_hi = lo.max(hi).max(ord_lo + 1e-9);
        (
            ord_lo,
            ord_hi,
            c_lo,
            c_hi,
            (ord_hi - ord_lo).abs().max(1e-9),
        )
    } else {
        (
            true_min,
            true_max,
            true_min,
            true_max,
            (true_max - true_min).abs().max(1e-9),
        )
    };

    let clipped_mean = if epsilon.is_some() {
        vals.iter().map(|&v| v.clamp(clip_lo, clip_hi)).sum::<f64>() / (n as f64)
    } else {
        raw_mean
    };
    let mean = if let Some(eb) = epsilon {
        let eps_mean = (eb * (0.20 / 0.85)).max(1e-6);
        (clipped_mean + sample_snapping_laplace(rng, span / (eps_mean * (n as f64)), min, max))
            .clamp(min, max)
    } else {
        raw_mean
    };

    let eps_q = epsilon.map(|eb| ((eb * (0.40 / 0.85)) / 11.0).max(1e-6));
    let mut quantiles = Vec::with_capacity(11);
    for step in 0..=10 {
        let pos = ((step as f64) / 10.0) * ((n - 1) as f64);
        let lo = pos.floor() as usize;
        let hi = pos.ceil() as usize;
        let frac = pos - (lo as f64);
        let mut q = if epsilon.is_some() {
            vals[lo].clamp(clip_lo, clip_hi) * (1.0 - frac)
                + vals[hi].clamp(clip_lo, clip_hi) * frac
        } else {
            vals[lo] * (1.0 - frac) + vals[hi] * frac
        };
        if let Some(eq) = eps_q {
            q = (q + sample_snapping_laplace(rng, span / (eq * (n as f64)), min, max))
                .clamp(min, max);
        }
        quantiles.push(q);
    }
    quantiles.sort_by(f64::total_cmp);
    ColMarginal::Numeric {
        min,
        max,
        mean,
        stddev,
        quantiles,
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

/// Synthesize a coherent multi-table synthetic twin from an aggregate-only [`TwinProfile`]
/// and write the output artifact plus `twin-manifest.json`.
///
/// # Errors
/// Returns an error string on I/O, Parquet, CSV, or SQLite serialization errors.
fn set_private_file_perms(path: &Path) -> Result<(), String> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(0o600))
            .map_err(|e| format!("{}: {e}", path.display()))?;
    }
    #[cfg(not(unix))]
    let _ = path;
    Ok(())
}

fn set_private_dir_perms(path: &Path) -> Result<(), String> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(0o700))
            .map_err(|e| format!("{}: {e}", path.display()))?;
    }
    #[cfg(not(unix))]
    let _ = path;
    Ok(())
}

pub fn synthesize_twin(
    profile: &TwinProfile,
    out_path: &Path,
    opts: &TwinSynthOpts,
) -> Result<TwinArtifactResult, String> {
    let mut staged = Vec::new();
    let result = stage_twin(profile, out_path, opts, &mut staged).and_then(|res| {
        for (partial, dst) in &staged {
            set_private_file_perms(partial)?;
            fs::rename(partial, dst).map_err(|e| format!("{}: {e}", dst.display()))?;
        }
        Ok(res)
    });
    if result.is_err() {
        for (partial, _) in &staged {
            let _ = fs::remove_file(partial);
        }
    }
    result
}

fn stage(staged: &mut Vec<(PathBuf, PathBuf)>, dst: &Path) -> PathBuf {
    let mut partial = dst.as_os_str().to_os_string();
    partial.push(".partial");
    let partial = PathBuf::from(partial);
    staged.push((partial.clone(), dst.to_path_buf()));
    partial
}

fn stage_twin(
    profile: &TwinProfile,
    out_path: &Path,
    opts: &TwinSynthOpts,
    staged: &mut Vec<(PathBuf, PathBuf)>,
) -> Result<TwinArtifactResult, String> {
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
    let (dir, manifest_path) = if one_file {
        (
            out_path.parent().filter(|p| !p.as_os_str().is_empty()),
            out_path.with_extension("twin-manifest.json"),
        )
    } else {
        (Some(out_path), out_path.join("twin-manifest.json"))
    };
    if let Some(dir) = dir {
        let existed = dir.exists();
        fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        if !existed || !one_file {
            set_private_dir_perms(dir)?;
        }
    }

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
            let partial = stage(staged, out_path);
            let row_counts = write_twin_sqlite(&partial, &ordered, &mut generator)?;
            tables.extend(ordered.into_iter().zip(row_counts));
            artifacts.push((out_path.display().to_string(), sha256_file(&partial)?));
        }
        Some(ext) => {
            for tprof in ordered {
                let dst = if one_file {
                    out_path.to_path_buf()
                } else {
                    out_path.join(format!("{}.{ext}", tprof.name))
                };
                let partial = stage(staged, &dst);
                let (rows, hash) = if opts.format == TwinOutputFormat::Csv {
                    write_twin_csv(&partial, tprof, &mut generator)?
                } else {
                    write_twin_parquet(&partial, tprof, &mut generator)?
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
    let manifest_partial = stage(staged, &manifest_path);
    fs::write(&manifest_partial, &manifest_json)
        .map_err(|e| format!("{}: {e}", manifest_partial.display()))?;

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
    let fk_cum_weights: Vec<Option<Vec<f64>>> = links
        .iter()
        .map(|opt_link| {
            let link = opt_link.as_ref()?;
            if link.fanout_stddev <= 1e-6 || link.keys.len() <= 1 {
                return None;
            }
            let mean = link.fanout_mean.max(0.1);
            let cv_sq = (link.fanout_stddev / mean).powi(2);
            let sigma2 = (1.0 + cv_sq).ln();
            let sigma = sigma2.sqrt();
            let mu = -0.5 * sigma2;
            let mut weights = Vec::with_capacity(link.keys.len());
            let mut total = 0.0_f64;
            for _ in 0..link.keys.len() {
                let w = (mu + sigma * sample_std_normal(rng)).exp().clamp(1e-4, 1e6);
                total += w;
                weights.push(total);
            }
            if total > 0.0 {
                for w in &mut weights {
                    *w /= total;
                }
            }
            Some(weights)
        })
        .collect();
    let mut parent_rows: Vec<(&ParentLink<'_>, usize)> = Vec::new();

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
            if col.nullable && next_unit_f64(rng) < col.null_rate {
                cells.push(Val::OptNone);
                continue;
            }

            if let Some(link) = &links[ci]
                && next_unit_f64(rng) <= link.overlap_rate
            {
                let idx = if let Some(cum) = &fk_cum_weights[ci] {
                    let u = next_unit_f64(rng);
                    cum.partition_point(|&w| w < u)
                        .min(link.keys.len().saturating_sub(1))
                } else {
                    (rng.next_u64() as usize) % link.keys.len()
                };
                cells.push(wrap_opt(link.keys[idx].clone(), col.nullable));
                parent_rows.push((link, idx));
                continue;
            }

            if col.unique && matches!(unwrap_opt_ty(&col.ty), ScalarTy::Int) {
                cells.push(wrap_opt(
                    Val::Int(BigInt::from((row_idx + 1) as i64)),
                    col.nullable,
                ));
                continue;
            }

            let base_v = match &col.marginal {
                ColMarginal::Numeric { quantiles, .. } => {
                    let u = num_pos_map[ci].map_or_else(|| next_unit_f64(rng), |pos| corr_u[pos]);
                    let val_f = interp_quantiles(quantiles, u);
                    float_to_typed_val(val_f, unwrap_opt_ty(&col.ty))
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
                    let span = (*max_val - *min_val).max(1);
                    let offset = (rng.next_u64() % (span as u64 + 1)) as i64;
                    let v = min_val.saturating_add(offset);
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
            let scaled = (f * 100.0).round() as i128 * (DEC_SCALE / 100);
            Val::Decimal(BigInt::from(scaled))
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

enum NoiseRng {
    Deterministic(DeterministicRng),
    Csprng,
}

impl NoiseRng {
    fn next_u64(&mut self) -> u64 {
        match self {
            Self::Deterministic(rng) => rng.next_u64(),
            Self::Csprng => {
                let mut raw = [0u8; 8];
                if crate::ffi::crypto::os_random_bytes(&mut raw).is_err()
                    && let Ok(mut f) = File::open("/dev/urandom")
                {
                    let _ = f.read_exact(&mut raw);
                }
                u64::from_le_bytes(raw)
            }
        }
    }

    fn next_unit_f64(&mut self) -> f64 {
        let bits = self.next_u64() >> 11;
        ((bits as f64) + 0.5) / ((1u64 << 53) as f64)
    }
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

fn sample_snapping_laplace(rng: &mut NoiseRng, scale: f64, lo_clamp: f64, hi_clamp: f64) -> f64 {
    let u = rng.next_unit_f64() - 0.5;
    let sign = if u < 0.0 { -1.0 } else { 1.0 };
    let draw = -scale * sign * (1.0 - 2.0 * u.abs()).max(1e-12).ln();
    let quantum = (scale * 1e-6).max(1e-12);
    let snapped = (draw / quantum).round() * quantum;
    let bound = (hi_clamp - lo_clamp).abs().max(scale * 20.0);
    snapped.clamp(-bound, bound)
}

fn sample_discrete_laplace(rng: &mut NoiseRng, scale: f64) -> i64 {
    let s = scale.max(1e-6);
    let p = (-1.0 / s).exp().clamp(1e-12, 1.0 - 1e-12);
    let log_p = p.ln();
    let g1 = ((rng.next_unit_f64().clamp(1e-12, 1.0 - 1e-12)).ln() / log_p).floor() as i64;
    let g2 = ((rng.next_unit_f64().clamp(1e-12, 1.0 - 1e-12)).ln() / log_p).floor() as i64;
    g1.saturating_sub(g2)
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
    use std::os::unix::fs::OpenOptionsExt;

    let _ = fs::remove_file(partial);
    let staged = fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .open(partial)
        .map_err(|e| e.to_string())?;
    let conn = SqliteConn::open(&partial.to_string_lossy(), SqliteOpenMode::ReadWriteCreate)
        .map_err(|e| e.to_string())?;
    conn.execute_batch("PRAGMA journal_mode=OFF; PRAGMA synchronous=OFF; PRAGMA cache_size=-4096; BEGIN TRANSACTION;")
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
    staged.sync_all().map_err(|e| e.to_string())?;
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
    let mut out = Vec::new();
    if let Some(uri) = db_uri {
        let mut conn = open_connection(uri).map_err(|e| e.to_string())?;
        let locked = conn
            .introspect_schema("TwinSrc")
            .map_err(|e| e.to_string())?;
        drop(conn);
        for tbl in locked.tables {
            let spec = format!("{uri}::{}", tbl.name);
            let loaded = load_instant_source(&spec, base_dir, &InstantLoadOpts::default())?;
            out.push((tbl.name, loaded.table));
        }
    }
    for spec in source_specs {
        let loaded = load_instant_source(spec, base_dir, &InstantLoadOpts::default())?;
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
            && (self.ascending || self.descending)
        {
            for &value in values.iter() {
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
        let mut rng = DeterministicRng::seed_from_u64(opts.seed ^ 0x91c9_642b_3ea8_5e7d);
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
        );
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
