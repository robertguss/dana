//! Aggregate-only multi-table Gaussian-copula synthetic twin extractor & synthesizer (`dana twin`).
//!
//! Reads source tables strictly via `dana.policy`-compliant aggregates (`min_group_size` + optional
//! Laplace DP noise) — never copying raw sensitive rows into the extracted [`TwinProfile`] or
//! synthesized output — and preserves cross-column correlations via pure-Rust Cholesky Gaussian
//! copulas and multi-table foreign-key referential integrity.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::f64::consts::PI;
use std::fs;
use std::path::{Path, PathBuf};

use crate::core::bigint::{BigInt, DEC_SCALE};
use crate::core::syntax::{AggKind, ColSpec, Float64, ScalarTy, TagSet};
use crate::db::{open_connection, quote_sql_ident};
use crate::ffi::sqlite::{SqliteConn, SqliteOpenMode};
use crate::formats::crypto::{sha256 as sha256_bytes, to_hex_lower};
use crate::formats::csv::render_csv_cell;
use crate::formats::fake::DeterministicRng;
use crate::formats::glob::{InstantLoadOpts, load_instant_source};
use crate::formats::json::{JsonValue, to_json_compact};
use crate::formats::parquet::{
    ParquetCompression, ParquetWriteOptions, write_parquet_bytes_with_options,
};
use crate::formats::time::{format_iso_date, format_iso_timestamp};
use crate::oracle::value::{
    TableRow, TableVal, Val, render_decimal, render_public_val, unwrap_numeric_float,
};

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
    SyntheticSensitive {
        kind: SensitiveSynthKind,
        avg_len: usize,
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
}

impl Default for TwinSynthOpts {
    fn default() -> Self {
        Self {
            seed: 42,
            row_override: None,
            scale: 1.0,
            format: TwinOutputFormat::Sqlite,
        }
    }
}

#[derive(Clone, Debug)]
pub struct TwinArtifactResult {
    pub out_path: PathBuf,
    pub manifest_path: PathBuf,
    pub tables: Vec<(String, TableVal)>,
    pub manifest_json: String,
}

/// Extract an aggregate-only [`TwinProfile`] from one or more in-memory `(table_name, TableVal)`
/// sources without copying any raw sensitive records.
#[must_use]
pub fn extract_multi_table_profile(
    sources: &[(String, TableVal)],
    opts: &TwinExtractOpts,
) -> TwinProfile {
    let min_k = opts.min_group_size.max(2);
    let mut rng = DeterministicRng::seed_from_u64(opts.seed ^ 0x51a7_c0de_f00d_beef);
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
    }
}

fn extract_table_profile(
    name: &str,
    tv: &TableVal,
    min_k: usize,
    epsilon: Option<f64>,
    rng: &mut DeterministicRng,
) -> TableTwinProfile {
    let n = tv.rows.len();
    let mut cols = Vec::with_capacity(tv.cols.len());
    let mut numeric_col_indices = Vec::new();
    let mut numeric_series: Vec<Vec<Option<f64>>> = Vec::new();

    for (ci, col) in tv.cols.iter().enumerate() {
        let tags = col.tags.elems().to_vec();
        let is_sensitive = !tags.is_empty();
        let nullable = col.ty.is_option();
        let mut null_count = 0usize;
        let mut distinct_seen: HashSet<String> = HashSet::new();
        let mut dup_seen = false;
        for row in &tv.rows {
            match row.cells.get(ci) {
                None | Some(Val::OptNone) => null_count += 1,
                Some(v) => {
                    if !is_sensitive && distinct_seen.len() <= 4096 {
                        if !distinct_seen.insert(render_public_val(v)) {
                            dup_seen = true;
                        }
                    } else if is_sensitive && distinct_seen.len() <= 4096 {
                        let h = to_hex_lower(&sha256_bytes(render_public_val(v).as_bytes()));
                        if !distinct_seen.insert(h) {
                            dup_seen = true;
                        }
                    }
                }
            }
        }
        let null_rate = if n == 0 {
            0.0
        } else {
            let raw = (null_count as f64) / (n as f64);
            if let Some(eps) = epsilon {
                (raw + sample_laplace(rng, 1.0 / (eps * (n.max(1) as f64)))).clamp(0.0, 1.0)
            } else {
                raw
            }
        };
        let unique = n >= 2 && null_count == 0 && !dup_seen && distinct_seen.len() == n;

        let base_ty = unwrap_opt_ty(&col.ty);
        let marginal = if is_sensitive {
            let mut total_len = 0usize;
            let mut cnt = 0usize;
            for row in &tv.rows {
                if let Some(v) = row.cells.get(ci)
                    && !matches!(v, Val::OptNone)
                {
                    total_len += render_public_val(v).len();
                    cnt += 1;
                }
            }
            ColMarginal::SyntheticSensitive {
                kind: infer_sensitive_synth_kind(&col.name, &tags),
                avg_len: total_len.checked_div(cnt).unwrap_or(12).clamp(4, 40),
            }
        } else {
            match base_ty {
                ScalarTy::Int | ScalarTy::Decimal | ScalarTy::Float => {
                    let mut series = Vec::with_capacity(n);
                    let mut vals = Vec::new();
                    for row in &tv.rows {
                        let f = row
                            .cells
                            .get(ci)
                            .and_then(unwrap_numeric_float)
                            .filter(|x| x.is_finite());
                        series.push(f);
                        if let Some(x) = f {
                            vals.push(x);
                        }
                    }
                    numeric_col_indices.push(ci);
                    numeric_series.push(series);
                    build_numeric_marginal(&mut vals, epsilon, rng)
                }
                ScalarTy::Bool => {
                    let mut t_cnt = 0usize;
                    let mut total = 0usize;
                    for row in &tv.rows {
                        match row.cells.get(ci) {
                            Some(Val::Bool(b)) => {
                                total += 1;
                                if *b {
                                    t_cnt += 1;
                                }
                            }
                            Some(Val::OptSome(inner)) => {
                                if let Val::Bool(b) = inner.as_ref() {
                                    total += 1;
                                    if *b {
                                        t_cnt += 1;
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    let rate = if total == 0 {
                        0.5
                    } else {
                        (t_cnt as f64) / (total as f64)
                    };
                    ColMarginal::Boolean { true_rate: rate }
                }
                ScalarTy::Date | ScalarTy::Timestamp => {
                    let is_ts = matches!(base_ty, ScalarTy::Timestamp);
                    let mut vals = Vec::new();
                    let mut wk = [1.0_f64; 7];
                    for row in &tv.rows {
                        let raw = match row.cells.get(ci) {
                            Some(Val::Date(d)) => d.to_i64(),
                            Some(Val::Timestamp(ts)) => ts.to_i64(),
                            Some(Val::OptSome(inner)) => match inner.as_ref() {
                                Val::Date(d) => d.to_i64(),
                                Val::Timestamp(ts) => ts.to_i64(),
                                _ => None,
                            },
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
                    let min_val = vals.iter().copied().min().unwrap_or(20_000);
                    let max_val = vals.iter().copied().max().unwrap_or(min_val + 30);
                    ColMarginal::Temporal {
                        min_val,
                        max_val,
                        is_timestamp: is_ts,
                        weekday_weights: wk,
                    }
                }
                _ => {
                    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
                    let mut non_null = 0usize;
                    for row in &tv.rows {
                        if let Some(v) = row.cells.get(ci)
                            && !matches!(v, Val::OptNone)
                        {
                            non_null += 1;
                            let s = match v {
                                Val::Text(t) => t.clone(),
                                Val::OptSome(inner) => match inner.as_ref() {
                                    Val::Text(t) => t.clone(),
                                    other => render_public_val(other),
                                },
                                other => render_public_val(other),
                            };
                            *counts.entry(s).or_insert(0) += 1;
                        }
                    }
                    let mut kept: Vec<(String, f64)> = Vec::new();
                    let mut suppressed = 0usize;
                    for (k, cnt) in counts {
                        if cnt >= min_k {
                            let noisy = if let Some(eps) = epsilon {
                                (cnt as f64 + sample_laplace(rng, 1.0 / eps)).max(1.0)
                            } else {
                                cnt as f64
                            };
                            kept.push((k, noisy));
                        } else {
                            suppressed += cnt;
                        }
                    }
                    if suppressed > 0 && kept.is_empty() {
                        kept.push((format!("synthetic_{}_value", col.name), suppressed as f64));
                    } else if suppressed >= min_k {
                        kept.push(("_other".to_string(), suppressed as f64));
                    }
                    let total_w: f64 = kept.iter().map(|(_, w)| *w).sum::<f64>().max(1.0);
                    let _ = non_null;
                    for (_, w) in &mut kept {
                        *w /= total_w;
                    }
                    ColMarginal::Categorical { categories: kept }
                }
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

fn build_numeric_marginal(
    vals: &mut [f64],
    epsilon: Option<f64>,
    rng: &mut DeterministicRng,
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
    let min = vals[0];
    let max = vals[n - 1];
    let raw_mean = vals.iter().sum::<f64>() / (n as f64);
    let var = vals.iter().map(|v| (v - raw_mean).powi(2)).sum::<f64>() / (n.max(1) as f64);
    let stddev = var.sqrt();
    let span = (max - min).abs().max(1e-9);
    let mean = if let Some(eps) = epsilon {
        (raw_mean + sample_laplace(rng, span / (eps * (n as f64)))).clamp(min, max)
    } else {
        raw_mean
    };
    let mut quantiles = Vec::with_capacity(11);
    for step in 0..=10 {
        let pos = ((step as f64) / 10.0) * ((n - 1) as f64);
        let lo = pos.floor() as usize;
        let hi = pos.ceil() as usize;
        let frac = pos - (lo as f64);
        let mut q = vals[lo] * (1.0 - frac) + vals[hi] * frac;
        if let Some(eps) = epsilon {
            q = (q + sample_laplace(rng, span / (eps * (n as f64) * 2.0))).clamp(min, max);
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

fn extract_fk_profile(
    spec: &FkSpec,
    child_tv: &TableVal,
    parent_tv: &TableVal,
) -> Option<FkProfile> {
    let cci = child_tv
        .cols
        .iter()
        .position(|c| c.name == spec.child_col)?;
    let pci = parent_tv
        .cols
        .iter()
        .position(|c| c.name == spec.parent_col)?;
    let mut parent_keys: HashSet<String> = HashSet::new();
    for r in &parent_tv.rows {
        if let Some(v) = r.cells.get(pci)
            && !matches!(v, Val::OptNone)
        {
            parent_keys.insert(render_public_val(v));
        }
    }
    if parent_keys.is_empty() {
        return None;
    }
    let mut child_counts: HashMap<String, usize> = HashMap::new();
    let mut matched = 0usize;
    let mut non_null = 0usize;
    for r in &child_tv.rows {
        if let Some(v) = r.cells.get(cci)
            && !matches!(v, Val::OptNone)
        {
            non_null += 1;
            let k = render_public_val(v);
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
    })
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
pub fn synthesize_twin(
    profile: &TwinProfile,
    out_path: &Path,
    opts: &TwinSynthOpts,
) -> Result<TwinArtifactResult, String> {
    let mut rng = DeterministicRng::seed_from_u64(opts.seed);
    let ordered_tables = topo_order_twin_tables(profile);
    let mut generated_tables: Vec<(String, TableVal)> = Vec::with_capacity(ordered_tables.len());
    let mut pk_pools: HashMap<(String, String), Vec<Val>> = HashMap::new();

    for tprof in ordered_tables {
        let target_rows = opts
            .row_override
            .unwrap_or_else(|| ((tprof.row_count as f64) * opts.scale).round().max(1.0) as usize);
        let tv = synthesize_single_table(
            tprof,
            target_rows,
            &profile.foreign_keys,
            &pk_pools,
            &mut rng,
        );
        for (ci, col) in tprof.cols.iter().enumerate() {
            let pool: Vec<Val> = tv
                .rows
                .iter()
                .filter_map(|r| {
                    let v = r.cells.get(ci)?;
                    match v {
                        Val::OptNone => None,
                        Val::OptSome(inner) => Some((**inner).clone()),
                        other => Some(other.clone()),
                    }
                })
                .collect();
            pk_pools.insert((tprof.name.clone(), col.name.clone()), pool);
        }
        generated_tables.push((tprof.name.clone(), tv));
    }

    let (artifact_hashes, manifest_path) = match opts.format {
        TwinOutputFormat::Sqlite => {
            if let Some(parent) = out_path.parent()
                && !parent.as_os_str().is_empty()
            {
                fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
            }
            if out_path.exists() {
                let _ = fs::remove_file(out_path);
            }
            write_twin_sqlite(out_path, &generated_tables)?;
            let bytes = fs::read(out_path).map_err(|e| format!("{}: {e}", out_path.display()))?;
            let hash = to_hex_lower(&sha256_bytes(&bytes));
            let mp = out_path.with_extension("twin-manifest.json");
            (vec![(out_path.display().to_string(), hash)], mp)
        }
        TwinOutputFormat::Parquet | TwinOutputFormat::Csv => {
            fs::create_dir_all(out_path).map_err(|e| format!("{}: {e}", out_path.display()))?;
            let mut hashes = Vec::new();
            for (tname, tv) in &generated_tables {
                let ext = if opts.format == TwinOutputFormat::Parquet {
                    "parquet"
                } else {
                    "csv"
                };
                let fp = out_path.join(format!("{tname}.{ext}"));
                let bytes = if opts.format == TwinOutputFormat::Parquet {
                    write_parquet_bytes_with_options(
                        tv,
                        ParquetWriteOptions {
                            compression: ParquetCompression::Uncompressed,
                            ..ParquetWriteOptions::default()
                        },
                    )?
                } else {
                    render_table_csv_bytes(tv)
                };
                fs::write(&fp, &bytes).map_err(|e| format!("{}: {e}", fp.display()))?;
                hashes.push((
                    fp.display().to_string(),
                    to_hex_lower(&sha256_bytes(&bytes)),
                ));
            }
            (hashes, out_path.join("twin-manifest.json"))
        }
    };

    let manifest_json =
        build_twin_manifest_json(profile, &generated_tables, &artifact_hashes, opts);
    fs::write(&manifest_path, &manifest_json)
        .map_err(|e| format!("{}: {e}", manifest_path.display()))?;

    Ok(TwinArtifactResult {
        out_path: out_path.to_path_buf(),
        manifest_path,
        tables: generated_tables,
        manifest_json,
    })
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

fn synthesize_single_table(
    tprof: &TableTwinProfile,
    n_rows: usize,
    fks: &[FkProfile],
    pk_pools: &HashMap<(String, String), Vec<Val>>,
    rng: &mut DeterministicRng,
) -> TableVal {
    let k = tprof.numeric_col_indices.len();
    let chol = cholesky_lower(&tprof.corr_matrix);
    let mut num_pos_map: HashMap<usize, usize> = HashMap::new();
    for (pos, &ci) in tprof.numeric_col_indices.iter().enumerate() {
        num_pos_map.insert(ci, pos);
    }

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

    let mut rows = Vec::with_capacity(n_rows);
    for row_idx in 0..n_rows {
        let mut indep = Vec::with_capacity(k);
        for _ in 0..k {
            indep.push(sample_std_normal(rng));
        }
        let mut corr_u = vec![0.5_f64; k];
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

            if let Some(fk) = fks
                .iter()
                .find(|fk| fk.spec.child_table == tprof.name && fk.spec.child_col == col.name)
                && let Some(pool) =
                    pk_pools.get(&(fk.spec.parent_table.clone(), fk.spec.parent_col.clone()))
                && !pool.is_empty()
                && next_unit_f64(rng) <= fk.overlap_rate
            {
                let idx = (rng.next_u64() as usize) % pool.len();
                let base_v = pool[idx].clone();
                cells.push(wrap_opt(base_v, col.nullable));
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
                    let u = num_pos_map
                        .get(&ci)
                        .map_or_else(|| next_unit_f64(rng), |&pos| corr_u[pos]);
                    let val_f = interp_quantiles(quantiles, u);
                    float_to_typed_val(val_f, unwrap_opt_ty(&col.ty))
                }
                ColMarginal::Categorical { categories } => {
                    let picked = pick_weighted_category(categories, next_unit_f64(rng));
                    Val::Text(picked)
                }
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
        rows.push(TableRow {
            cells,
            group_meta: None,
        });
    }

    TableVal { cols, rows }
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

fn pick_weighted_category(cats: &[(String, f64)], u: f64) -> String {
    let mut acc = 0.0;
    for (label, w) in cats {
        acc += *w;
        if u <= acc {
            return label.clone();
        }
    }
    cats.last()
        .map_or_else(|| "synthetic".to_string(), |(l, _)| l.clone())
}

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

fn next_unit_f64(rng: &mut DeterministicRng) -> f64 {
    let bits = rng.next_u64() >> 11;
    ((bits as f64) + 0.5) / ((1u64 << 53) as f64)
}

fn sample_std_normal(rng: &mut DeterministicRng) -> f64 {
    let u1 = next_unit_f64(rng).clamp(1e-12, 1.0 - 1e-12);
    let u2 = next_unit_f64(rng);
    (-2.0 * u1.ln()).sqrt() * (2.0 * PI * u2).cos()
}

fn sample_laplace(rng: &mut DeterministicRng, scale: f64) -> f64 {
    let u = next_unit_f64(rng) - 0.5;
    let sign = if u < 0.0 { -1.0 } else { 1.0 };
    -scale * sign * (1.0 - 2.0 * u.abs()).max(1e-12).ln()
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

fn write_twin_sqlite(path: &Path, tables: &[(String, TableVal)]) -> Result<(), String> {
    let conn = SqliteConn::open(&path.to_string_lossy(), SqliteOpenMode::ReadWriteCreate)
        .map_err(|e| e.to_string())?;
    conn.execute_batch("BEGIN TRANSACTION;")
        .map_err(|e| e.to_string())?;
    for (tname, tv) in tables {
        let col_defs: Vec<String> = tv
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
            quote_sql_ident(tname),
            col_defs.join(", ")
        );
        conn.execute_batch(&create).map_err(|e| e.to_string())?;
        let placeholders = vec!["?"; tv.cols.len()].join(", ");
        let insert = format!(
            "INSERT INTO {} VALUES ({placeholders})",
            quote_sql_ident(tname)
        );
        for row in &tv.rows {
            let mut stmt = conn.prepare(&insert).map_err(|e| e.to_string())?;
            for (ci, cell) in row.cells.iter().enumerate() {
                bind_sqlite_val(&mut stmt, (ci + 1) as i32, cell)?;
            }
            while stmt.step().map_err(|e| e.to_string())? == crate::ffi::StepResult::Row {}
        }
    }
    conn.execute_batch("COMMIT;").map_err(|e| e.to_string())?;
    Ok(())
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

fn render_table_csv_bytes(tv: &TableVal) -> Vec<u8> {
    let mut out = String::new();
    let hdr: Vec<&str> = tv.cols.iter().map(|c| c.name.as_str()).collect();
    out.push_str(&hdr.join(","));
    out.push('\n');
    for row in &tv.rows {
        let cells: Vec<String> = row.cells.iter().map(render_csv_cell).collect();
        out.push_str(&cells.join(","));
        out.push('\n');
    }
    out.into_bytes()
}

fn build_twin_manifest_json(
    profile: &TwinProfile,
    tables: &[(String, TableVal)],
    artifacts: &[(String, String)],
    opts: &TwinSynthOpts,
) -> String {
    let tables_json: Vec<JsonValue> = tables
        .iter()
        .zip(&profile.tables)
        .map(|((name, tv), prof)| {
            let sens_cols: Vec<JsonValue> = prof
                .cols
                .iter()
                .filter(|c| !c.tags.is_empty())
                .map(|c| JsonValue::Str(c.name.clone()))
                .collect();
            JsonValue::Object(vec![
                ("name".to_string(), JsonValue::Str(name.clone())),
                (
                    "rows".to_string(),
                    JsonValue::Number(tv.rows.len().to_string()),
                ),
                (
                    "cols".to_string(),
                    JsonValue::Number(tv.cols.len().to_string()),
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
            JsonValue::Bool(true),
        ),
        (
            "min_group_size".to_string(),
            JsonValue::Number(profile.min_group_size.to_string()),
        ),
        ("seed".to_string(), JsonValue::Number(opts.seed.to_string())),
        ("tables".to_string(), JsonValue::Array(tables_json)),
        ("artifacts".to_string(), JsonValue::Array(artifacts_json)),
    ];
    if let Some(eps) = profile.epsilon {
        fields.push(("epsilon".to_string(), JsonValue::Number(eps.to_string())));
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
) -> Result<Vec<(String, TableVal)>, String> {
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
            out.push((tbl.name, loaded.table.to_table_val()));
        }
    }
    for spec in source_specs {
        let loaded = load_instant_source(spec, base_dir, &InstantLoadOpts::default())?;
        let tname = loaded.schema_name.to_ascii_lowercase();
        out.push((tname, loaded.table.to_table_val()));
    }
    if out.is_empty() {
        return Err("no source tables provided (pass `--db URI` or `--from PATH`)".to_string());
    }
    Ok(out)
}
