//! Native Differential Privacy (`PrivacyBudget`, `dp_count`, `dp_sum`, `dp_mean`) and
//! $l$-diversity suppression (`suppress_l_diverse`) backed by OpenSSL `RAND_bytes` CSPRNG.
//!
//! Enforces strict budget monotonicity (failing closed on exhaustion), NEVER clears `[secret]`
//! tags, and records tamper-evident `[AUDIT:dp ...]` ledger entries for every release.

use std::collections::{HashMap, HashSet};
use std::f64::consts::PI;

use crate::core::syntax::TagSet;
use crate::ffi::crypto::os_random_bytes;
use crate::oracle::value::{TableVal, Val, render_public_val, unwrap_numeric_float};

#[derive(Clone, Debug)]
pub struct DpAuditEntry {
    pub mechanism: String,
    pub epsilon_spent: f64,
    pub delta_spent: f64,
    pub remaining_epsilon: f64,
    pub remaining_delta: f64,
    pub cleared_tags: Vec<String>,
}

/// Linearly-tracked differential privacy accountant enforcing `(epsilon, delta)` ceilings.
#[derive(Clone, Debug)]
pub struct PrivacyBudget {
    max_epsilon: f64,
    max_delta: f64,
    spent_epsilon: f64,
    spent_delta: f64,
    audit_log: Vec<DpAuditEntry>,
}

impl PrivacyBudget {
    /// Create a new [`PrivacyBudget`] with finite positive `max_epsilon` and non-negative `max_delta`.
    ///
    /// # Errors
    /// Returns an error string on invalid/non-finite bounds.
    pub fn new(max_epsilon: f64, max_delta: f64) -> Result<Self, String> {
        if !max_epsilon.is_finite() || max_epsilon <= 0.0 {
            return Err("PrivacyBudget requires finite epsilon > 0".to_string());
        }
        if !max_delta.is_finite() || max_delta < 0.0 || max_delta >= 1.0 {
            return Err("PrivacyBudget requires 0 <= delta < 1".to_string());
        }
        Ok(Self {
            max_epsilon,
            max_delta,
            spent_epsilon: 0.0,
            spent_delta: 0.0,
            audit_log: Vec::new(),
        })
    }

    #[must_use]
    pub fn remaining_epsilon(&self) -> f64 {
        (self.max_epsilon - self.spent_epsilon).max(0.0)
    }

    #[must_use]
    pub fn remaining_delta(&self) -> f64 {
        (self.max_delta - self.spent_delta).max(0.0)
    }

    #[must_use]
    pub fn audit_log(&self) -> &[DpAuditEntry] {
        &self.audit_log
    }

    /// Render all DP releases as `[AUDIT:dp ...]` lines.
    #[must_use]
    pub fn render_audit_lines(&self) -> Vec<String> {
        self.audit_log
            .iter()
            .map(|e| {
                format!(
                    "[AUDIT:dp mechanism={} eps={:.6} delta={:.2e} rem_eps={:.6} cleared=[{}]]",
                    e.mechanism,
                    e.epsilon_spent,
                    e.delta_spent,
                    e.remaining_epsilon,
                    e.cleared_tags.join(",")
                )
            })
            .collect()
    }

    /// Consume `(epsilon, delta)` from this budget, failing closed if the ceiling would be exceeded.
    ///
    /// # Errors
    /// Returns an error string if the spend is invalid or exceeds the remaining budget.
    pub fn consume(
        &mut self,
        mechanism: &str,
        epsilon: f64,
        delta: f64,
        input_tags: &TagSet,
    ) -> Result<TagSet, String> {
        if !epsilon.is_finite() || epsilon <= 0.0 {
            return Err(format!("{mechanism}: epsilon must be finite and > 0"));
        }
        if !delta.is_finite() || delta < 0.0 {
            return Err(format!("{mechanism}: delta must be finite and >= 0"));
        }
        if input_tags.contains("secret") {
            return Err(format!(
                "{mechanism}: differential privacy cannot declassify `[secret]` columns"
            ));
        }
        if self.spent_epsilon + epsilon > self.max_epsilon + 1e-12 {
            return Err(format!(
                "privacy budget exhausted: requested eps={epsilon:.6}, remaining={:.6}",
                self.remaining_epsilon()
            ));
        }
        if self.spent_delta + delta > self.max_delta + 1e-15 {
            return Err(format!(
                "privacy delta budget exhausted: requested delta={delta:.2e}, remaining={:.2e}",
                self.remaining_delta()
            ));
        }
        self.spent_epsilon += epsilon;
        self.spent_delta += delta;
        let cleared: Vec<String> = input_tags.elems().to_vec();
        self.audit_log.push(DpAuditEntry {
            mechanism: mechanism.to_string(),
            epsilon_spent: epsilon,
            delta_spent: delta,
            remaining_epsilon: self.remaining_epsilon(),
            remaining_delta: self.remaining_delta(),
            cleared_tags: cleared,
        });
        // Clears non-[secret] sensitivity tags after DP release.
        Ok(TagSet::empty())
    }
}

/// Draw a cryptographically random Laplace(0, scale) noise sample using OpenSSL `RAND_bytes`.
///
/// # Errors
/// Returns an error string if OS CSPRNG fails or `scale <= 0`.
pub fn sample_csprng_laplace(scale: f64) -> Result<f64, String> {
    if !scale.is_finite() || scale <= 0.0 {
        return Err("Laplace scale must be finite and > 0".to_string());
    }
    let u = csprng_unit_f64()? - 0.5;
    let sign = if u < 0.0 { -1.0 } else { 1.0 };
    Ok(-scale * sign * (1.0 - 2.0 * u.abs()).max(1e-15).ln())
}

/// Draw a cryptographically random Gaussian(0, sigma) noise sample using OpenSSL `RAND_bytes`.
///
/// # Errors
/// Returns an error string if OS CSPRNG fails or `sigma <= 0`.
pub fn sample_csprng_gaussian(sigma: f64) -> Result<f64, String> {
    if !sigma.is_finite() || sigma <= 0.0 {
        return Err("Gaussian sigma must be finite and > 0".to_string());
    }
    let u1 = csprng_unit_f64()?.clamp(1e-15, 1.0 - 1e-15);
    let u2 = csprng_unit_f64()?;
    Ok(sigma * (-2.0 * u1.ln()).sqrt() * (2.0 * PI * u2).cos())
}

fn csprng_unit_f64() -> Result<f64, String> {
    let mut bytes = [0u8; 8];
    os_random_bytes(&mut bytes)?;
    let bits = u64::from_le_bytes(bytes) >> 11;
    Ok(((bits as f64) + 0.5) / ((1u64 << 53) as f64))
}

/// Differentially private row count (`Laplace(1 / epsilon)`).
///
/// # Errors
/// Returns an error string if budget is exhausted, `[secret]` is present, or CSPRNG fails.
pub fn dp_count(
    tv: &TableVal,
    budget: &mut PrivacyBudget,
    epsilon: f64,
) -> Result<(f64, TagSet), String> {
    let mut all_tags = TagSet::empty();
    for c in &tv.cols {
        all_tags = all_tags.union(&c.tags);
    }
    let out_tags = budget.consume("dp_count", epsilon, 0.0, &all_tags)?;
    let noise = sample_csprng_laplace(1.0 / epsilon)?;
    Ok((((tv.rows.len() as f64) + noise).max(0.0), out_tags))
}

/// Differentially private clamped sum over `col_name` with sensitivity `max(|lo|, |hi|)`.
///
/// # Errors
/// Returns an error string if column is missing, bounds invalid, `[secret]` present, or budget exhausted.
pub fn dp_sum(
    tv: &TableVal,
    col_name: &str,
    lo: f64,
    hi: f64,
    budget: &mut PrivacyBudget,
    epsilon: f64,
) -> Result<(f64, TagSet), String> {
    if !lo.is_finite() || !hi.is_finite() || hi < lo {
        return Err("dp_sum requires finite clamp bounds lo <= hi".to_string());
    }
    let ci = tv
        .cols
        .iter()
        .position(|c| c.name == col_name)
        .ok_or_else(|| format!("dp_sum: unknown column `.{col_name}`"))?;
    let out_tags = budget.consume("dp_sum", epsilon, 0.0, &tv.cols[ci].tags)?;
    let mut clamped_sum = 0.0;
    for r in &tv.rows {
        if let Some(v) = r.cells.get(ci).and_then(unwrap_numeric_float)
            && v.is_finite()
        {
            clamped_sum += v.clamp(lo, hi);
        }
    }
    let sensitivity = lo.abs().max(hi.abs()).max(1e-9);
    let noise = sample_csprng_laplace(sensitivity / epsilon)?;
    Ok((clamped_sum + noise, out_tags))
}

/// Differentially private clamped mean over `col_name` splitting `epsilon` cleanly across noisy
/// clamped sum (`eps/2`) and noisy count (`eps/2`).
///
/// # Errors
/// Returns an error string if column is missing, bounds invalid, `[secret]` present, or budget exhausted.
pub fn dp_mean(
    tv: &TableVal,
    col_name: &str,
    lo: f64,
    hi: f64,
    budget: &mut PrivacyBudget,
    epsilon: f64,
) -> Result<(f64, TagSet), String> {
    if !lo.is_finite() || !hi.is_finite() || hi < lo {
        return Err("dp_mean requires finite clamp bounds lo <= hi".to_string());
    }
    let ci = tv
        .cols
        .iter()
        .position(|c| c.name == col_name)
        .ok_or_else(|| format!("dp_mean: unknown column `.{col_name}`"))?;
    let out_tags = budget.consume("dp_mean", epsilon, 0.0, &tv.cols[ci].tags)?;
    let mid = 0.5 * (lo + hi);
    let half_span = (0.5 * (hi - lo)).max(1e-9);
    let mut centered_sum = 0.0;
    let mut count = 0usize;
    for r in &tv.rows {
        if let Some(v) = r.cells.get(ci).and_then(unwrap_numeric_float)
            && v.is_finite()
        {
            centered_sum += v.clamp(lo, hi) - mid;
            count += 1;
        }
    }
    let eps_half = epsilon / 2.0;
    let noisy_sum = centered_sum + sample_csprng_laplace(half_span / eps_half)?;
    let noisy_cnt = ((count as f64) + sample_csprng_laplace(1.0 / eps_half)?).max(1.0);
    let mean = (mid + noisy_sum / noisy_cnt).clamp(lo, hi);
    Ok((mean, out_tags))
}

/// Enforce $l$-diversity on `sensitive_col` within equivalence classes defined by `group_cols`:
/// drops every equivalence class having fewer than `min_l` distinct non-null sensitive values
/// (or fewer than `min_k` rows when `min_k > 0`).
///
/// # Errors
/// Returns an error string if columns are missing or `min_l < 2`.
pub fn suppress_l_diverse(
    tv: &TableVal,
    group_cols: &[&str],
    sensitive_col: &str,
    min_k: usize,
    min_l: usize,
) -> Result<(TableVal, usize), String> {
    if min_l < 2 {
        return Err("suppress_l_diverse requires l >= 2".to_string());
    }
    let mut g_indices = Vec::with_capacity(group_cols.len());
    for g in group_cols {
        let idx = tv
            .cols
            .iter()
            .position(|c| c.name == *g)
            .ok_or_else(|| format!("suppress_l_diverse: unknown group column `.{g}`"))?;
        g_indices.push(idx);
    }
    let s_idx = tv
        .cols
        .iter()
        .position(|c| c.name == sensitive_col)
        .ok_or_else(|| {
            format!("suppress_l_diverse: unknown sensitive column `.{sensitive_col}`")
        })?;

    let mut group_counts: HashMap<Vec<String>, usize> = HashMap::new();
    let mut group_distinct_sens: HashMap<Vec<String>, HashSet<String>> = HashMap::new();
    for r in &tv.rows {
        let key: Vec<String> = g_indices
            .iter()
            .map(|&gi| render_public_val(&r.cells[gi]))
            .collect();
        *group_counts.entry(key.clone()).or_insert(0) += 1;
        if let Some(sv) = r.cells.get(s_idx)
            && !matches!(sv, Val::OptNone)
        {
            group_distinct_sens
                .entry(key)
                .or_default()
                .insert(render_public_val(sv));
        }
    }

    let mut kept = Vec::new();
    let mut suppressed = 0usize;
    for r in &tv.rows {
        let key: Vec<String> = g_indices
            .iter()
            .map(|&gi| render_public_val(&r.cells[gi]))
            .collect();
        let cnt = group_counts.get(&key).copied().unwrap_or(0);
        let l_cnt = group_distinct_sens.get(&key).map_or(0, HashSet::len);
        if cnt >= min_k && l_cnt >= min_l {
            kept.push(r.clone());
        } else {
            suppressed += 1;
        }
    }

    Ok((
        TableVal {
            cols: tv.cols.clone(),
            rows: kept,
        },
        suppressed,
    ))
}
