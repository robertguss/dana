//! Phase 2 non-parametric and parametric statistical tests (`src/stats/phase2.rs`):
//! Wilcoxon signed-rank, Pearson chi-square test of independence, and one-way ANOVA.

#[derive(Clone, Copy, Debug)]
pub struct WilcoxonResult {
    pub w_stat: f64,
    pub z_score: f64,
    pub p_value: f64,
    pub n_nonzero: usize,
}

#[derive(Clone, Copy, Debug)]
pub struct ChiSquareResult {
    pub chi_square: f64,
    pub df: usize,
    pub p_value: f64,
}

#[derive(Clone, Copy, Debug)]
pub struct AnovaResult {
    pub f_stat: f64,
    pub df_between: usize,
    pub df_within: usize,
    pub p_value: f64,
}

/// Paired two-sided Wilcoxon signed-rank test (normal approximation with tie adjustment).
///
/// # Errors
/// Returns an error string if lengths differ or there are no non-zero paired differences.
pub fn wilcoxon_signed_rank(xs: &[f64], ys: &[f64]) -> Result<WilcoxonResult, String> {
    if xs.len() != ys.len() {
        return Err("wilcoxon_signed_rank requires equal-length paired samples".to_string());
    }
    let mut diffs: Vec<(f64, f64)> = xs
        .iter()
        .zip(ys)
        .filter_map(|(&x, &y)| {
            let d = x - y;
            (d.is_finite() && d.abs() > 1e-15).then_some((d.abs(), d.signum()))
        })
        .collect();
    let n = diffs.len();
    if n == 0 {
        return Err("wilcoxon_signed_rank requires at least one non-zero difference".to_string());
    }
    diffs.sort_by(|a, b| a.0.total_cmp(&b.0));

    let mut w_pos = 0.0;
    let mut w_neg = 0.0;
    let mut tie_corr = 0.0;
    let mut i = 0usize;
    while i < n {
        let mut j = i + 1;
        while j < n && (diffs[j].0 - diffs[i].0).abs() <= 1e-12 {
            j += 1;
        }
        let avg_rank = ((i + 1 + j) as f64) / 2.0;
        let t = (j - i) as f64;
        if t > 1.0 {
            tie_corr += t * (t * t - 1.0);
        }
        for &(_, sgn) in &diffs[i..j] {
            if sgn > 0.0 {
                w_pos += avg_rank;
            } else {
                w_neg += avg_rank;
            }
        }
        i = j;
    }

    let w_stat = w_pos.min(w_neg);
    let nf = n as f64;
    let mean = nf * (nf + 1.0) / 4.0;
    let var = (nf * (nf + 1.0) * (2.0 * nf + 1.0) - tie_corr / 2.0) / 24.0;
    let z_score = if var <= 1e-12 {
        0.0
    } else {
        (w_stat - mean) / var.sqrt()
    };
    let p_value = (2.0 * (1.0 - std_norm_cdf(z_score.abs()))).clamp(0.0, 1.0);
    Ok(WilcoxonResult {
        w_stat,
        z_score,
        p_value,
        n_nonzero: n,
    })
}

/// Pearson's chi-square test of independence on an $R \times C$ contingency table.
///
/// # Errors
/// Returns an error string on empty/degenerate tables or negative cell counts.
pub fn chi_square_independence(observed: &[Vec<f64>]) -> Result<ChiSquareResult, String> {
    let r = observed.len();
    if r < 2 || observed[0].len() < 2 {
        return Err(
            "chi_square_independence requires at least a 2x2 contingency table".to_string(),
        );
    }
    let c = observed[0].len();
    let mut row_sums = vec![0.0; r];
    let mut col_sums = vec![0.0; c];
    let mut grand = 0.0;
    for (ri, row) in observed.iter().enumerate() {
        if row.len() != c {
            return Err("chi_square_independence requires rectangular matrix".to_string());
        }
        for (ci, &v) in row.iter().enumerate() {
            if !v.is_finite() || v < 0.0 {
                return Err(
                    "chi_square_independence requires finite non-negative counts".to_string(),
                );
            }
            row_sums[ri] += v;
            col_sums[ci] += v;
            grand += v;
        }
    }
    if grand <= 0.0 {
        return Err("chi_square_independence total count must be positive".to_string());
    }
    let mut chi2 = 0.0;
    for ri in 0..r {
        for ci in 0..c {
            let exp = (row_sums[ri] * col_sums[ci]) / grand;
            if exp > 0.0 {
                let d = observed[ri][ci] - exp;
                chi2 += (d * d) / exp;
            }
        }
    }
    let df = (r - 1) * (c - 1);
    let p_value = chi2_upper_tail(chi2, df as f64).clamp(0.0, 1.0);
    Ok(ChiSquareResult {
        chi_square: chi2,
        df,
        p_value,
    })
}

/// One-way Analysis of Variance (ANOVA) across $k \ge 2$ numeric groups.
///
/// # Errors
/// Returns an error string if fewer than 2 non-empty groups or zero within-group degrees of freedom.
pub fn anova_oneway(groups: &[Vec<f64>]) -> Result<AnovaResult, String> {
    if groups.len() < 2 {
        return Err("anova_oneway requires at least 2 groups".to_string());
    }
    let mut total_n = 0usize;
    let mut grand_sum = 0.0;
    for g in groups {
        if g.is_empty() {
            return Err("anova_oneway groups must be non-empty".to_string());
        }
        total_n += g.len();
        grand_sum += g.iter().sum::<f64>();
    }
    let k = groups.len();
    if total_n <= k {
        return Err("anova_oneway requires more total observations than groups".to_string());
    }
    let grand_mean = grand_sum / (total_n as f64);
    let mut ss_between = 0.0;
    let mut ss_within = 0.0;
    for g in groups {
        let m = g.iter().sum::<f64>() / (g.len() as f64);
        ss_between += (g.len() as f64) * (m - grand_mean).powi(2);
        ss_within += g.iter().map(|&v| (v - m).powi(2)).sum::<f64>();
    }
    let df_between = k - 1;
    let df_within = total_n - k;
    let ms_between = ss_between / (df_between as f64);
    let ms_within = ss_within / (df_within as f64);
    let f_stat = if ms_within <= 1e-15 {
        if ms_between <= 1e-15 { 0.0 } else { 1e9 }
    } else {
        ms_between / ms_within
    };
    let p_value = f_upper_tail(f_stat, df_between as f64, df_within as f64).clamp(0.0, 1.0);
    Ok(AnovaResult {
        f_stat,
        df_between,
        df_within,
        p_value,
    })
}

fn std_norm_cdf(z: f64) -> f64 {
    let x = z / std::f64::consts::SQRT_2;
    let sign = if x < 0.0 { -1.0 } else { 1.0 };
    let ax = x.abs();
    let t = 1.0 / (1.0 + 0.327_591_1 * ax);
    let poly = (((((1.061_405_429 * t - 1.453_152_027) * t) + 1.421_413_741) * t - 0.284_496_736)
        * t
        + 0.254_829_592)
        * t;
    0.5 * (1.0 + sign * (1.0 - poly * (-ax * ax).exp()))
}

fn chi2_upper_tail(x: f64, df: f64) -> f64 {
    if x <= 0.0 || df <= 0.0 {
        return 1.0;
    }
    // Wilson-Hilferty cube-root normal approximation for chi-square survival function.
    let a = 2.0 / (9.0 * df);
    let z = ((x / df).cbrt() - (1.0 - a)) / a.sqrt();
    1.0 - std_norm_cdf(z)
}

fn f_upper_tail(f: f64, d1: f64, d2: f64) -> f64 {
    if f <= 0.0 {
        return 1.0;
    }
    // Paulson / Abramowitz-Stegun normal approximation for F survival function.
    let a1 = 2.0 / (9.0 * d1);
    let a2 = 2.0 / (9.0 * d2);
    let z = ((1.0 - a2) * f.cbrt() - (1.0 - a1)) / (a2 * f.cbrt().powi(2) + a1).sqrt();
    1.0 - std_norm_cdf(z)
}
