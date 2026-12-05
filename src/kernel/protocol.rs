//! Redaction-first JSON protocol encoding and zero-copy `VmTable` pagination/sorting/filtering.

use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt::Write as _;

use crate::core::syntax::{ColSpec, Ident, LTy, Policy, TagSet, Ty};
use crate::formats::json::{JsonValue, push_json_string, to_json_compact};
use crate::formats::time::{format_iso_date, format_iso_timestamp};
use crate::oracle::value::{
    ProfileVal, TableVal, Val, redact_tags, render_decimal, render_public_val, val_cmp,
};
use crate::runtime::StructLayout;
use crate::stats::profile::{format_scalar_ty_name, profile_table, profile_vm_table};
use crate::vm::ops::VmTable;

/// Maximum rows allowed per `/v1/cells/rows` request.
pub const MAX_ROWS_LIMIT: usize = 1000;
/// Maximum preview rows returned directly inside `/v1/cells/run`.
pub const DEFAULT_PREVIEW_ROWS: usize = 50;

#[inline]
#[must_use]
pub fn json_str(s: impl Into<String>) -> JsonValue {
    JsonValue::Str(s.into())
}

#[inline]
#[must_use]
pub const fn json_bool(b: bool) -> JsonValue {
    JsonValue::Bool(b)
}

#[inline]
#[must_use]
pub fn json_int(n: i64) -> JsonValue {
    JsonValue::Number(n.to_string())
}

#[inline]
#[must_use]
pub fn json_u64(n: u64) -> JsonValue {
    JsonValue::Number(n.to_string())
}

#[inline]
#[must_use]
pub fn json_usize(n: usize) -> JsonValue {
    JsonValue::Number(n.to_string())
}

#[inline]
#[must_use]
pub fn json_f64(v: f64) -> JsonValue {
    if !v.is_finite() {
        return JsonValue::Null;
    }
    let norm = if v == 0.0 { 0.0 } else { v };
    let mut s = format!("{norm}");
    if !s.contains(['.', 'e', 'E']) {
        s.push_str(".0");
    }
    JsonValue::Number(s)
}

#[inline]
#[must_use]
pub fn json_arr(items: Vec<JsonValue>) -> JsonValue {
    JsonValue::Array(items)
}

#[inline]
#[must_use]
pub fn json_obj(fields: Vec<(&str, JsonValue)>) -> JsonValue {
    JsonValue::Object(
        fields
            .into_iter()
            .map(|(k, v)| (k.to_string(), v))
            .collect(),
    )
}

#[must_use]
pub fn json_obj_owned(fields: Vec<(String, JsonValue)>) -> JsonValue {
    JsonValue::Object(fields)
}

/// Compute the effective revealed sensitivity tag set for kernel responses.
/// Enforces `Policy::forbid_repl_sensitive` unconditionally.
#[must_use]
pub fn effective_reveal_tags(policy: Option<&Policy>, show_sensitive: &TagSet) -> TagSet {
    if policy.is_some_and(|p| p.forbid_repl_sensitive) {
        TagSet::empty()
    } else {
        show_sensitive.clone()
    }
}

/// Return any unallowed sensitivity tags relative to `reveal`.
#[must_use]
pub fn unallowed_tags(tags: &TagSet, reveal: &TagSet) -> TagSet {
    tags.diff(reveal)
}

#[must_use]
pub fn redacted_marker(unallowed: &TagSet) -> String {
    redact_tags(unallowed)
}

/// Column filter operation for `/v1/cells/rows`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FilterOp {
    Eq,
    Ne,
    Contains,
    Gt,
    Ge,
    Lt,
    Le,
}

impl FilterOp {
    /// Parse a string filter operator name.
    ///
    /// # Errors
    /// Returns an error string on unrecognized operator names.
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "eq" | "=" | "==" => Ok(Self::Eq),
            "ne" | "!=" => Ok(Self::Ne),
            "contains" | "~" => Ok(Self::Contains),
            "gt" | ">" => Ok(Self::Gt),
            "ge" | ">=" => Ok(Self::Ge),
            "lt" | "<" => Ok(Self::Lt),
            "le" | "<=" => Ok(Self::Le),
            other => Err(format!("unsupported row filter op `{other}`")),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RowFilter {
    pub column: String,
    pub op: FilterOp,
    pub value: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RowsQuery {
    pub offset: usize,
    pub limit: usize,
    pub sort_by: Option<String>,
    pub sort_desc: bool,
    pub search: Option<String>,
    pub filters: Vec<RowFilter>,
}

#[derive(Clone, Debug)]
pub struct ColumnMeta {
    pub name: String,
    pub ty: String,
    pub tags: Vec<String>,
    pub redacted: bool,
    pub redacted_marker: Option<String>,
}

impl ColumnMeta {
    #[must_use]
    pub fn to_json(&self) -> JsonValue {
        json_obj(vec![
            ("name", json_str(&self.name)),
            ("ty", json_str(&self.ty)),
            ("tags", json_arr(self.tags.iter().map(json_str).collect())),
            ("redacted", json_bool(self.redacted)),
            (
                "redacted_marker",
                self.redacted_marker
                    .as_ref()
                    .map_or(JsonValue::Null, json_str),
            ),
        ])
    }
}

#[derive(Clone, Debug)]
pub struct RowsPage {
    pub total_rows: usize,
    pub filtered_rows: usize,
    pub offset: usize,
    pub limit: usize,
    pub columns: Vec<ColumnMeta>,
    pub rows: Vec<Vec<JsonValue>>,
}

impl RowsPage {
    #[must_use]
    pub fn to_json(&self) -> JsonValue {
        json_obj(vec![
            ("total_rows", json_usize(self.total_rows)),
            ("filtered_rows", json_usize(self.filtered_rows)),
            ("offset", json_usize(self.offset)),
            ("limit", json_usize(self.limit)),
            (
                "columns",
                json_arr(self.columns.iter().map(ColumnMeta::to_json).collect()),
            ),
            (
                "rows",
                json_arr(self.rows.iter().map(|r| json_arr(r.clone())).collect()),
            ),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RowsError {
    BadRequest(String),
    Forbidden(String),
}

fn table_level_tags(lty: &LTy) -> TagSet {
    match &lty.ty {
        Ty::Table(tt) => tt.row_tags.union(&tt.order_tags).union(&lty.tags),
        _ => lty.tags.clone(),
    }
}

fn static_col_tags(lty: &LTy) -> HashMap<&str, TagSet> {
    let mut out = HashMap::new();
    if let Ty::Table(tt) = &lty.ty {
        for c in &tt.cols {
            out.insert(c.name.as_str(), c.tags.clone());
        }
    }
    out
}

#[must_use]
pub fn build_column_metas(cols: &[ColSpec], lty: &LTy, reveal: &TagSet) -> Vec<ColumnMeta> {
    let tbl_tags = table_level_tags(lty);
    let s_cols = static_col_tags(lty);
    cols.iter()
        .map(|c| {
            let mut eff = c.tags.union(&tbl_tags);
            if let Some(st) = s_cols.get(c.name.as_str()) {
                eff = eff.union(st);
            }
            let unauth = unallowed_tags(&eff, reveal);
            let redacted = !unauth.is_empty();
            ColumnMeta {
                name: c.name.clone(),
                ty: format_scalar_ty_name(&c.ty),
                tags: eff.elems().to_vec(),
                redacted,
                redacted_marker: redacted.then(|| redacted_marker(&unauth)),
            }
        })
        .collect()
}

/// Format a non-redacted scalar runtime value as JSON (preserving exact fixed-point decimals).
#[must_use]
pub fn val_cell_to_json(v: &Val) -> JsonValue {
    match v {
        Val::Unit | Val::OptNone => JsonValue::Null,
        Val::OptSome(inner) => val_cell_to_json(inner),
        Val::Bool(b) => json_bool(*b),
        Val::Int(n) => n.to_i64().map_or_else(|| json_str(n.to_string()), json_int),
        Val::Decimal(d) => json_str(render_decimal(d)),
        Val::Float(f) => json_f64(f.to_f64()),
        Val::Text(s) => json_str(s),
        Val::Bytes(bs) => match std::str::from_utf8(bs) {
            Ok(s) => json_str(s),
            Err(_) => {
                let mut hex = String::with_capacity(bs.len() * 2);
                for b in bs {
                    let _ = write!(hex, "{b:02x}");
                }
                json_str(hex)
            }
        },
        Val::Date(d) => {
            let s = d.to_i64().map_or_else(|| d.to_string(), format_iso_date);
            json_str(s)
        }
        Val::Timestamp(ts) => {
            let s = ts
                .to_i64()
                .map_or_else(|| ts.to_string(), format_iso_timestamp);
            json_str(s)
        }
        Val::Duration(us) => json_str(format!("{us}us")),
        other => json_str(render_public_val(other)),
    }
}

fn cell_search_text(v: &Val) -> String {
    match v {
        Val::Unit | Val::OptNone => String::new(),
        Val::OptSome(inner) => cell_search_text(inner),
        Val::Text(s) => s.clone(),
        Val::Date(d) => d.to_i64().map_or_else(|| d.to_string(), format_iso_date),
        Val::Timestamp(ts) => ts
            .to_i64()
            .map_or_else(|| ts.to_string(), format_iso_timestamp),
        Val::Decimal(d) => render_decimal(d),
        Val::Float(f) => format!("{}", f.to_f64()),
        other => render_public_val(other),
    }
}

fn unwrap_opt_val(v: &Val) -> Option<&Val> {
    match v {
        Val::Unit | Val::OptNone => None,
        Val::OptSome(inner) => unwrap_opt_val(inner),
        other => Some(other),
    }
}

fn cell_matches_filter(v: &Val, op: FilterOp, target: &str) -> bool {
    let text = cell_search_text(v);
    match op {
        FilterOp::Eq => {
            if let (Some(num_cell), Ok(num_tgt)) = (
                unwrap_opt_val(v).and_then(crate::oracle::value::unwrap_numeric_float),
                target.trim().parse::<f64>(),
            ) {
                return (num_cell - num_tgt).abs() <= f64::EPSILON * 16.0 || text == target;
            }
            text == target
        }
        FilterOp::Ne => !cell_matches_filter(v, FilterOp::Eq, target),
        FilterOp::Contains => text
            .to_ascii_lowercase()
            .contains(&target.to_ascii_lowercase()),
        FilterOp::Gt | FilterOp::Ge | FilterOp::Lt | FilterOp::Le => {
            let ord = if let (Some(num_cell), Ok(num_tgt)) = (
                unwrap_opt_val(v).and_then(crate::oracle::value::unwrap_numeric_float),
                target.trim().parse::<f64>(),
            ) {
                num_cell.partial_cmp(&num_tgt).unwrap_or(Ordering::Equal)
            } else {
                text.as_str().cmp(target)
            };
            match op {
                FilterOp::Gt => ord == Ordering::Greater,
                FilterOp::Ge => ord != Ordering::Less,
                FilterOp::Lt => ord == Ordering::Less,
                FilterOp::Le => ord != Ordering::Greater,
                _ => false,
            }
        }
    }
}

enum TableSourceRef<'a> {
    Columnar(&'a VmTable),
    RowMajor(&'a TableVal),
}

impl<'a> TableSourceRef<'a> {
    fn cols(&self) -> &'a [ColSpec] {
        match self {
            Self::Columnar(vm) => &vm.cols,
            Self::RowMajor(tv) => &tv.cols,
        }
    }

    fn total_rows(&self) -> usize {
        match self {
            Self::Columnar(vm) => vm.total_rows(),
            Self::RowMajor(tv) => tv.rows.len(),
        }
    }

    fn cell_at(&self, batch_idx: usize, row_idx: usize, col_idx: usize) -> Val {
        match self {
            Self::Columnar(vm) => vm.batches[batch_idx].cols[col_idx].get_val(row_idx),
            Self::RowMajor(tv) => tv.rows[row_idx].cells[col_idx].clone(),
        }
    }
}

/// Paginate, sort, and filter a cached `Val::Columnar(Arc<VmTable>)` or `Val::Table(TableVal)`
/// with strict redaction and no full-table materialization on fast pagination.
///
/// # Errors
/// Returns [`RowsError::Forbidden`] if `sort_by` or a filter targets a redacted column, or if
/// `search` is used on a table where all columns are redacted; [`RowsError::BadRequest`] on
/// non-table values or unknown column names.
pub fn query_table_rows(
    val: &Val,
    lty: &LTy,
    reveal: &TagSet,
    req: &RowsQuery,
) -> Result<RowsPage, RowsError> {
    let src = match val {
        Val::Columnar(vm) => TableSourceRef::Columnar(vm),
        Val::Table(tv) => TableSourceRef::RowMajor(tv),
        _ => {
            return Err(RowsError::BadRequest(
                "cell value is not a table".to_string(),
            ));
        }
    };

    let cols = src.cols();
    let metas = build_column_metas(cols, lty, reveal);
    let find_col = |name: &str| -> Result<usize, RowsError> {
        metas
            .iter()
            .position(|m| m.name == name)
            .ok_or_else(|| RowsError::BadRequest(format!("unknown column `{name}`")))
    };

    let sort_col_idx = match &req.sort_by {
        Some(name) => {
            let ci = find_col(name)?;
            if metas[ci].redacted {
                return Err(RowsError::Forbidden(format!(
                    "cannot sort by redacted column `{name}`"
                )));
            }
            Some(ci)
        }
        None => None,
    };

    let mut filter_specs: Vec<(usize, FilterOp, &str)> = Vec::with_capacity(req.filters.len());
    for f in &req.filters {
        let ci = find_col(&f.column)?;
        if metas[ci].redacted {
            return Err(RowsError::Forbidden(format!(
                "cannot filter by redacted column `{}`",
                f.column
            )));
        }
        filter_specs.push((ci, f.op, f.value.as_str()));
    }

    let search_lower = req
        .search
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_ascii_lowercase);
    if search_lower.is_some() && metas.iter().all(|m| m.redacted) {
        return Err(RowsError::Forbidden(
            "cannot search rows when all columns are redacted".to_string(),
        ));
    }
    let public_col_indices: Vec<usize> = metas
        .iter()
        .enumerate()
        .filter_map(|(i, m)| (!m.redacted).then_some(i))
        .collect();

    let limit = req.limit.clamp(1, MAX_ROWS_LIMIT);
    let offset = req.offset;
    let total_rows = src.total_rows();

    let encode_row = |batch_idx: usize, row_idx: usize| -> Vec<JsonValue> {
        metas
            .iter()
            .enumerate()
            .map(|(ci, meta)| {
                if let Some(marker) = &meta.redacted_marker {
                    json_str(marker)
                } else {
                    val_cell_to_json(&src.cell_at(batch_idx, row_idx, ci))
                }
            })
            .collect()
    };

    // Fast path: zero full-table copy when no sort/filter/search is active.
    if sort_col_idx.is_none() && filter_specs.is_empty() && search_lower.is_none() {
        let mut out_rows = Vec::with_capacity(limit.min(total_rows.saturating_sub(offset)));
        let mut skipped = 0usize;
        match src {
            TableSourceRef::Columnar(vm) => {
                'outer: for (bi, batch) in vm.batches.iter().enumerate() {
                    let active = batch.active_len();
                    if skipped + active <= offset {
                        skipped += active;
                        continue;
                    }
                    let start_pos = offset.saturating_sub(skipped);
                    skipped += start_pos;
                    if let Some(sel) = &batch.selection {
                        for &r_u16 in &sel[start_pos..] {
                            if out_rows.len() >= limit {
                                break 'outer;
                            }
                            out_rows.push(encode_row(bi, usize::from(r_u16)));
                        }
                    } else {
                        for r in start_pos..batch.len {
                            if out_rows.len() >= limit {
                                break 'outer;
                            }
                            out_rows.push(encode_row(bi, r));
                        }
                    }
                }
            }
            TableSourceRef::RowMajor(tv) => {
                let end = (offset + limit).min(tv.rows.len());
                if offset < end {
                    for ri in offset..end {
                        out_rows.push(encode_row(0, ri));
                    }
                }
            }
        }
        return Ok(RowsPage {
            total_rows,
            filtered_rows: total_rows,
            offset,
            limit,
            columns: metas,
            rows: out_rows,
        });
    }

    // Filtered / sorted path over lightweight `(batch_idx, row_idx)` coordinates.
    let mut matched: Vec<(usize, usize)> = Vec::new();
    let row_matches = |bi: usize, ri: usize| -> bool {
        for &(ci, op, tgt) in &filter_specs {
            let v = src.cell_at(bi, ri, ci);
            if !cell_matches_filter(&v, op, tgt) {
                return false;
            }
        }
        if let Some(ref needle) = search_lower {
            let hit = public_col_indices.iter().any(|&ci| {
                let v = src.cell_at(bi, ri, ci);
                cell_search_text(&v).to_ascii_lowercase().contains(needle)
            });
            if !hit {
                return false;
            }
        }
        true
    };

    match src {
        TableSourceRef::Columnar(vm) => {
            for (bi, batch) in vm.batches.iter().enumerate() {
                if let Some(sel) = &batch.selection {
                    for &r_u16 in sel {
                        let ri = usize::from(r_u16);
                        if row_matches(bi, ri) {
                            matched.push((bi, ri));
                        }
                    }
                } else {
                    for ri in 0..batch.len {
                        if row_matches(bi, ri) {
                            matched.push((bi, ri));
                        }
                    }
                }
            }
        }
        TableSourceRef::RowMajor(tv) => {
            for ri in 0..tv.rows.len() {
                if row_matches(0, ri) {
                    matched.push((0, ri));
                }
            }
        }
    }

    if let Some(sci) = sort_col_idx {
        let mut keyed: Vec<(Val, usize, usize)> = matched
            .into_iter()
            .map(|(bi, ri)| (src.cell_at(bi, ri, sci), bi, ri))
            .collect();
        keyed.sort_by(|a, b| {
            let ord = val_cmp(&a.0, &b.0);
            if req.sort_desc { ord.reverse() } else { ord }
        });
        matched = keyed.into_iter().map(|(_, bi, ri)| (bi, ri)).collect();
    }

    let filtered_rows = matched.len();
    let end = (offset + limit).min(filtered_rows);
    let mut out_rows = Vec::new();
    if offset < end {
        for &(bi, ri) in &matched[offset..end] {
            out_rows.push(encode_row(bi, ri));
        }
    }

    Ok(RowsPage {
        total_rows,
        filtered_rows,
        offset,
        limit,
        columns: metas,
        rows: out_rows,
    })
}

/// Compute a redacted JSON dataset profile from either a cached `ProfileVal` or a table value.
#[must_use]
pub fn compute_profile_json(val: &Val, lty: &LTy, reveal: &TagSet) -> Option<JsonValue> {
    match val {
        Val::Profile(pv) => Some(profile_val_to_json(pv, lty, reveal)),
        Val::Columnar(vm) => {
            let tbl_tags = table_level_tags(lty);
            let unauth_tbl = unallowed_tags(&tbl_tags, reveal);
            let eff_row_tags = tbl_tags.diff(reveal);
            let s_cols = static_col_tags(lty);
            let static_pairs: Vec<(Ident, TagSet)> = s_cols
                .into_iter()
                .map(|(k, t)| (k.to_string(), t.diff(reveal)))
                .collect();
            let mut stripped_vm;
            let vm_ref = if reveal.is_empty() {
                vm.as_ref()
            } else {
                stripped_vm = (**vm).clone();
                for c in &mut stripped_vm.cols {
                    c.tags = c.tags.diff(reveal);
                }
                &stripped_vm
            };
            let pv = profile_vm_table(vm_ref, &eff_row_tags, &static_pairs);
            let p_lty = LTy::new(Ty::Profile(unauth_tbl.clone()), unauth_tbl);
            Some(profile_val_to_json(&pv, &p_lty, reveal))
        }
        Val::Table(tv) => {
            let tbl_tags = table_level_tags(lty);
            let unauth_tbl = unallowed_tags(&tbl_tags, reveal);
            let eff_row_tags = tbl_tags.diff(reveal);
            let s_cols = static_col_tags(lty);
            let static_pairs: Vec<(Ident, TagSet)> = s_cols
                .into_iter()
                .map(|(k, t)| (k.to_string(), t.diff(reveal)))
                .collect();
            let mut stripped_tv;
            let tv_ref = if reveal.is_empty() {
                tv
            } else {
                stripped_tv = tv.clone();
                for c in &mut stripped_tv.cols {
                    c.tags = c.tags.diff(reveal);
                }
                &stripped_tv
            };
            let pv = profile_table(tv_ref, &eff_row_tags, &static_pairs);
            let p_lty = LTy::new(Ty::Profile(unauth_tbl.clone()), unauth_tbl);
            Some(profile_val_to_json(&pv, &p_lty, reveal))
        }
        _ => None,
    }
}

/// Convert a [`ProfileVal`] into privacy-redacted JSON.
#[must_use]
pub fn profile_val_to_json(pv: &ProfileVal, lty: &LTy, reveal: &TagSet) -> JsonValue {
    let table_tags = match &lty.ty {
        Ty::Profile(ptags) => lty.tags.union(ptags),
        _ => lty.tags.clone(),
    };
    let table_unallowed = unallowed_tags(&table_tags, reveal);
    let whole_table_redacted = !table_unallowed.is_empty();
    let table_marker = whole_table_redacted.then(|| redacted_marker(&table_unallowed));

    let cols = pv
        .cols
        .iter()
        .map(|c| {
            let col_tagset = TagSet::of_list(c.redacted_tags.clone()).union(&table_unallowed);
            let unauth = unallowed_tags(&col_tagset, reveal);
            let redacted = whole_table_redacted || !unauth.is_empty();
            if redacted {
                let marker = table_marker
                    .clone()
                    .unwrap_or_else(|| redacted_marker(&unauth));
                let mut tags = unauth.elems().to_vec();
                tags.sort();
                json_obj(vec![
                    ("col_name", json_str(&c.col_name)),
                    ("ty_name", json_str(&c.ty_name)),
                    (
                        "row_count",
                        if whole_table_redacted {
                            JsonValue::Null
                        } else {
                            json_usize(c.row_count)
                        },
                    ),
                    (
                        "null_count",
                        if whole_table_redacted {
                            JsonValue::Null
                        } else {
                            c.null_count.map_or(JsonValue::Null, json_usize)
                        },
                    ),
                    (
                        "distinct_count",
                        if whole_table_redacted {
                            JsonValue::Null
                        } else {
                            c.distinct_count.map_or(JsonValue::Null, json_usize)
                        },
                    ),
                    (
                        "null_pct",
                        if whole_table_redacted {
                            JsonValue::Null
                        } else {
                            c.null_pct.map_or(JsonValue::Null, |f| json_f64(f.to_f64()))
                        },
                    ),
                    ("min_display", json_str(&marker)),
                    ("max_display", json_str(&marker)),
                    ("mean", JsonValue::Null),
                    ("stddev", JsonValue::Null),
                    ("min", JsonValue::Null),
                    ("p25", JsonValue::Null),
                    ("median", JsonValue::Null),
                    ("p75", JsonValue::Null),
                    ("max", JsonValue::Null),
                    ("sparkline", JsonValue::Null),
                    ("top_values", json_arr(Vec::new())),
                    ("redacted", json_bool(true)),
                    (
                        "redacted_tags",
                        json_arr(tags.into_iter().map(JsonValue::Str).collect()),
                    ),
                ])
            } else {
                let top_vals = c
                    .top_values
                    .iter()
                    .map(|(v, cnt)| {
                        json_obj(vec![("value", json_str(v)), ("count", json_usize(*cnt))])
                    })
                    .collect();
                json_obj(vec![
                    ("col_name", json_str(&c.col_name)),
                    ("ty_name", json_str(&c.ty_name)),
                    ("row_count", json_usize(c.row_count)),
                    (
                        "null_count",
                        c.null_count.map_or(JsonValue::Null, json_usize),
                    ),
                    (
                        "distinct_count",
                        c.distinct_count.map_or(JsonValue::Null, json_usize),
                    ),
                    (
                        "null_pct",
                        c.null_pct.map_or(JsonValue::Null, |f| json_f64(f.to_f64())),
                    ),
                    (
                        "min_display",
                        c.min_display.as_ref().map_or(JsonValue::Null, json_str),
                    ),
                    (
                        "max_display",
                        c.max_display.as_ref().map_or(JsonValue::Null, json_str),
                    ),
                    (
                        "mean",
                        c.mean.map_or(JsonValue::Null, |f| json_f64(f.to_f64())),
                    ),
                    (
                        "stddev",
                        c.stddev.map_or(JsonValue::Null, |f| json_f64(f.to_f64())),
                    ),
                    (
                        "min",
                        c.min.map_or(JsonValue::Null, |f| json_f64(f.to_f64())),
                    ),
                    (
                        "p25",
                        c.p25.map_or(JsonValue::Null, |f| json_f64(f.to_f64())),
                    ),
                    (
                        "median",
                        c.median.map_or(JsonValue::Null, |f| json_f64(f.to_f64())),
                    ),
                    (
                        "p75",
                        c.p75.map_or(JsonValue::Null, |f| json_f64(f.to_f64())),
                    ),
                    (
                        "max",
                        c.max.map_or(JsonValue::Null, |f| json_f64(f.to_f64())),
                    ),
                    (
                        "sparkline",
                        c.sparkline.as_ref().map_or(JsonValue::Null, json_str),
                    ),
                    ("top_values", json_arr(top_vals)),
                    ("redacted", json_bool(false)),
                    ("redacted_tags", json_arr(Vec::new())),
                ])
            }
        })
        .collect();

    json_obj(vec![
        ("redacted", json_bool(whole_table_redacted)),
        (
            "redacted_reason",
            table_marker.map_or(JsonValue::Null, JsonValue::Str),
        ),
        ("columns", json_arr(cols)),
    ])
}

/// Check whether a chart value is safe to render as SVG; returns `Err(marker)` if redacted.
///
/// # Errors
/// Returns `redacted_marker` string if sensitivity tags exceed `reveal`.
pub fn check_chart_export_allowed(lty: &LTy, reveal: &TagSet) -> Result<(), String> {
    let tags = match &lty.ty {
        Ty::Chart(ctags) => lty.tags.union(ctags),
        _ => lty.tags.clone(),
    };
    let unauth = unallowed_tags(&tags, reveal);
    if unauth.is_empty() {
        Ok(())
    } else {
        Err(redacted_marker(&unauth))
    }
}

/// Convert any evaluated Dana cell value into a structured, strictly redacted JSON summary.
#[must_use]
pub fn cell_value_to_json(
    cell_id: &str,
    val: &Val,
    lty: &LTy,
    reveal: &TagSet,
    struct_layouts: &HashMap<Ident, StructLayout>,
) -> JsonValue {
    match (val, &lty.ty) {
        (Val::Columnar(_) | Val::Table(_), Ty::Table(_)) => {
            let page = query_table_rows(
                val,
                lty,
                reveal,
                &RowsQuery {
                    offset: 0,
                    limit: DEFAULT_PREVIEW_ROWS,
                    ..RowsQuery::default()
                },
            );
            let prof = compute_profile_json(val, lty, reveal).unwrap_or(JsonValue::Null);
            match page {
                Ok(p) => json_obj(vec![
                    ("kind", json_str("table")),
                    ("row_count", json_usize(p.total_rows)),
                    ("page", p.to_json()),
                    ("profile", prof),
                ]),
                Err(_) => json_obj(vec![
                    ("kind", json_str("table")),
                    ("row_count", json_usize(0)),
                ]),
            }
        }
        (Val::Profile(_), _) => {
            let prof = profile_val_to_json(
                match val {
                    Val::Profile(p) => p,
                    _ => unreachable!(),
                },
                lty,
                reveal,
            );
            json_obj(vec![("kind", json_str("profile")), ("profile", prof)])
        }
        (Val::Chart(cv), _) => {
            if let Err(marker) = check_chart_export_allowed(lty, reveal) {
                json_obj(vec![
                    ("kind", json_str("chart")),
                    ("redacted", json_bool(true)),
                    ("text", json_str(marker)),
                ])
            } else {
                let pts = cv.series.first().map_or(0, Vec::len);
                json_obj(vec![
                    ("kind", json_str("chart")),
                    ("redacted", json_bool(false)),
                    ("chart_kind", json_str(format!("{:?}", cv.kind))),
                    ("title", json_str(&cv.title)),
                    (
                        "col_names",
                        json_arr(cv.col_names.iter().map(json_str).collect()),
                    ),
                    ("point_count", json_usize(pts)),
                    (
                        "chart_url",
                        json_str(format!("/v1/cells/{cell_id}/chart.svg")),
                    ),
                ])
            }
        }
        (Val::DynTable { headers, rows }, Ty::DynamicTable(dtags)) => {
            let unauth = unallowed_tags(&lty.tags.union(dtags), reveal);
            if !unauth.is_empty() {
                return json_obj(vec![
                    ("kind", json_str("redacted")),
                    ("text", json_str(redacted_marker(&unauth))),
                ]);
            }
            let headers = if lty.tags.union(dtags).remove("untrusted").is_empty() {
                json_arr(headers.iter().map(json_str).collect())
            } else {
                json_arr(
                    (1..=headers.len())
                        .map(|index| json_str(format!("col_{index}")))
                        .collect(),
                )
            };
            json_obj(vec![
                ("kind", json_str("dynamic_table")),
                ("row_count", json_usize(rows.len())),
                ("headers", headers),
                (
                    "rows",
                    json_arr(
                        rows.iter()
                            .take(DEFAULT_PREVIEW_ROWS)
                            .map(|r| json_arr(r.iter().map(val_cell_to_json).collect()))
                            .collect(),
                    ),
                ),
            ])
        }
        _ => {
            let unauth = unallowed_tags(&lty.tags, reveal);
            if !unauth.is_empty() {
                return json_obj(vec![
                    ("kind", json_str("redacted")),
                    ("text", json_str(redacted_marker(&unauth))),
                ]);
            }
            let rendered = crate::repl::format_repl_value(val, lty, reveal, struct_layouts);
            let raw_json = scalar_or_composite_json(val, lty, reveal, struct_layouts);
            json_obj(vec![
                ("kind", json_str("value")),
                ("text", json_str(rendered)),
                ("value", raw_json),
            ])
        }
    }
}

fn scalar_or_composite_json(
    val: &Val,
    lty: &LTy,
    reveal: &TagSet,
    struct_layouts: &HashMap<Ident, StructLayout>,
) -> JsonValue {
    let unauth = unallowed_tags(&lty.tags, reveal);
    if !unauth.is_empty() {
        return json_str(redacted_marker(&unauth));
    }
    match (val, &lty.ty) {
        (Val::OptNone, _) => JsonValue::Null,
        (Val::OptSome(inner), Ty::Option(it)) => scalar_or_composite_json(
            inner,
            &LTy::new((**it).clone(), lty.tags.clone()),
            reveal,
            struct_layouts,
        ),
        (Val::List(xs), Ty::List(it)) => json_arr(
            xs.iter()
                .map(|x| {
                    scalar_or_composite_json(
                        x,
                        &LTy::new(it.ty.clone(), it.tags.union(&lty.tags)),
                        reveal,
                        struct_layouts,
                    )
                })
                .collect(),
        ),
        (Val::Tuple(xs), Ty::Tuple(ts)) => json_arr(
            xs.iter()
                .zip(ts)
                .map(|(x, tl)| {
                    scalar_or_composite_json(
                        x,
                        &LTy::new(tl.ty.clone(), tl.tags.union(&lty.tags)),
                        reveal,
                        struct_layouts,
                    )
                })
                .collect(),
        ),
        (Val::Map(kvs), Ty::Map { key, val: vt }) => json_arr(
            kvs.iter()
                .map(|(k, v)| {
                    json_obj(vec![
                        (
                            "key",
                            scalar_or_composite_json(
                                k,
                                &LTy::new(key.ty.clone(), key.tags.union(&lty.tags)),
                                reveal,
                                struct_layouts,
                            ),
                        ),
                        (
                            "value",
                            scalar_or_composite_json(
                                v,
                                &LTy::new(vt.ty.clone(), vt.tags.union(&lty.tags)),
                                reveal,
                                struct_layouts,
                            ),
                        ),
                    ])
                })
                .collect(),
        ),
        (Val::Ctor { fields, .. }, Ty::Data(data_name)) => {
            if let Some(layout) = struct_layouts.get(data_name) {
                let mut pairs = Vec::with_capacity(fields.len() + 1);
                if !layout.name.is_empty() {
                    pairs.push(("_ctor".to_string(), json_str(&layout.name)));
                }
                for ((fname, flty), fv) in layout
                    .field_names
                    .iter()
                    .zip(&layout.field_ltys)
                    .zip(fields)
                {
                    let eff = LTy::new(flty.ty.clone(), flty.tags.union(&lty.tags));
                    pairs.push((
                        fname.clone(),
                        scalar_or_composite_json(fv, &eff, reveal, struct_layouts),
                    ));
                }
                json_obj_owned(pairs)
            } else {
                json_str(crate::repl::format_repl_value(
                    val,
                    lty,
                    reveal,
                    struct_layouts,
                ))
            }
        }
        (
            Val::LinearModel {
                slope,
                intercept,
                r2,
            },
            _,
        ) => json_obj(vec![
            ("slope", json_f64(slope.to_f64())),
            ("intercept", json_f64(intercept.to_f64())),
            ("r_squared", json_f64(r2.to_f64())),
        ]),
        (Val::StatTest { stat, p_value }, _) => json_obj(vec![
            ("stat", json_f64(stat.to_f64())),
            ("p_value", json_f64(p_value.to_f64())),
        ]),
        (Val::Report(rep), Ty::Report(rtags)) => {
            let unauth_r = unallowed_tags(&lty.tags.union(rtags), reveal);
            if !unauth_r.is_empty() {
                json_str(redacted_marker(&unauth_r))
            } else {
                json_obj(vec![
                    ("title", json_str(&rep.title)),
                    (
                        "summaries",
                        json_arr(rep.summaries.iter().map(json_str).collect()),
                    ),
                    ("chart_count", json_usize(rep.charts.len())),
                    ("table_count", json_usize(rep.tables.len())),
                ])
            }
        }
        _ => val_cell_to_json(val),
    }
}

/// Format an error JSON payload safely (never leaking unredacted data).
#[must_use]
pub fn json_error_body(message: &str) -> String {
    let mut s = String::from("{\"error\":");
    push_json_string(&mut s, message);
    s.push('}');
    s
}

/// Serialize a [`JsonValue`] cleanly into compact JSON.
#[must_use]
pub fn serialize_json(v: &JsonValue) -> String {
    to_json_compact(v)
}
