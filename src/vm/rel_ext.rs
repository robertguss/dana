//! Phase 2 relational table operators (`src/vm/rel_ext.rs`):
//! `anti_join`, `semi_join`, `asof_join`, `union_by_name`, and `pivot_wider`.

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::core::syntax::{AggKind, ColSpec, ScalarTy, TagSet};
use crate::oracle::value::{TableRow, TableVal, Val, render_public_val, val_cmp, val_eq};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AsofDir {
    Backward,
    Forward,
    Nearest,
}

static NONE_VAL: Val = Val::OptNone;

/// Keep rows in `left` whose `key_col` has NO match in `right`.
///
/// # Errors
/// Returns an error string if `key_col` is absent in either table.
pub fn anti_join_tables(
    left: &TableVal,
    right: &TableVal,
    key_col: &str,
) -> Result<TableVal, String> {
    let l_idx = left
        .cols
        .iter()
        .position(|c| c.name == key_col)
        .ok_or_else(|| format!("anti_join: missing left column `.{key_col}`"))?;
    let r_idx = right
        .cols
        .iter()
        .position(|c| c.name == key_col)
        .ok_or_else(|| format!("anti_join: missing right column `.{key_col}`"))?;
    let r_keys: Vec<&Val> = right
        .rows
        .iter()
        .filter_map(|r| r.cells.get(r_idx))
        .filter(|v| !matches!(v, Val::OptNone))
        .collect();
    let rows = left
        .rows
        .iter()
        .filter(|lr| {
            let lv = lr.cells.get(l_idx).unwrap_or(&NONE_VAL);
            matches!(lv, Val::OptNone) || !r_keys.iter().any(|rv| val_eq(lv, rv))
        })
        .cloned()
        .collect();
    Ok(TableVal {
        cols: left.cols.clone(),
        rows,
    })
}

/// Keep rows in `left` whose `key_col` has AT LEAST ONE match in `right` (without duplicating left rows).
///
/// # Errors
/// Returns an error string if `key_col` is absent in either table.
pub fn semi_join_tables(
    left: &TableVal,
    right: &TableVal,
    key_col: &str,
) -> Result<TableVal, String> {
    let l_idx = left
        .cols
        .iter()
        .position(|c| c.name == key_col)
        .ok_or_else(|| format!("semi_join: missing left column `.{key_col}`"))?;
    let r_idx = right
        .cols
        .iter()
        .position(|c| c.name == key_col)
        .ok_or_else(|| format!("semi_join: missing right column `.{key_col}`"))?;
    let r_keys: Vec<&Val> = right
        .rows
        .iter()
        .filter_map(|r| r.cells.get(r_idx))
        .filter(|v| !matches!(v, Val::OptNone))
        .collect();
    let rows = left
        .rows
        .iter()
        .filter(|lr| {
            let lv = lr.cells.get(l_idx).unwrap_or(&NONE_VAL);
            !matches!(lv, Val::OptNone) && r_keys.iter().any(|rv| val_eq(lv, rv))
        })
        .cloned()
        .collect();
    Ok(TableVal {
        cols: left.cols.clone(),
        rows,
    })
}

/// Temporal / ordered `asof_join` matching each left row to the closest right row on `on_col`
/// (optionally partitioned by exact `by_col`).
///
/// # Errors
/// Returns an error string if required join columns are absent.
pub fn asof_join_tables(
    left: &TableVal,
    right: &TableVal,
    by_col: Option<&str>,
    on_col: &str,
    dir: AsofDir,
) -> Result<TableVal, String> {
    let l_on = left
        .cols
        .iter()
        .position(|c| c.name == on_col)
        .ok_or_else(|| format!("asof_join: missing left column `.{on_col}`"))?;
    let r_on = right
        .cols
        .iter()
        .position(|c| c.name == on_col)
        .ok_or_else(|| format!("asof_join: missing right column `.{on_col}`"))?;
    let l_by = match by_col {
        Some(b) => Some(
            left.cols
                .iter()
                .position(|c| c.name == b)
                .ok_or_else(|| format!("asof_join: missing left by column `.{b}`"))?,
        ),
        None => None,
    };
    let r_by = match by_col {
        Some(b) => Some(
            right
                .cols
                .iter()
                .position(|c| c.name == b)
                .ok_or_else(|| format!("asof_join: missing right by column `.{b}`"))?,
        ),
        None => None,
    };

    let mut out_cols = left.cols.clone();
    let mut right_keep = Vec::new();
    for (ci, c) in right.cols.iter().enumerate() {
        if ci == r_on || r_by == Some(ci) {
            continue;
        }
        right_keep.push(ci);
        let opt_ty = if c.ty.is_option() {
            c.ty.clone()
        } else {
            ScalarTy::Option(Box::new(c.ty.clone()))
        };
        out_cols.push(ColSpec {
            name: c.name.clone(),
            ty: opt_ty,
            tags: c.tags.clone(),
            bucketed: false,
            agg_kind: AggKind::Raw,
        });
    }

    let mut out_rows = Vec::with_capacity(left.rows.len());
    for lr in &left.rows {
        let lv_on = &lr.cells[l_on];
        let mut best: Option<&TableRow> = None;
        for rr in &right.rows {
            if let (Some(lb), Some(rb)) = (l_by, r_by)
                && !val_eq(&lr.cells[lb], &rr.cells[rb])
            {
                continue;
            }
            let rv_on = &rr.cells[r_on];
            let ord = val_cmp(rv_on, lv_on);
            let eligible = match dir {
                AsofDir::Backward => ord != std::cmp::Ordering::Greater,
                AsofDir::Forward => ord != std::cmp::Ordering::Less,
                AsofDir::Nearest => true,
            };
            if !eligible {
                continue;
            }
            best = match best {
                None => Some(rr),
                Some(prev) => {
                    let keep_new = match dir {
                        AsofDir::Backward => {
                            val_cmp(rv_on, &prev.cells[r_on]) == std::cmp::Ordering::Greater
                        }
                        AsofDir::Forward => {
                            val_cmp(rv_on, &prev.cells[r_on]) == std::cmp::Ordering::Less
                        }
                        AsofDir::Nearest => {
                            let dl =
                                crate::oracle::value::unwrap_numeric_float(lv_on).unwrap_or(0.0);
                            let dn = (crate::oracle::value::unwrap_numeric_float(rv_on)
                                .unwrap_or(0.0)
                                - dl)
                                .abs();
                            let dp =
                                (crate::oracle::value::unwrap_numeric_float(&prev.cells[r_on])
                                    .unwrap_or(0.0)
                                    - dl)
                                    .abs();
                            dn < dp
                        }
                    };
                    if keep_new { Some(rr) } else { Some(prev) }
                }
            };
        }
        let mut cells = lr.cells.clone();
        for &rci in &right_keep {
            match best {
                Some(rr) => {
                    let v = rr.cells[rci].clone();
                    if right.cols[rci].ty.is_option() {
                        cells.push(v);
                    } else {
                        cells.push(Val::OptSome(Box::new(v)));
                    }
                }
                None => cells.push(Val::OptNone),
            }
        }
        out_rows.push(TableRow {
            cells,
            group_meta: None,
        });
    }

    Ok(TableVal {
        cols: out_cols,
        rows: out_rows,
    })
}

/// Stack tables by column name, widening absent columns to `Option(T)` and conservatively
/// unioning sensitivity tags across matching column names.
///
/// # Errors
/// Returns an error string if `tables` is empty.
pub fn union_by_name_tables(tables: &[TableVal]) -> Result<TableVal, String> {
    if tables.is_empty() {
        return Err("union_by_name requires at least one table".to_string());
    }
    let mut col_order: Vec<String> = Vec::new();
    let mut col_map: HashMap<String, (ScalarTy, TagSet, usize)> = HashMap::new();
    for tv in tables {
        let mut seen = HashSet::new();
        for c in &tv.cols {
            seen.insert(c.name.as_str());
            if let Some((ty, tags, count)) = col_map.get_mut(&c.name) {
                *tags = tags.union(&c.tags);
                *count += 1;
                if c.ty.is_option() && !ty.is_option() {
                    *ty = c.ty.clone();
                }
            } else {
                col_order.push(c.name.clone());
                col_map.insert(c.name.clone(), (c.ty.clone(), c.tags.clone(), 1));
            }
        }
    }
    let n_tables = tables.len();
    let cols: Vec<ColSpec> = col_order
        .iter()
        .map(|name| {
            let (ty, tags, count) = col_map[name].clone();
            let final_ty = if count < n_tables && !ty.is_option() {
                ScalarTy::Option(Box::new(ty))
            } else {
                ty
            };
            ColSpec {
                name: name.clone(),
                ty: final_ty,
                tags,
                bucketed: false,
                agg_kind: AggKind::Raw,
            }
        })
        .collect();

    let mut rows = Vec::new();
    for tv in tables {
        let idx_map: HashMap<&str, usize> = tv
            .cols
            .iter()
            .enumerate()
            .map(|(i, c)| (c.name.as_str(), i))
            .collect();
        for r in &tv.rows {
            let mut cells = Vec::with_capacity(cols.len());
            for c in &cols {
                match idx_map.get(c.name.as_str()) {
                    Some(&ci) => {
                        let v = r.cells[ci].clone();
                        if c.ty.is_option() && !tv.cols[ci].ty.is_option() {
                            cells.push(Val::OptSome(Box::new(v)));
                        } else {
                            cells.push(v);
                        }
                    }
                    None => cells.push(Val::OptNone),
                }
            }
            rows.push(TableRow {
                cells,
                group_meta: None,
            });
        }
    }

    Ok(TableVal { cols, rows })
}

/// Pivot long rows into wide columns keyed by `id_col`, spreading distinct `names_from` labels
/// into new columns populated from `values_from` (preserving sensitivity tags).
///
/// # Errors
/// Returns an error string if required columns are missing or `names_from` is sensitivity-tagged.
pub fn pivot_wider_table(
    tv: &TableVal,
    id_col: &str,
    names_from: &str,
    values_from: &str,
) -> Result<TableVal, String> {
    let id_i = tv
        .cols
        .iter()
        .position(|c| c.name == id_col)
        .ok_or_else(|| format!("pivot_wider: missing id column `.{id_col}`"))?;
    let nf_i = tv
        .cols
        .iter()
        .position(|c| c.name == names_from)
        .ok_or_else(|| format!("pivot_wider: missing names_from column `.{names_from}`"))?;
    let vf_i = tv
        .cols
        .iter()
        .position(|c| c.name == values_from)
        .ok_or_else(|| format!("pivot_wider: missing values_from column `.{values_from}`"))?;
    if !tv.cols[nf_i].tags.is_empty() {
        return Err(format!(
            "pivot_wider: cannot pivot sensitive column `.{names_from}` into schema column names"
        ));
    }

    let mut wide_names: Vec<String> = Vec::new();
    let mut name_set: HashSet<String> = HashSet::new();
    let mut grouped: BTreeMap<String, (Val, HashMap<String, Val>)> = BTreeMap::new();
    for r in &tv.rows {
        let id_v = r.cells[id_i].clone();
        let id_k = render_public_val(&id_v);
        let col_k = render_public_val(&r.cells[nf_i]);
        if name_set.insert(col_k.clone()) {
            wide_names.push(col_k.clone());
        }
        let val = r.cells[vf_i].clone();
        let entry = grouped
            .entry(id_k)
            .or_insert_with(|| (id_v, HashMap::new()));
        entry.1.insert(col_k, val);
    }

    let vf_spec = &tv.cols[vf_i];
    let opt_vf_ty = if vf_spec.ty.is_option() {
        vf_spec.ty.clone()
    } else {
        ScalarTy::Option(Box::new(vf_spec.ty.clone()))
    };
    let mut cols = vec![tv.cols[id_i].clone()];
    for wn in &wide_names {
        cols.push(ColSpec {
            name: wn.clone(),
            ty: opt_vf_ty.clone(),
            tags: vf_spec.tags.clone(),
            bucketed: false,
            agg_kind: AggKind::Raw,
        });
    }

    let mut rows = Vec::with_capacity(grouped.len());
    for (_, (id_v, map)) in grouped {
        let mut cells = vec![id_v];
        for wn in &wide_names {
            match map.get(wn) {
                Some(v) => {
                    if vf_spec.ty.is_option() {
                        cells.push(v.clone());
                    } else {
                        cells.push(Val::OptSome(Box::new(v.clone())));
                    }
                }
                None => cells.push(Val::OptNone),
            }
        }
        rows.push(TableRow {
            cells,
            group_meta: None,
        });
    }

    Ok(TableVal { cols, rows })
}
