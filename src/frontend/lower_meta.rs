#![forbid(unsafe_code)]
use crate::{
    frontend::{
        Diagnostic, Span,
        ast::{Ident, RawNum},
        grain::{RiskCause, explain_non_additive_expr, first_expr_cause},
        literal::parse_pos_usize,
        lower::LowerState,
        privacy::is_certified_person_id,
    },
    ir::{Kind, Op, Risk, TableTy},
};
use std::collections::BTreeSet;

impl<'a> LowerState<'a> {
    pub(super) fn record_risk_causes(&mut self, idx: usize, op: &Op, ty: &TableTy, span: Span) {
        let mut updates: Vec<(String, RiskCause)> = Vec::new();
        match op {
            Op::Where(j, _)
            | Op::Select(j, _)
            | Op::Drop(j, _)
            | Op::Sort(j, _)
            | Op::Limit(j, _)
            | Op::Distinct(j)
            | Op::Shuffle(j)
            | Op::Declassify(j, ..)
            | Op::Groups(j, ..)
            | Op::Cells(j, ..) => {
                for f in &ty.0 {
                    if f.3.0 != Risk::Current
                        && let Some(c) = self.meta.risk_causes.get(&(*j, f.0.clone()))
                    {
                        updates.push((f.0.clone(), c.clone()));
                    }
                }
            }
            Op::Redact(j, ns) => {
                for f in &ty.0 {
                    if !ns.contains(&f.0)
                        && f.3.0 != Risk::Current
                        && let Some(c) = self.meta.risk_causes.get(&(*j, f.0.clone()))
                    {
                        updates.push((f.0.clone(), c.clone()));
                    }
                }
            }
            Op::Pseudonymize(j, target, ..) => {
                for f in &ty.0 {
                    if f.0 != *target
                        && f.3.0 != Risk::Current
                        && let Some(c) = self.meta.risk_causes.get(&(*j, f.0.clone()))
                    {
                        updates.push((f.0.clone(), c.clone()));
                    }
                }
            }
            Op::Dedupe(j, _) => {
                for f in &ty.0 {
                    if f.3.0 != Risk::Current
                        && let Some(c) = self.meta.risk_causes.get(&(*j, f.0.clone()))
                    {
                        updates.push((f.0.clone(), c.clone()));
                    }
                }
            }
            Op::Rename(j, pairs) => {
                for f in &ty.0 {
                    if f.3.0 != Risk::Current {
                        let old = pairs
                            .iter()
                            .find(|(n, _)| *n == f.0)
                            .map_or(f.0.as_str(), |(_, o)| o.as_str());
                        if let Some(c) = self.meta.risk_causes.get(&(*j, old.to_owned())) {
                            updates.push((f.0.clone(), c.clone()));
                        }
                    }
                }
            }
            Op::Derive(j, binds) => {
                for f in &ty.0 {
                    if f.3.0 == Risk::Current {
                        continue;
                    }
                    if let Some((_, e)) = binds.iter().find(|(n, _)| *n == f.0) {
                        if let Some(c) = first_expr_cause(*j, e, &self.meta.risk_causes) {
                            updates.push((f.0.clone(), c));
                        } else {
                            updates.push((
                                f.0.clone(),
                                RiskCause::ExprNonAdditive {
                                    span,
                                    reason: explain_non_additive_expr(e),
                                },
                            ));
                        }
                    } else if let Some(c) = self.meta.risk_causes.get(&(*j, f.0.clone())) {
                        updates.push((f.0.clone(), c.clone()));
                    }
                }
            }
            Op::Join(kind, a, b, on) => {
                let left_ty = &self.program.2[*a].0;
                let right_ty = &self.program.2[*b].0;
                let l_cov = left_ty.3.covers(on);
                let r_cov = right_ty.3.covers(on);
                let v_name = join_kw(*kind);
                for f in &ty.0 {
                    if f.3.0 == Risk::Current {
                        continue;
                    }
                    let in_left = left_ty.field(&f.0).is_ok();
                    let in_right = right_ty.field(&f.0).is_ok();
                    let existing = if in_left {
                        self.meta.risk_causes.get(&(*a, f.0.clone())).or_else(|| {
                            if in_right {
                                self.meta.risk_causes.get(&(*b, f.0.clone()))
                            } else {
                                None
                            }
                        })
                    } else {
                        self.meta.risk_causes.get(&(*b, f.0.clone()))
                    };
                    if let Some(c) = existing {
                        updates.push((f.0.clone(), c.clone()));
                    } else {
                        let dedupe_hint = if in_left && !r_cov {
                            left_ty
                                .3
                                .0
                                .iter()
                                .find(|k| {
                                    !k.is_empty()
                                        && crate::ir::grain::recoverable(&self.program, *a, &f.0, k)
                                })
                                .map(|k| {
                                    k.iter()
                                        .map(|c| format!(".{c}"))
                                        .collect::<Vec<_>>()
                                        .join(", ")
                                })
                        } else if in_right && !l_cov {
                            right_ty
                                .3
                                .0
                                .iter()
                                .find(|k| {
                                    !k.is_empty()
                                        && !kind.outer()
                                        && crate::ir::grain::recoverable(&self.program, *b, &f.0, k)
                                })
                                .map(|k| {
                                    k.iter()
                                        .map(|c| format!(".{c}"))
                                        .collect::<Vec<_>>()
                                        .join(", ")
                                })
                        } else {
                            None
                        };
                        updates.push((
                            f.0.clone(),
                            RiskCause::JoinedFanOut {
                                verb: v_name,
                                span,
                                dedupe_hint,
                            },
                        ));
                    }
                }
            }
            Op::Union(a, b) => {
                for f in &ty.0 {
                    let c = self
                        .meta
                        .risk_causes
                        .get(&(*a, f.0.clone()))
                        .or_else(|| self.meta.risk_causes.get(&(*b, f.0.clone())))
                        .cloned()
                        .unwrap_or(RiskCause::UnionFanOut { span });
                    updates.push((f.0.clone(), c));
                }
            }
            Op::Summarize(j, ns, aggs) => {
                for f in &ty.0 {
                    if f.3.0 == Risk::Current {
                        continue;
                    }
                    if ns.contains(&f.0) {
                        if let Some(c) = self.meta.risk_causes.get(&(*j, f.0.clone())) {
                            updates.push((f.0.clone(), c.clone()));
                        }
                    } else if let Some((_, a)) = aggs.iter().find(|(n, _)| *n == f.0) {
                        let c = a
                            .arg()
                            .and_then(|e| first_expr_cause(*j, e, &self.meta.risk_causes))
                            .unwrap_or(RiskCause::SummarizeNonAdditive { span });
                        updates.push((f.0.clone(), c));
                    }
                }
            }
            Op::Window(j, _, _, wins) => {
                for f in &ty.0 {
                    if f.3.0 == Risk::Current {
                        continue;
                    }
                    if wins.iter().any(|(n, _)| *n == f.0) {
                        updates.push((f.0.clone(), RiskCause::WindowNonAdditive { span }));
                    } else if let Some(c) = self.meta.risk_causes.get(&(*j, f.0.clone())) {
                        updates.push((f.0.clone(), c.clone()));
                    }
                }
            }
            Op::Wider(j, _, val, cols) => {
                for f in &ty.0 {
                    if f.3.0 == Risk::Current {
                        continue;
                    }
                    let src_name = if cols.contains(&f.0) { val } else { &f.0 };
                    if let Some(c) = self.meta.risk_causes.get(&(*j, src_name.clone())) {
                        updates.push((f.0.clone(), c.clone()));
                    }
                }
            }
            Op::Longer(j, cols, name, val) => {
                for f in &ty.0 {
                    if f.3.0 == Risk::Current {
                        continue;
                    }
                    if f.0 == *val {
                        let c = cols
                            .iter()
                            .find_map(|cn| self.meta.risk_causes.get(&(*j, cn.clone())).cloned())
                            .unwrap_or(RiskCause::LongerFanOut { span });
                        updates.push((f.0.clone(), c));
                    } else if f.0 != *name {
                        let c = self
                            .meta
                            .risk_causes
                            .get(&(*j, f.0.clone()))
                            .cloned()
                            .unwrap_or(RiskCause::LongerFanOut { span });
                        updates.push((f.0.clone(), c));
                    }
                }
            }
            Op::Read(..) => (),
        }
        for (col, cause) in updates {
            self.meta.risk_causes.insert((idx, col), cause);
        }
    }
}

pub(super) fn check_cols_unique(ty: &TableTy, cols: &[Ident]) -> Result<Vec<String>, Diagnostic> {
    let mut seen = BTreeSet::new();
    let mut names = Vec::with_capacity(cols.len());
    for c in cols {
        if ty.field(&c.name).is_err() {
            return Err(Diagnostic::new(
                "E0101",
                Some(c.span),
                format!("unknown column '.{}'", c.name),
            ));
        }
        if !seen.insert(c.name.clone()) {
            return Err(Diagnostic::new(
                "E0101",
                Some(c.span),
                format!("duplicate column '.{}'", c.name),
            ));
        }
        names.push(c.name.clone());
    }
    Ok(names)
}

pub(super) type AggSlice<'a> = &'a [(String, crate::ir::Agg)];

pub(super) fn check_suppression_base<'a>(
    state: &'a LowerState<'_>,
    parent: usize,
    min: &RawNum,
    distinct_by: &Ident,
    span: Span,
    verb_name: &str,
) -> Result<(usize, AggSlice<'a>), Diagnostic> {
    let k = parse_pos_usize(&min.raw, Some(min.span))?;
    if k < 5 {
        return Err(Diagnostic::new(
            "E0201",
            Some(min.span),
            format!("suppression minimum {k} is below required floor 5"),
        ));
    }
    let Op::Summarize(base, _, aggs) = &state.program.2[parent].1 else {
        return Err(Diagnostic::new(
            "E0201",
            Some(span),
            format!("{verb_name} must immediately follow summarize"),
        ));
    };
    let base_ty = &state.program.2[*base].0;
    let id_field = base_ty.field(&distinct_by.name).map_err(|_| {
        Diagnostic::new(
            "E0201",
            Some(distinct_by.span),
            format!(
                "unknown distinct_by column '.{}' in pre-summary input",
                distinct_by.name
            ),
        )
    })?;
    if id_field.1.1 || !is_certified_person_id(&state.program, *base, &distinct_by.name) {
        return Err(Diagnostic::new(
            "E0201",
            Some(distinct_by.span),
            format!(
                "distinct_by column '.{}' is not a non-null host-certified person_id",
                distinct_by.name
            ),
        ));
    }
    Ok((k, aggs.as_slice()))
}

pub(super) fn join_kw(k: Kind) -> &'static str {
    match k {
        Kind::One => "join_one",
        Kind::ManyToOne => "join_many_to_one",
        Kind::Many => "join_many",
        Kind::LeftOne => "left_join_one",
        Kind::LeftManyToOne => "left_join_many_to_one",
        Kind::LeftMany => "left_join_many",
        Kind::Semi => "semi_join",
        Kind::Anti => "anti_join",
    }
}
