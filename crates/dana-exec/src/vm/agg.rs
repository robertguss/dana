#![forbid(unsafe_code)]

use crate::formats::{ExactKeySet, encode_batch_key_row, encode_col_key};
use crate::vm::batch::{BatchBuilder, ColumnBatch};
use crate::vm::expr::{CompiledExpr, compile_expr, eval_expr_row};
use crate::vm::superacc::FloatSuperAcc;
use dana_core::ir::bigint::BigInt;
use dana_core::ir::{
    Agg, Base, Code, Mode, NamedAgg, Op, Parsed, Payload, ScalarTy, TableTy, Value, Wire,
};
use dana_core::oracle::aggregate::reduce;
use dana_core::oracle::scalar::{SCALE, compare};
use std::cmp::Ordering;
use std::collections::HashMap;

struct CompiledAgg {
    agg: Agg,
    arg: Option<CompiledExpr>,
    arg_base: Base,
    out_ty: ScalarTy,
}

enum AggAcc {
    Count(usize),
    CountIf(usize),
    Min(Option<Payload>),
    Max(Option<Payload>),
    Samples {
        agg: Agg,
        base: Base,
        vals: Vec<Payload>,
    },
    SumInt(i128),
    SumDec(Option<i128>, BigInt),
    SumFloat(Box<FloatSuperAcc>),
    MeanInt {
        count: usize,
        raw_sum: i128,
        out_base: Base,
    },
    MeanDec {
        count: usize,
        small_sum: Option<i128>,
        big_sum: BigInt,
        out_base: Base,
    },
    MeanFloat {
        count: usize,
        sum: Box<FloatSuperAcc>,
    },
    Moments {
        agg: Agg,
        out_base: Base,
        count: usize,
        sum: BigInt,
        squares: BigInt,
        need_squares: bool,
    },
}

impl AggAcc {
    fn new(spec: &CompiledAgg) -> Parsed<Self> {
        Ok(match &spec.agg {
            Agg::Count => Self::Count(0),
            Agg::CountIf(_) => Self::CountIf(0),
            Agg::CountDistinct(_) => return Err(Code::Invalid),
            Agg::Min(_) => Self::Min(None),
            Agg::Max(_) => Self::Max(None),
            Agg::Median(_) | Agg::Percentile(..) => Self::Samples {
                agg: spec.agg.clone(),
                base: spec.out_ty.base,
                vals: Vec::new(),
            },
            Agg::Sum(_) => match spec.out_ty.base {
                Base::Int => Self::SumInt(0),
                Base::Decimal => Self::SumDec(Some(0), BigInt::from(0)),
                Base::Float => Self::SumFloat(Box::default()),
                _ => Self::Count(0),
            },
            Agg::Mean(_) => match spec.arg_base {
                Base::Int => Self::MeanInt {
                    count: 0,
                    raw_sum: 0,
                    out_base: spec.out_ty.base,
                },
                Base::Decimal => Self::MeanDec {
                    count: 0,
                    small_sum: Some(0),
                    big_sum: BigInt::from(0),
                    out_base: spec.out_ty.base,
                },
                Base::Float if spec.out_ty.base == Base::Float => Self::MeanFloat {
                    count: 0,
                    sum: Box::default(),
                },
                _ => Self::Moments {
                    agg: spec.agg.clone(),
                    out_base: spec.out_ty.base,
                    count: 0,
                    sum: BigInt::from(0),
                    squares: BigInt::from(0),
                    need_squares: false,
                },
            },
            Agg::Variance(_) | Agg::Stddev(_) => Self::Moments {
                agg: spec.agg.clone(),
                out_base: spec.out_ty.base,
                count: 0,
                sum: BigInt::from(0),
                squares: BigInt::from(0),
                need_squares: true,
            },
        })
    }

    fn push(&mut self, p: &Payload) -> Parsed<()> {
        if let Self::Count(n) = self {
            *n += 1;
            return Ok(());
        }
        if *p == Payload::None {
            return Ok(());
        }
        match self {
            Self::CountIf(n) => {
                if *p == Payload::Bool(true) {
                    *n += 1;
                }
            }
            Self::Min(cur) => {
                let replace = cur.as_ref().is_none_or(|c| compare(p, c) == Ordering::Less);
                if replace {
                    *cur = Some(p.clone());
                }
            }
            Self::Max(cur) => {
                let replace = cur
                    .as_ref()
                    .is_none_or(|c| compare(p, c) == Ordering::Greater);
                if replace {
                    *cur = Some(p.clone());
                }
            }
            Self::Samples { vals, .. } => vals.push(p.clone()),
            Self::SumInt(s) => {
                let Payload::Int(v) = *p else {
                    return Err(Code::Invalid);
                };
                *s += i128::from(v);
            }
            Self::SumDec(small, big) => {
                let Payload::Decimal(v) = *p else {
                    return Err(Code::Invalid);
                };
                if let Some(cur) = *small {
                    if let Some(next) = cur.checked_add(v).filter(|&x| x != i128::MIN) {
                        *small = Some(next);
                    } else {
                        *big = BigInt::from(cur).add(&BigInt::from(v));
                        *small = None;
                    }
                } else {
                    *big = big.add(&BigInt::from(v));
                }
            }
            Self::SumFloat(acc) => {
                let Payload::Float(bits) = *p else {
                    return Err(Code::Invalid);
                };
                acc.add_bits(bits)?;
            }
            Self::MeanInt { count, raw_sum, .. } => {
                let Payload::Int(v) = *p else {
                    return Err(Code::Invalid);
                };
                *count += 1;
                *raw_sum += i128::from(v);
            }
            Self::MeanDec {
                count,
                small_sum,
                big_sum,
                ..
            } => {
                let Payload::Decimal(v) = *p else {
                    return Err(Code::Invalid);
                };
                *count += 1;
                if let Some(cur) = *small_sum {
                    if let Some(next) = cur.checked_add(v).filter(|&x| x != i128::MIN) {
                        *small_sum = Some(next);
                    } else {
                        *big_sum = BigInt::from(cur).add(&BigInt::from(v));
                        *small_sum = None;
                    }
                } else {
                    *big_sum = big_sum.add(&BigInt::from(v));
                }
            }
            Self::MeanFloat { count, sum } => {
                let Payload::Float(bits) = *p else {
                    return Err(Code::Invalid);
                };
                *count += 1;
                sum.add_bits(bits)?;
            }
            Self::Moments {
                count,
                sum,
                squares,
                need_squares,
                ..
            } => {
                let u = payload_units(p)?;
                *count += 1;
                *sum = sum.add(&u);
                if *need_squares {
                    *squares = squares.add(&u.mul(&u));
                }
            }
            Self::Count(_) => {}
        }
        Ok(())
    }

    fn finish(self) -> Parsed<Payload> {
        match self {
            Self::Count(n) | Self::CountIf(n) => {
                Ok(Payload::Int(n.try_into().map_err(|_| Code::Arithmetic)?))
            }
            Self::Min(v) | Self::Max(v) => Ok(v.unwrap_or(Payload::None)),
            Self::Samples { agg, base, vals } => reduce(&agg, base, vals),
            Self::SumInt(s) => Ok(Payload::Int(s.try_into().map_err(|_| Code::Arithmetic)?)),
            Self::SumDec(small, big) => {
                let tot = match small {
                    Some(v) => v,
                    None => big.coefficient()?,
                };
                Ok(Payload::Decimal(tot))
            }
            Self::SumFloat(acc) => Ok(Payload::Float(acc.finish_bits()?)),
            Self::MeanInt {
                count,
                raw_sum,
                out_base,
            } => {
                if count == 0 {
                    return Ok(Payload::None);
                }
                let num = BigInt::from(raw_sum).mul(&BigInt::from(SCALE));
                let den = BigInt::from(count as i128);
                finish_ratio(&num, &den, out_base, false)
            }
            Self::MeanDec {
                count,
                small_sum,
                big_sum,
                out_base,
            } => {
                if count == 0 {
                    return Ok(Payload::None);
                }
                let num = match small_sum {
                    Some(v) => BigInt::from(v),
                    None => big_sum,
                };
                let den = BigInt::from(count as i128);
                finish_ratio(&num, &den, out_base, false)
            }
            Self::MeanFloat { count, sum } => {
                if count == 0 {
                    Ok(Payload::None)
                } else {
                    Ok(Payload::Float(sum.finish_mean_bits(count)?))
                }
            }
            Self::Moments {
                agg,
                out_base,
                count,
                sum,
                squares,
                ..
            } => {
                if matches!(agg, Agg::Sum(_)) {
                    return finish_ratio(&sum, &BigInt::from(1), out_base, false);
                }
                if count == 0 {
                    return Ok(Payload::None);
                }
                let n = BigInt::from(count as i128);
                let one = BigInt::from(1);
                let scale = if out_base == Base::Float {
                    one.shift(1074)
                } else {
                    BigInt::from(SCALE)
                };
                match agg {
                    Agg::Mean(_) => finish_ratio(&sum, &n, out_base, false),
                    Agg::Variance(_) | Agg::Stddev(_) => {
                        if count < 2 {
                            return Ok(Payload::None);
                        }
                        let num = n.mul(&squares).sub(&sum.mul(&sum));
                        let mut den = n.mul(&n.sub(&one));
                        if matches!(agg, Agg::Variance(_)) {
                            den = den.mul(&scale);
                        }
                        finish_ratio(&num, &den, out_base, matches!(agg, Agg::Stddev(_)))
                    }
                    _ => Err(Code::Invalid),
                }
            }
        }
    }
}

fn payload_units(x: &Payload) -> Parsed<BigInt> {
    match x {
        Payload::Int(i) => Ok(BigInt::from(i128::from(*i)).mul(&BigInt::from(SCALE))),
        Payload::Decimal(i) => Ok(BigInt::from(*i)),
        Payload::Float(b) => Ok(BigInt::float_units(*b)),
        _ => Err(Code::Invalid),
    }
}

fn finish_ratio(num: &BigInt, den: &BigInt, out_base: Base, sqrt: bool) -> Parsed<Payload> {
    Ok(match out_base {
        Base::Float => Payload::Float(num.float_bits(den, sqrt)?),
        Base::Decimal => Payload::Decimal(
            if sqrt {
                num.round_sqrt_ratio(den)?
            } else {
                num.round_div(den)?
            }
            .coefficient()?,
        ),
        _ => return Err(Code::Invalid),
    })
}

pub struct DistinctCounter {
    set: ExactKeySet,
    count: usize,
}

impl DistinctCounter {
    #[must_use]
    pub fn new() -> Self {
        Self {
            set: ExactKeySet::new(),
            count: 0,
        }
    }

    pub fn insert(&mut self, p: &Payload) {
        if self.set.insert_payloads(std::iter::once(p)) {
            self.count += 1;
        }
    }
}

impl Default for DistinctCounter {
    fn default() -> Self {
        Self::new()
    }
}

enum AccBox {
    Std(AggAcc),
    Distinct(DistinctCounter),
}

pub struct SummaryResult {
    pub batches: Vec<ColumnBatch>,
    pub keys_rendered: Vec<String>,
    pub person_counts: Vec<(usize, Vec<Vec<usize>>)>,
}

pub struct HashAggregateState {
    key_indices: Vec<usize>,
    key_tys: Vec<ScalarTy>,
    aggs: Vec<CompiledAgg>,
    out_ty: TableTy,
    tracked_people: Vec<usize>,
    group_map: HashMap<Box<[u8]>, usize>,
    group_keys: Vec<Vec<Payload>>,
    group_accs: Vec<Vec<AccBox>>,
    group_people: Vec<Vec<Vec<(ExactKeySet, usize)>>>,
    scratch: Vec<u8>,
    batch_size: usize,
}

impl HashAggregateState {
    pub fn new(
        in_ty: &TableTy,
        out_ty: &TableTy,
        key_names: &[String],
        aggs: &[NamedAgg],
        tracked_people: Vec<usize>,
        batch_size: usize,
    ) -> Parsed<Self> {
        let mut key_indices = Vec::with_capacity(key_names.len());
        let mut key_tys = Vec::with_capacity(key_names.len());
        for name in key_names {
            let idx = in_ty
                .fields
                .iter()
                .position(|f| f.name == *name)
                .ok_or(Code::Invalid)?;
            key_indices.push(idx);
            key_tys.push(in_ty.fields[idx].ty);
        }

        let mut compiled_aggs = Vec::with_capacity(aggs.len());
        for (m, (_, a)) in aggs.iter().enumerate() {
            let arg = match a.arg() {
                Some(e) => Some(compile_expr(e, &in_ty.fields)?),
                None => None,
            };
            let arg_base = arg.as_ref().map_or(Base::Bool, |c| c.ty.base);
            let out_f = out_ty
                .fields
                .get(key_names.len() + m)
                .ok_or(Code::Invalid)?;
            compiled_aggs.push(CompiledAgg {
                agg: a.clone(),
                arg,
                arg_base,
                out_ty: out_f.ty,
            });
        }

        let mut state = Self {
            key_indices,
            key_tys,
            aggs: compiled_aggs,
            out_ty: out_ty.clone(),
            tracked_people,
            group_map: HashMap::new(),
            group_keys: Vec::new(),
            group_accs: Vec::new(),
            group_people: Vec::new(),
            scratch: Vec::with_capacity(64),
            batch_size: batch_size.max(1),
        };
        if key_names.is_empty() {
            state.push_new_group(Vec::new(), &[])?;
        }
        Ok(state)
    }

    fn push_new_group(&mut self, keys: Vec<Payload>, key_bytes: &[u8]) -> Parsed<usize> {
        let idx = self.group_keys.len();
        if !key_bytes.is_empty() || self.key_indices.is_empty() {
            self.group_map.insert(key_bytes.into(), idx);
        }
        self.group_keys.push(keys);
        let accs = self
            .aggs
            .iter()
            .map(|c| {
                if matches!(c.agg, Agg::CountDistinct(_)) {
                    Ok(AccBox::Distinct(DistinctCounter::new()))
                } else {
                    AggAcc::new(c).map(AccBox::Std)
                }
            })
            .collect::<Parsed<_>>()?;
        self.group_accs.push(accs);
        if !self.tracked_people.is_empty() {
            let per_person = (0..self.tracked_people.len())
                .map(|_| {
                    (0..=self.aggs.len())
                        .map(|_| (ExactKeySet::new(), 0usize))
                        .collect()
                })
                .collect();
            self.group_people.push(per_person);
        }
        Ok(idx)
    }

    pub fn push_batch(&mut self, batch: &ColumnBatch) -> Parsed<()> {
        let mut person_key_buf = Vec::with_capacity(32);
        for r in 0..batch.len {
            let g_idx = if self.key_indices.is_empty() {
                0
            } else {
                self.scratch.clear();
                let _ = encode_batch_key_row(&batch.cols, &self.key_indices, r, &mut self.scratch);
                if let Some(&idx) = self.group_map.get(self.scratch.as_slice()) {
                    idx
                } else {
                    let keys: Vec<Payload> = self
                        .key_indices
                        .iter()
                        .map(|&ci| batch.cols[ci].get_payload(r))
                        .collect();
                    let kb = self.scratch.clone();
                    self.push_new_group(keys, &kb)?
                }
            };

            let mut person_keys = Vec::with_capacity(self.tracked_people.len());
            for &p_col in &self.tracked_people {
                person_key_buf.clear();
                let _ = encode_col_key(&batch.cols[p_col], r, &mut person_key_buf);
                person_keys.push(person_key_buf.clone());
            }
            for (pi, pk) in person_keys.iter().enumerate() {
                let (set, cnt) = &mut self.group_people[g_idx][pi][0];
                if set.insert_payloads(std::iter::once(&Payload::Bytes(pk.clone()))) {
                    *cnt += 1;
                }
            }

            for (m, spec) in self.aggs.iter().enumerate() {
                let val = match &spec.arg {
                    Some(ce) => eval_expr_row(ce, batch, r)?,
                    None => Payload::Bool(true),
                };
                match &mut self.group_accs[g_idx][m] {
                    AccBox::Distinct(dc) => {
                        if val != Payload::None {
                            dc.insert(&val);
                        }
                    }
                    AccBox::Std(acc) => acc.push(&val)?,
                }
                if !self.tracked_people.is_empty() {
                    let contributes = spec.arg.is_none()
                        || (val != Payload::None
                            && (!matches!(spec.agg, Agg::CountIf(_))
                                || val == Payload::Bool(true)));
                    if contributes {
                        for (pi, pk) in person_keys.iter().enumerate() {
                            let (set, cnt) = &mut self.group_people[g_idx][pi][m + 1];
                            if set.insert_payloads(std::iter::once(&Payload::Bytes(pk.clone()))) {
                                *cnt += 1;
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub fn finish(self) -> Parsed<SummaryResult> {
        let out_tys: Vec<ScalarTy> = self.out_ty.fields.iter().map(|f| f.ty).collect();
        let mut bb = BatchBuilder::new(out_tys, self.batch_size);
        let mut batches = Vec::new();
        let track_keys = !self.tracked_people.is_empty();
        let mut keys_rendered = if track_keys {
            Vec::with_capacity(self.group_keys.len())
        } else {
            Vec::new()
        };

        let mut row_buf = Vec::with_capacity(self.key_indices.len() + self.aggs.len());
        for (keys, accs) in self.group_keys.into_iter().zip(self.group_accs) {
            if track_keys {
                let key_vals: Vec<Value> = self
                    .key_tys
                    .iter()
                    .zip(&keys)
                    .map(|(&ty, p)| Value(ty, p.clone()))
                    .collect();
                keys_rendered.push(key_vals.render());
            }
            row_buf.clear();
            row_buf.extend(keys);
            for acc in accs {
                let p = match acc {
                    AccBox::Distinct(dc) => {
                        Payload::Int(dc.count.try_into().map_err(|_| Code::Arithmetic)?)
                    }
                    AccBox::Std(a) => a.finish()?,
                };
                row_buf.push(p);
            }
            bb.push_payloads(&row_buf);
            if bb.is_full()
                && let Some(b) = bb.flush()
            {
                batches.push(b);
            }
        }
        if let Some(b) = bb.flush() {
            batches.push(b);
        }

        let mut person_counts = Vec::with_capacity(self.tracked_people.len());
        for (pi, &p_col) in self.tracked_people.iter().enumerate() {
            let mut matrix = vec![Vec::with_capacity(self.group_people.len()); self.aggs.len() + 1];
            for gp in &self.group_people {
                for m in 0..=self.aggs.len() {
                    matrix[m].push(gp[pi][m].1);
                }
            }
            person_counts.push((p_col, matrix));
        }

        Ok(SummaryResult {
            batches,
            keys_rendered,
            person_counts,
        })
    }
}

fn hidden_mask(counts: &[usize], keys: &[String], k: usize) -> Vec<bool> {
    let mut flags = counts.iter().map(|n| *n < k).collect::<Vec<_>>();
    if flags.iter().filter(|&&b| b).count() == 1
        && let Some(i) = (0..counts.len())
            .filter(|&i| !flags[i])
            .min_by_key(|&i| (counts[i], &keys[i]))
    {
        flags[i] = true;
    }
    flags
}

pub fn eval_suppress(
    op: &Op,
    in_ty: &TableTy,
    agg_names_len: usize,
    agg_cols: &[NamedAgg],
    out_ty: &TableTy,
    summary: &SummaryResult,
    batch_size: usize,
) -> Parsed<Vec<ColumnBatch>> {
    let (k, person, drop, cols) = match op {
        Op::Groups(_, k, n, m) => (*k, n, *m == Mode::Drop, None),
        Op::Cells(_, k, n, cols) => (*k, n, false, Some(cols)),
        _ => return Err(Code::Invalid),
    };
    let person_idx = in_ty
        .fields
        .iter()
        .position(|f| f.name == *person)
        .ok_or(Code::Invalid)?;
    let counts = summary
        .person_counts
        .iter()
        .find(|(ci, _)| *ci == person_idx)
        .map(|(_, mat)| mat)
        .ok_or(Code::Invalid)?;
    let flags: Vec<Vec<bool>> = counts
        .iter()
        .map(|c| hidden_mask(c, &summary.keys_rendered, k))
        .collect();

    let out_tys: Vec<ScalarTy> = out_ty.fields.iter().map(|f| f.ty).collect();
    let mut bb = BatchBuilder::new(out_tys, batch_size.max(1));
    let mut out_batches = Vec::new();

    let mut g = 0usize;
    let mut row_buf = Vec::with_capacity(out_ty.fields.len());
    for batch in &summary.batches {
        for r in 0..batch.len {
            let hide = flags.iter().any(|f| f[g]);
            if !(drop && hide) {
                row_buf.clear();
                for col in batch.cols.iter().take(agg_names_len) {
                    row_buf.push(col.get_payload(r));
                }
                for (m, (name, _)) in agg_cols.iter().enumerate() {
                    let mask_cell =
                        !drop && cols.map_or(hide, |cs| cs.contains(name) && flags[m + 1][g]);
                    if mask_cell {
                        row_buf.push(Payload::None);
                    } else {
                        row_buf.push(batch.cols[agg_names_len + m].get_payload(r));
                    }
                }
                bb.push_payloads(&row_buf);
                if bb.is_full()
                    && let Some(b) = bb.flush()
                {
                    out_batches.push(b);
                }
            }
            g += 1;
        }
    }
    if let Some(b) = bb.flush() {
        out_batches.push(b);
    }
    Ok(out_batches)
}
