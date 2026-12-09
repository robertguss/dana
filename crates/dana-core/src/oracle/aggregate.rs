#![forbid(unsafe_code)]
use super::scalar::{SCALE, compare};
use crate::ir::{bigint::BigInt as I, *};

fn units(x: &Payload) -> Parsed<I> {
    match x {
        Payload::Int(i) => Ok(I::from(i128::from(*i)).mul(&I::from(SCALE))),
        Payload::Decimal(i) => Ok(I::from(*i)),
        Payload::Float(b) => Ok(I::float_units(*b)),
        _ => Err(Code::Invalid),
    }
}
fn count(n: usize) -> Parsed<Payload> {
    Ok(Payload::Int(n.try_into().map_err(|_| Code::Arithmetic)?))
}
pub fn reduce(agg: &Agg, base: Base, mut xs: Vec<Payload>) -> Parsed<Payload> {
    use Agg::*;
    if matches!(agg, Count) {
        return count(xs.len());
    }
    xs.retain(|v| *v != Payload::None);
    match agg {
        CountDistinct(_) => {
            xs.sort();
            xs.dedup();
            return count(xs.len());
        }
        CountIf(_) => return count(xs.iter().filter(|v| **v == Payload::Bool(true)).count()),
        Sum(_) => (),
        _ if xs.is_empty() => return Ok(Payload::None),
        Min(_) | Max(_) | Median(_) | Percentile(..) => xs.sort_by(compare),
        _ => (),
    }
    let n = I::from(xs.len() as i128);
    let one = I::from(1);
    let scale = if base == Base::Float {
        one.shift(1074)
    } else {
        I::from(SCALE)
    };
    let (num, den) = match agg {
        Min(_) => return xs.first().cloned().ok_or(Code::Invalid),
        Max(_) => return xs.last().cloned().ok_or(Code::Invalid),
        Median(_) | Percentile(..) => {
            let p = if let Percentile(_, p) = agg {
                *p
            } else {
                SCALE / 2
            };
            let k = (xs.len() - 1) as i128 * p;
            let (j, r) = ((k / SCALE) as usize, k % SCALE);
            let a = units(xs.get(j).ok_or(Code::Invalid)?)?;
            let b = units(xs.get(j + usize::from(r != 0)).ok_or(Code::Invalid)?)?;
            (
                a.mul(&I::from(SCALE - r)).add(&b.mul(&I::from(r))),
                I::from(SCALE),
            )
        }
        Sum(_) | Mean(_) | Variance(_) | Stddev(_) => {
            let mut sum = I::from(0);
            let mut squares = I::from(0);
            for v in &xs {
                let x = units(v)?;
                sum = sum.add(&x);
                if matches!(agg, Variance(_) | Stddev(_)) {
                    squares = squares.add(&x.mul(&x))
                }
            }
            match agg {
                Sum(_) => (sum, one),
                Mean(_) => (sum, n),
                _ if xs.len() < 2 => return Ok(Payload::None),
                _ => {
                    let numerator = n.mul(&squares).sub(&sum.mul(&sum));
                    let mut denom = n.mul(&n.sub(&one));
                    if matches!(agg, Variance(_)) {
                        denom = denom.mul(&scale)
                    }
                    (numerator, denom)
                }
            }
        }
        _ => return Err(Code::Invalid),
    };
    let sqrt = matches!(agg, Stddev(_));
    Ok(match base {
        Base::Float => Payload::Float(num.float_bits(&den, sqrt)?),
        Base::Int => Payload::Int(
            num.round_div(&scale)?
                .coefficient()?
                .try_into()
                .map_err(|_| Code::Arithmetic)?,
        ),
        Base::Decimal => Payload::Decimal(
            if sqrt {
                num.round_sqrt_ratio(&den)?
            } else {
                num.round_div(&den)?
            }
            .coefficient()?,
        ),
        _ => return Err(Code::Invalid),
    })
}
