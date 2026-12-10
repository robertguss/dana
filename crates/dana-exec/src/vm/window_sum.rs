#![forbid(unsafe_code)]

use crate::vm::superacc::FloatSuperAcc;
use dana_core::ir::{Base, Code, Parsed, Payload, bigint::BigInt};
use dana_core::oracle::scalar::SCALE;

pub(super) enum WindowSum {
    Int(i128),
    Decimal(BigInt),
    Float(Box<FloatSuperAcc>),
}

impl WindowSum {
    pub(super) fn new(base: Base) -> Parsed<Self> {
        match base {
            Base::Int => Ok(Self::Int(0)),
            Base::Decimal => Ok(Self::Decimal(BigInt::from(0))),
            Base::Float => Ok(Self::Float(Box::default())),
            _ => Err(Code::Invalid),
        }
    }

    pub(super) fn add(&mut self, value: &Payload) -> Parsed<()> {
        self.update(value, false)
    }

    pub(super) fn remove(&mut self, value: &Payload) -> Parsed<()> {
        self.update(value, true)
    }

    fn update(&mut self, value: &Payload, remove: bool) -> Parsed<()> {
        match (self, value) {
            (_, Payload::None) => (),
            (Self::Int(sum), Payload::Int(value)) => {
                let value = i128::from(*value);
                *sum = if remove { *sum - value } else { *sum + value };
            }
            (Self::Decimal(sum), Payload::Decimal(value)) => {
                let value = BigInt::from(*value);
                *sum = if remove {
                    sum.sub(&value)
                } else {
                    sum.add(&value)
                };
            }
            (Self::Float(sum), Payload::Float(value)) => {
                if remove {
                    sum.sub_bits(*value)?;
                } else {
                    sum.add_bits(*value)?;
                }
            }
            _ => return Err(Code::Invalid),
        }
        Ok(())
    }

    pub(super) fn sum(&self) -> Parsed<Payload> {
        Ok(match self {
            Self::Int(sum) => Payload::Int((*sum).try_into().map_err(|_| Code::Arithmetic)?),
            Self::Decimal(sum) => Payload::Decimal(sum.coefficient()?),
            Self::Float(sum) => Payload::Float(sum.finish_bits()?),
        })
    }

    pub(super) fn mean(&self, count: usize) -> Parsed<Payload> {
        if count == 0 {
            return Ok(Payload::None);
        }
        Ok(match self {
            Self::Int(sum) => {
                let divisor = BigInt::from(count as i128);
                let exact = BigInt::from(*sum).mul(&BigInt::from(SCALE));
                Payload::Decimal(exact.round_div(&divisor)?.coefficient()?)
            }
            Self::Decimal(sum) => {
                let divisor = BigInt::from(count as i128);
                Payload::Decimal(sum.round_div(&divisor)?.coefficient()?)
            }
            Self::Float(sum) => Payload::Float(sum.finish_mean_bits(count)?),
        })
    }
}
