#![forbid(unsafe_code)]
use super::{Code, Parsed};
use std::cmp::Ordering;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigInt {
    negative: bool,
    words: Vec<u32>,
}

impl From<i128> for BigInt {
    fn from(n: i128) -> Self {
        let mut v = n.unsigned_abs();
        let mut words = vec![];
        while v != 0 {
            words.push(v as u32);
            v >>= 32
        }
        Self {
            negative: n < 0,
            words,
        }
    }
}

impl BigInt {
    fn new(negative: bool, mut words: Vec<u32>) -> Self {
        while words.last() == Some(&0) {
            words.pop();
        }
        Self {
            negative: negative && !words.is_empty(),
            words,
        }
    }
    fn cmp_mag(&self, b: &Self) -> Ordering {
        self.words
            .len()
            .cmp(&b.words.len())
            .then_with(|| self.words.iter().rev().cmp(b.words.iter().rev()))
    }
    fn word(&self, i: usize) -> u32 {
        self.words.get(i).copied().unwrap_or(0)
    }
    fn bits(&self) -> usize {
        self.words
            .last()
            .map_or(0, |n| 32 * self.words.len() - n.leading_zeros() as usize)
    }
    fn odd(&self) -> bool {
        self.word(0) & 1 == 1
    }
    pub fn neg(&self) -> Self {
        Self::new(!self.negative, self.words.clone())
    }
    pub fn add(&self, b: &Self) -> Self {
        if self.cmp_mag(b).is_lt() {
            return b.add(self);
        }
        let sign = if self.negative == b.negative { 1 } else { -1 };
        let mut carry = 0i64;
        let mut words = vec![];
        for i in 0..self.words.len() {
            let v = i64::from(self.word(i)) + sign * i64::from(b.word(i)) + carry;
            words.push(v as u32);
            carry = v >> 32;
        }
        if carry != 0 {
            words.push(carry as u32)
        }
        Self::new(self.negative, words)
    }
    pub fn sub(&self, b: &Self) -> Self {
        self.add(&b.neg())
    }
    pub fn mul(&self, b: &Self) -> Self {
        let mut words = vec![0; self.words.len() + b.words.len()];
        for (i, &a) in self.words.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &v) in b.words.iter().enumerate() {
                let n = u64::from(a) * u64::from(v) + u64::from(words[i + j]) + carry;
                words[i + j] = n as u32;
                carry = n >> 32;
            }
            words[i + b.words.len()] = carry as u32;
        }
        Self::new(self.negative != b.negative, words)
    }
    pub fn shift(&self, n: usize) -> Self {
        let mut words = vec![0; n / 32];
        let mut carry = 0;
        for &w in &self.words {
            let v = (u64::from(w) << (n % 32)) | carry;
            words.push(v as u32);
            carry = v >> 32
        }
        words.push(carry as u32);
        Self::new(self.negative, words)
    }
    fn abs(&self) -> Self {
        Self::new(false, self.words.clone())
    }
    fn set(&mut self, i: usize) {
        if self.words.len() <= i / 32 {
            self.words.resize(i / 32 + 1, 0)
        }
        self.words[i / 32] |= 1 << (i % 32)
    }
    fn quotient(&self, b: &Self) -> Parsed<(Self, Self)> {
        if b.words.is_empty() {
            return Err(Code::Arithmetic);
        }
        let mut r = self.abs();
        let mut q = Self::from(0);
        let d = b.abs();
        for i in (0..=self.bits().saturating_sub(b.bits())).rev() {
            let v = d.shift(i);
            if !r.cmp_mag(&v).is_lt() {
                r = r.sub(&v);
                q.set(i)
            }
        }
        Ok((q, r))
    }
    pub fn round_div(&self, b: &Self) -> Parsed<Self> {
        let (mut q, r) = self.quotient(b)?;
        let cmp = r.shift(1).cmp_mag(b);
        if cmp.is_gt() || cmp.is_eq() && q.odd() {
            q = q.add(&Self::from(1))
        }
        Ok(if self.negative != b.negative {
            q.neg()
        } else {
            q
        })
    }
    pub fn isqrt(&self) -> Parsed<Self> {
        if self.negative {
            return Err(Code::Arithmetic);
        }
        let mut root = Self::from(0);
        for i in (0..self.bits().div_ceil(2)).rev() {
            let mut trial = root.clone();
            trial.set(i);
            if !trial.mul(&trial).cmp_mag(self).is_gt() {
                root = trial
            }
        }
        Ok(root)
    }
    pub fn round_sqrt_ratio(&self, b: &Self) -> Parsed<Self> {
        if self.negative || b.negative {
            return Err(Code::Arithmetic);
        }
        let q = self.quotient(b)?.0.isqrt()?;
        let mid = q.shift(1).add(&Self::from(1));
        let cmp = self.shift(2).cmp_mag(&b.mul(&mid.mul(&mid)));
        Ok(if cmp.is_gt() || cmp.is_eq() && q.odd() {
            q.add(&Self::from(1))
        } else {
            q
        })
    }
    pub fn coefficient(&self) -> Parsed<i128> {
        if self.bits() > 127 {
            return Err(Code::Arithmetic);
        }
        let n = self
            .words
            .iter()
            .rev()
            .fold(0i128, |n, &w| (n << 32) + i128::from(w));
        Ok(if self.negative { -n } else { n })
    }
}

#[test]
fn exact_intermediates() -> Parsed<()> {
    let big = BigInt::from(i128::MAX);
    let square = big.mul(&big);
    assert_eq!(square.isqrt()?, big);
    assert_eq!(square.round_div(&big)?, big);
    assert_eq!(square.coefficient(), Err(Code::Arithmetic));
    for (n, want) in [(5, 2), (7, 4), (-5, -2), (-7, -4)] {
        let x = BigInt::from(n);
        assert_eq!(x.round_div(&BigInt::from(2))?.coefficient()?, want);
        assert_eq!(
            x.mul(&x)
                .round_sqrt_ratio(&BigInt::from(4))?
                .coefficient()?,
            want.abs()
        );
    }
    Ok(())
}

impl BigInt {
    pub fn float_units(bits: u64) -> Self {
        let e = ((bits >> 52) & 2047) as usize;
        let m = (bits & ((1 << 52) - 1)) | if e == 0 { 0 } else { 1 << 52 };
        let n = Self::from(i128::from(m)).shift(e.saturating_sub(1));
        if bits >> 63 == 1 { n.neg() } else { n }
    }
    pub fn float_bits(&self, den: &Self, sqrt: bool) -> Parsed<u64> {
        let n = self.quotient(den)?.0;
        let bits = if sqrt { n.bits().div_ceil(2) } else { n.bits() };
        let shift = bits.saturating_sub(53);
        if shift > 2045 {
            return Err(Code::Arithmetic);
        }
        let m = if sqrt {
            self.round_sqrt_ratio(&den.shift(2 * shift))?
        } else {
            self.abs().round_div(&den.shift(shift))?
        };
        let raw = ((shift as u64) << 52) + m.coefficient()? as u64;
        if raw >= 0x7ff0000000000000 {
            return Err(Code::Arithmetic);
        }
        Ok(if self.negative && raw != 0 {
            raw | (1 << 63)
        } else {
            raw
        })
    }
}
