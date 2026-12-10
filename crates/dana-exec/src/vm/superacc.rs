#![forbid(unsafe_code)]

use dana_core::ir::{Code, Parsed};

const WORDS: usize = 36;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FloatSuperAcc {
    words: [u64; WORDS],
}

impl Default for FloatSuperAcc {
    fn default() -> Self {
        Self::new()
    }
}

impl FloatSuperAcc {
    #[must_use]
    pub const fn new() -> Self {
        Self { words: [0; WORDS] }
    }

    pub fn add(&mut self, value: f64) -> Parsed<()> {
        self.add_bits(value.to_bits())
    }

    pub fn sub(&mut self, value: f64) -> Parsed<()> {
        self.sub_bits(value.to_bits())
    }

    pub fn add_bits(&mut self, bits: u64) -> Parsed<()> {
        let e = ((bits >> 52) & 0x7ff) as usize;
        if e == 2047 {
            return Err(Code::Invalid);
        }
        let frac = bits & ((1u64 << 52) - 1);
        if e == 0 && frac == 0 {
            return Ok(());
        }
        let neg = (bits >> 63) != 0;
        let m = frac | if e == 0 { 0 } else { 1u64 << 52 };
        let shift = e.saturating_sub(1);
        let w = shift / 64;
        let b = shift % 64;
        let lo = m << b;
        let hi = if b == 0 { 0 } else { m >> (64 - b) };

        if !neg {
            let (v0, c0) = self.words[w].overflowing_add(lo);
            self.words[w] = v0;
            let (v1, c1a) = self.words[w + 1].overflowing_add(hi);
            let (v1b, c1b) = v1.overflowing_add(u64::from(c0));
            self.words[w + 1] = v1b;
            let mut carry = c1a || c1b;
            let mut k = w + 2;
            while carry && k < WORDS {
                let (vk, ck) = self.words[k].overflowing_add(1);
                self.words[k] = vk;
                carry = ck;
                k += 1;
            }
        } else {
            let (v0, b0) = self.words[w].overflowing_sub(lo);
            self.words[w] = v0;
            let (v1, b1a) = self.words[w + 1].overflowing_sub(hi);
            let (v1b, b1b) = v1.overflowing_sub(u64::from(b0));
            self.words[w + 1] = v1b;
            let mut borrow = b1a || b1b;
            let mut k = w + 2;
            while borrow && k < WORDS {
                let (vk, bk) = self.words[k].overflowing_sub(1);
                self.words[k] = vk;
                borrow = bk;
                k += 1;
            }
        }
        Ok(())
    }

    pub fn sub_bits(&mut self, bits: u64) -> Parsed<()> {
        self.add_bits(bits ^ (1u64 << 63))
    }

    pub fn finish_bits(&self) -> Parsed<u64> {
        let (neg, mag) = self.abs_words();
        if highest_word(&mag).is_none() {
            return Ok(0);
        }
        round_mag_to_f64(&mag, 0, 1, neg)
    }

    pub fn finish(&self) -> Parsed<f64> {
        Ok(f64::from_bits(self.finish_bits()?))
    }

    pub fn finish_mean_bits(&self, count: usize) -> Parsed<u64> {
        let d = u64::try_from(count).map_err(|_| Code::Arithmetic)?;
        if d == 0 {
            return Err(Code::Arithmetic);
        }
        let (neg, mag) = self.abs_words();
        let Some(top) = highest_word(&mag) else {
            return Ok(0);
        };
        if d == 1 {
            return round_mag_to_f64(&mag, 0, 1, neg);
        }
        let mut q_full = [0u64; WORDS];
        let mut rem: u128 = 0;
        let d128 = u128::from(d);
        for i in (0..=top).rev() {
            let cur = (rem << 64) | u128::from(mag[i]);
            q_full[i] = (cur / d128) as u64;
            rem = cur % d128;
        }
        round_mag_to_f64(&q_full, rem, d128, neg)
    }

    fn abs_words(&self) -> (bool, [u64; WORDS]) {
        let neg = (self.words[WORDS - 1] >> 63) != 0;
        if !neg {
            return (false, self.words);
        }
        let mut mag = [0u64; WORDS];
        let mut carry = true;
        for i in 0..WORDS {
            let (v, c) = (!self.words[i]).overflowing_add(u64::from(carry));
            mag[i] = v;
            carry = c;
        }
        (true, mag)
    }
}

fn highest_word(words: &[u64; WORDS]) -> Option<usize> {
    (0..WORDS).rev().find(|&i| words[i] != 0)
}

fn bit_len(words: &[u64; WORDS]) -> usize {
    highest_word(words).map_or(0, |top| {
        64 * top + (64 - words[top].leading_zeros() as usize)
    })
}

fn get_bit(words: &[u64; WORDS], idx: usize) -> bool {
    let w = idx / 64;
    let b = idx % 64;
    w < WORDS && ((words[w] >> b) & 1) != 0
}

fn any_low_bits_set(words: &[u64; WORDS], n_bits: usize) -> bool {
    let full = n_bits / 64;
    let rem = n_bits % 64;
    for &w in &words[..full.min(WORDS)] {
        if w != 0 {
            return true;
        }
    }
    rem > 0 && full < WORDS && (words[full] & ((1u64 << rem) - 1)) != 0
}

fn extract_shifted_u64(words: &[u64; WORDS], shift: usize) -> u64 {
    let w = shift / 64;
    let b = shift % 64;
    let lo = words[w] >> b;
    let hi = if b == 0 || w + 1 >= WORDS {
        0
    } else {
        words[w + 1] << (64 - b)
    };
    lo | hi
}

fn round_mag_to_f64(q_full: &[u64; WORDS], rem: u128, den: u128, neg: bool) -> Parsed<u64> {
    let bits = bit_len(q_full);
    let shift = bits.saturating_sub(53);
    if shift > 2045 {
        return Err(Code::Arithmetic);
    }
    let mut m0 = extract_shifted_u64(q_full, shift);
    let round_up = if shift == 0 {
        let twice = rem << 1;
        twice > den || (twice == den && (m0 & 1) == 1)
    } else {
        let half_bit = get_bit(q_full, shift - 1);
        let sticky = rem != 0 || any_low_bits_set(q_full, shift - 1);
        half_bit && (sticky || (m0 & 1) == 1)
    };
    if round_up {
        m0 += 1;
    }
    let raw = ((shift as u64) << 52) + m0;
    if raw >= 0x7ff0_0000_0000_0000 {
        return Err(Code::Arithmetic);
    }
    Ok(if neg && raw != 0 {
        raw | (1u64 << 63)
    } else {
        raw
    })
}

#[cfg(test)]
mod tests {
    use super::FloatSuperAcc;
    use dana_core::ir::{Code, bigint::BigInt};

    fn oracle_sum(vals: &[u64]) -> Result<u64, Code> {
        let mut s = BigInt::from(0);
        for &b in vals {
            s = s.add(&BigInt::float_units(b));
        }
        s.float_bits(&BigInt::from(1), false)
    }

    fn oracle_mean(vals: &[u64]) -> Result<u64, Code> {
        let mut s = BigInt::from(0);
        for &b in vals {
            s = s.add(&BigInt::float_units(b));
        }
        s.float_bits(&BigInt::from(vals.len() as i128), false)
    }

    fn check_both(vals: &[u64]) {
        let mut acc = FloatSuperAcc::new();
        for &b in vals {
            assert!(acc.add_bits(b).is_ok());
        }
        assert_eq!(acc.finish_bits(), oracle_sum(vals));
        if !vals.is_empty() {
            assert_eq!(acc.finish_mean_bits(vals.len()), oracle_mean(vals));
        }
    }

    #[test]
    fn stack_size_is_288_bytes() {
        assert_eq!(std::mem::size_of::<FloatSuperAcc>(), 288);
    }

    #[test]
    fn cancellation_subnormals_ties_negative_zero_and_overflow() {
        let sub_min: u64 = 1;
        let sub_max: u64 = (1u64 << 52) - 1;
        let neg_sub_min: u64 = (1u64 << 63) | 1;
        let fmax = f64::MAX.to_bits();
        let neg_fmax = (-f64::MAX).to_bits();
        let neg_zero = (-0.0f64).to_bits();
        let one = 1.0f64.to_bits();
        let neg_one = (-1.0f64).to_bits();
        let huge = 1e300f64.to_bits();
        let neg_huge = (-1e300f64).to_bits();
        let ulp_half_at_one = f64::from_bits(0x3ca0_0000_0000_0000).to_bits();
        let one_plus_ulp = (1.0f64.to_bits()) + 1;

        check_both(&[]);
        check_both(&[neg_zero]);
        check_both(&[one, neg_one]);
        check_both(&[huge, one, neg_huge]);
        check_both(&[fmax, sub_min, neg_fmax]);
        check_both(&[sub_min, sub_min]);
        check_both(&[sub_max, sub_min]);
        check_both(&[sub_max, sub_max]);
        check_both(&[sub_min, 0]);
        check_both(&[sub_min, sub_min, 0]);
        check_both(&[neg_sub_min, 0]);
        check_both(&[neg_sub_min, neg_sub_min, 0]);
        check_both(&[one, ulp_half_at_one]);
        check_both(&[one, ulp_half_at_one, sub_min]);
        check_both(&[one_plus_ulp, ulp_half_at_one]);
        check_both(&[one_plus_ulp, ulp_half_at_one, neg_sub_min]);
        check_both(&[fmax, fmax]);
        check_both(&[neg_fmax, neg_fmax]);

        let mut acc = FloatSuperAcc::new();
        for _ in 0..100 {
            assert!(acc.add(f64::MAX).is_ok());
        }
        for _ in 0..99 {
            assert!(acc.sub(f64::MAX).is_ok());
        }
        assert_eq!(acc.finish_bits(), Ok(fmax));
        assert!(acc.sub(f64::MAX).is_ok());
        assert_eq!(acc.finish_bits(), Ok(0));
    }

    #[test]
    fn sliding_window_add_sub_matches_bigint_oracle() {
        let palette: [u64; 18] = [
            0,
            (-0.0f64).to_bits(),
            1,
            (1u64 << 63) | 1,
            (1u64 << 52) - 1,
            1u64 << 52,
            f64::MIN_POSITIVE.to_bits(),
            (-f64::MIN_POSITIVE).to_bits(),
            0.1f64.to_bits(),
            0.2f64.to_bits(),
            (-0.3f64).to_bits(),
            1.0f64.to_bits(),
            (1.0f64.to_bits()) + 1,
            0x3ca0_0000_0000_0000,
            1e100f64.to_bits(),
            (-1e100f64).to_bits(),
            1e300f64.to_bits(),
            (-1e300f64).to_bits(),
        ];
        let mut seq = Vec::with_capacity(240);
        let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
        for _ in 0..240 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            seq.push(palette[(state as usize) % palette.len()]);
        }
        for width in [1usize, 2, 3, 5, 11, 25] {
            let mut acc = FloatSuperAcc::new();
            for i in 0..seq.len() {
                if i >= width {
                    assert!(acc.sub_bits(seq[i - width]).is_ok());
                }
                assert!(acc.add_bits(seq[i]).is_ok());
                let start = (i + 1).saturating_sub(width);
                let slice = &seq[start..=i];
                assert_eq!(acc.finish_bits(), oracle_sum(slice));
                assert_eq!(acc.finish_mean_bits(slice.len()), oracle_mean(slice));
            }
        }
    }
}
