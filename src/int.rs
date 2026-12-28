//! Mathematical integers of any size, the only numeric type of the contract language.
//!
//! The language needs addition, subtraction, negation, multiplication, division with
//! remainder by a positive number, comparison, decimal parsing and decimal display, nothing
//! else. Values that fit a machine word stay inline. Larger ones keep their magnitude in
//! base 10^9 limbs, which makes parsing and display linear. Multiplication and division are
//! the schoolbook methods on those limbs. Copies of a number share its limbs, so reading a
//! long number or copying a list of long numbers costs no memory by their length.

use std::borrow::Cow;
use std::cmp::Ordering;
use std::fmt;
use std::rc::Rc;

/// Each limb holds nine decimal digits.
const BASE: u32 = 1_000_000_000;
const LIMB_DIGITS: usize = 9;

/// An integer. Equal numbers always have the same representation, so the derived equality
/// and hash are numeric.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Int(Repr);

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum Repr {
    Small(i64),
    /// A magnitude outside the `i64` range, least significant limb first, no leading zero limb.
    Big {
        negative: bool,
        limbs: Rc<[u32]>,
    },
}

/// A divisor: an integer known to be greater than zero. Division is defined for no other.
#[derive(Clone, Copy, Debug)]
pub struct Positive<'a>(&'a Int);

/// Long division found one of its own invariants broken. That is a defect of this module and
/// never a property of the operands, so there is no answer to give.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Defect;

impl Int {
    /// Builds a non-negative integer from decimal digit values, most significant first.
    pub fn from_digits(digits: &[u8]) -> Int {
        let limbs = digits
            .rchunks(LIMB_DIGITS)
            .map(|chunk| chunk.iter().fold(0, |limb, &d| limb * 10 + u32::from(d)))
            .collect();
        Int::from_parts(false, limbs)
    }

    /// The value as a list position or length, when it is one.
    pub fn to_usize(&self) -> Option<usize> {
        match self.0 {
            Repr::Small(v) => usize::try_from(v).ok(),
            Repr::Big { .. } => None,
        }
    }

    pub fn is_zero(&self) -> bool {
        self.0 == Repr::Small(0)
    }

    pub fn add(&self, other: &Int) -> Int {
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &other.0)
            && let Some(sum) = a.checked_add(*b)
        {
            return Int(Repr::Small(sum));
        }
        let (negative, magnitude) = other.parts();
        self.add_parts(negative, &magnitude)
    }

    pub fn sub(&self, other: &Int) -> Int {
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &other.0)
            && let Some(difference) = a.checked_sub(*b)
        {
            return Int(Repr::Small(difference));
        }
        let (negative, magnitude) = other.parts();
        self.add_parts(!negative, &magnitude)
    }

    /// The mathematical product.
    pub fn mul(&self, other: &Int) -> Int {
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &other.0)
            && let Some(product) = a.checked_mul(*b)
        {
            return Int(Repr::Small(product));
        }
        let (negative, magnitude) = self.parts();
        let (other_negative, other_magnitude) = other.parts();
        let product = mul_magnitudes(&magnitude, &other_magnitude);
        Int::from_parts(negative != other_negative, product)
    }

    /// The value as a divisor, when it is greater than zero.
    pub fn positive(&self) -> Option<Positive<'_>> {
        let positive = match &self.0 {
            Repr::Small(v) => *v > 0,
            Repr::Big { negative, .. } => !negative,
        };
        positive.then_some(Positive(self))
    }

    /// Quotient and remainder of the division that rounds down: the one pair with
    /// `self == quotient * divisor + remainder` and `0 <= remainder < divisor`. The remainder
    /// is never negative, also for a negative `self`. The only error is a defect of the long
    /// division itself, which it checks at every limb.
    pub fn div_rem(&self, divisor: Positive<'_>) -> Result<(Int, Int), Defect> {
        let divisor = divisor.0;
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &divisor.0) {
            // The divisor is positive, so neither operation overflows, and rounding down is
            // what the Euclidean pair does.
            let (quotient, remainder) = (a.div_euclid(*b), a.rem_euclid(*b));
            return Ok((Int(Repr::Small(quotient)), Int(Repr::Small(remainder))));
        }
        let (negative, magnitude) = self.parts();
        let (_, by) = divisor.parts();
        let (quotient, remainder) = div_magnitudes(&magnitude, &by)?;
        let quotient = Int::from_parts(false, quotient);
        let remainder = Int::from_parts(false, remainder);
        // The magnitudes divide toward zero. Below zero, rounding down is one further step
        // whenever something is left over.
        Ok(match (negative, remainder.is_zero()) {
            (false, _) => (quotient, remainder),
            (true, true) => (quotient.neg(), remainder),
            (true, false) => (
                quotient.neg().sub(&Int::from(1_i64)),
                divisor.sub(&remainder),
            ),
        })
    }

    /// The length of the number in limbs: its count of decimal digits divided by nine and
    /// rounded up. Zero has one digit.
    pub fn limbs(&self) -> usize {
        const TWO_LIMBS: u64 = BASE as u64 * BASE as u64;
        match &self.0 {
            Repr::Small(v) => match v.unsigned_abs() {
                magnitude if magnitude < BASE as u64 => 1,
                magnitude if magnitude < TWO_LIMBS => 2,
                _ => 3,
            },
            Repr::Big { limbs, .. } => limbs.len(),
        }
    }

    pub fn neg(&self) -> Int {
        match &self.0 {
            Repr::Small(v) => match v.checked_neg() {
                Some(negated) => Int(Repr::Small(negated)),
                None => Int::from_parts(false, limbs_of(v.unsigned_abs())),
            },
            Repr::Big { negative, limbs } => Int::from_parts(!negative, limbs.to_vec()),
        }
    }

    /// Sign and magnitude. Zero is reported as non-negative with no limbs.
    fn parts(&self) -> (bool, Cow<'_, [u32]>) {
        match &self.0 {
            Repr::Small(v) => (*v < 0, Cow::Owned(limbs_of(v.unsigned_abs()))),
            Repr::Big { negative, limbs } => (*negative, Cow::Borrowed(limbs)),
        }
    }

    /// Normalizes a sign and magnitude, storing the value inline when it fits.
    fn from_parts(negative: bool, mut limbs: Vec<u32>) -> Int {
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        if limbs.len() <= 3 {
            let magnitude = limbs
                .iter()
                .rev()
                .fold(0i128, |m, &limb| m * i128::from(BASE) + i128::from(limb));
            if let Ok(small) = i64::try_from(if negative { -magnitude } else { magnitude }) {
                return Int(Repr::Small(small));
            }
        }
        Int(Repr::Big {
            negative,
            limbs: limbs.into(),
        })
    }

    /// Adds a signed magnitude to this value.
    fn add_parts(&self, negative: bool, magnitude: &[u32]) -> Int {
        let (own_negative, own) = self.parts();
        if own_negative == negative {
            return Int::from_parts(negative, add_magnitudes(&own, magnitude));
        }
        match compare_magnitudes(&own, magnitude) {
            Ordering::Equal => Int(Repr::Small(0)),
            Ordering::Greater => Int::from_parts(own_negative, sub_magnitudes(&own, magnitude)),
            Ordering::Less => Int::from_parts(negative, sub_magnitudes(magnitude, &own)),
        }
    }
}

fn limbs_of(mut magnitude: u64) -> Vec<u32> {
    let mut limbs = Vec::new();
    while magnitude > 0 {
        limbs.push((magnitude % u64::from(BASE)) as u32);
        magnitude /= u64::from(BASE);
    }
    limbs
}

fn add_magnitudes(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len().max(b.len()) + 1);
    let mut carry = 0;
    for i in 0..a.len().max(b.len()) {
        let sum = a.get(i).copied().unwrap_or(0) + b.get(i).copied().unwrap_or(0) + carry;
        out.push(sum % BASE);
        carry = sum / BASE;
    }
    out.push(carry);
    out
}

/// `a - b` for magnitudes with `a >= b`.
fn sub_magnitudes(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len());
    let mut borrow = 0;
    for (i, &limb) in a.iter().enumerate() {
        let take = b.get(i).copied().unwrap_or(0) + borrow;
        borrow = u32::from(limb < take);
        out.push(limb + borrow * BASE - take);
    }
    out
}

/// The product of two magnitudes, by the schoolbook method. It may end in zero limbs.
fn mul_magnitudes(a: &[u32], b: &[u32]) -> Vec<u32> {
    let base = u64::from(BASE);
    let mut out = vec![0; a.len() + b.len()];
    for (i, &x) in a.iter().enumerate() {
        // A limb product plus the limb already there plus a carry stays below the square of
        // the base, so the carry stays below the base.
        let mut carry = 0;
        for (j, &y) in b.iter().enumerate() {
            let sum = u64::from(x) * u64::from(y) + u64::from(out[i + j]) + carry;
            out[i + j] = (sum % base) as u32;
            carry = sum / base;
        }
        out[i + b.len()] = carry as u32;
    }
    out
}

/// Quotient and remainder of `a / b` for magnitudes with `b` above zero, by long division.
/// Either may end in zero limbs.
fn div_magnitudes(a: &[u32], b: &[u32]) -> Result<(Vec<u32>, Vec<u32>), Defect> {
    let base = u64::from(BASE);
    let mut quotient = vec![0; a.len()];
    if let [by] = b {
        let mut rest = 0;
        for (i, &limb) in a.iter().enumerate().rev() {
            let part = rest * base + u64::from(limb);
            quotient[i] = (part / u64::from(*by)) as u32;
            rest = part % u64::from(*by);
        }
        return Ok((quotient, vec![rest as u32]));
    }
    // The dividend is brought down one limb at a time. `rest` stays below `b`, so with the
    // next limb it is below `b` times the base and the quotient limb is below the base.
    let mut rest: Vec<u32> = Vec::with_capacity(b.len() + 1);
    for (i, &limb) in a.iter().enumerate().rev() {
        rest.insert(0, limb);
        while rest.last() == Some(&0) {
            rest.pop();
        }
        let estimate = quotient_limb(&rest, b);
        quotient[i] = take_quotient_limb(&mut rest, b, estimate)?;
    }
    Ok((quotient, rest))
}

/// Takes `b` out of `rest` as often as it fits and says how often, starting from the estimate
/// `digit`. The estimate is never too large and at most one too small, so one correction is
/// all there is. Whatever does not end with `rest` below `b` and a count below the base is a
/// defect: it is reported, never repaired by more corrections.
fn take_quotient_limb(rest: &mut Vec<u32>, b: &[u32], digit: u128) -> Result<u32, Defect> {
    // Below the base, so the one correction cannot overflow it.
    let mut digit = u32::try_from(digit).map_err(|_| Defect)?;
    if digit >= BASE {
        return Err(Defect);
    }
    sub_multiple(rest, b, digit)?;
    if compare_magnitudes(rest, b) != Ordering::Less {
        sub_multiple(rest, b, 1)?;
        digit += 1;
    }
    if digit < BASE && compare_magnitudes(rest, b) == Ordering::Less {
        Ok(digit)
    } else {
        Err(Defect)
    }
}

/// An estimate of `rest / b` from the leading limbs, for `b` of at least two limbs and
/// `rest` below `b` times the base. The leading two limbs of `b` are rounded up and the
/// limbs of `rest` beside them are rounded down, so the estimate is never above the quotient.
fn quotient_limb(rest: &[u32], b: &[u32]) -> u128 {
    let base = u128::from(BASE);
    let at = |limbs: &[u32], i: usize| u128::from(limbs.get(i).copied().unwrap_or(0));
    let top = b.len() - 1;
    let by = at(b, top) * base + at(b, top - 1) + 1;
    let part = (at(rest, top + 1) * base + at(rest, top)) * base + at(rest, top - 1);
    part / by
}

/// `rest -= b * times` in place. Leading zero limbs are dropped. A product above `rest` is a
/// defect of the caller, and `rest` then holds nothing of use.
fn sub_multiple(rest: &mut Vec<u32>, b: &[u32], times: u32) -> Result<(), Defect> {
    let base = u64::from(BASE);
    if times > 0 && rest.len() < b.len() {
        return Err(Defect);
    }
    // What is still to take from the next limb: the carry of the product and the borrow.
    let mut take = 0;
    for (i, limb) in rest.iter_mut().enumerate() {
        take += u64::from(b.get(i).copied().unwrap_or(0)) * u64::from(times);
        let low = take % base;
        take /= base;
        if u64::from(*limb) < low {
            *limb = (u64::from(*limb) + base - low) as u32;
            take += 1;
        } else {
            *limb = (u64::from(*limb) - low) as u32;
        }
    }
    while rest.last() == Some(&0) {
        rest.pop();
    }
    // Something left to take means the product was the larger number.
    if take == 0 { Ok(()) } else { Err(Defect) }
}

fn compare_magnitudes(a: &[u32], b: &[u32]) -> Ordering {
    a.len()
        .cmp(&b.len())
        .then_with(|| a.iter().rev().cmp(b.iter().rev()))
}

impl From<i64> for Int {
    fn from(value: i64) -> Int {
        Int(Repr::Small(value))
    }
}

impl From<usize> for Int {
    fn from(value: usize) -> Int {
        match i64::try_from(value) {
            Ok(small) => Int(Repr::Small(small)),
            Err(_) => Int::from_parts(false, limbs_of(value as u64)),
        }
    }
}

impl Ord for Int {
    fn cmp(&self, other: &Int) -> Ordering {
        match (&self.0, &other.0) {
            (Repr::Small(a), Repr::Small(b)) => a.cmp(b),
            // A big value lies outside the inline range, so its sign alone decides.
            (Repr::Big { negative, .. }, Repr::Small(_)) => {
                if *negative {
                    Ordering::Less
                } else {
                    Ordering::Greater
                }
            }
            (Repr::Small(_), Repr::Big { negative, .. }) => {
                if *negative {
                    Ordering::Greater
                } else {
                    Ordering::Less
                }
            }
            (
                Repr::Big {
                    negative: a,
                    limbs: x,
                },
                Repr::Big {
                    negative: b,
                    limbs: y,
                },
            ) => match (a, b) {
                (false, false) => compare_magnitudes(x, y),
                (true, true) => compare_magnitudes(y, x),
                (false, true) => Ordering::Greater,
                (true, false) => Ordering::Less,
            },
        }
    }
}

impl PartialOrd for Int {
    fn partial_cmp(&self, other: &Int) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Decimal text at any size, the single conversion used by every rendering of a value.
impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Repr::Small(v) => write!(f, "{v}"),
            Repr::Big { negative, limbs } => {
                if *negative {
                    f.write_str("-")?;
                }
                let mut high_to_low = limbs.iter().rev();
                if let Some(top) = high_to_low.next() {
                    write!(f, "{top}")?;
                }
                high_to_low.try_for_each(|limb| write!(f, "{limb:0width$}", width = LIMB_DIGITS))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(text: &str) -> Int {
        let (negative, digits) = match text.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, text),
        };
        let value = Int::from_digits(&digits.bytes().map(|b| b - b'0').collect::<Vec<_>>());
        if negative { value.neg() } else { value }
    }

    #[test]
    fn huge_integers_keep_every_digit() {
        let zeros = "0".repeat(4600);
        let power = int(&format!("1{zeros}"));
        assert_eq!(power.to_string(), format!("1{zeros}"));
        assert_eq!(power.neg().to_string(), format!("-1{zeros}"));
        assert_eq!(power.sub(&Int::from(1_i64)).to_string(), "9".repeat(4600));
        assert_eq!(
            int(&"9".repeat(4500)).add(&Int::from(1_i64)),
            int(&format!("1{}", "0".repeat(4500)))
        );
    }

    #[test]
    fn arithmetic_crosses_the_inline_range_in_both_directions() {
        let max = Int::from(i64::MAX);
        let above = max.add(&Int::from(1_i64));
        assert_eq!(above.to_string(), "9223372036854775808");
        assert_eq!(above.sub(&Int::from(1_i64)), max);
        assert_eq!(above.neg(), Int::from(i64::MIN));
        assert_eq!(Int::from(i64::MIN).neg(), above);
        assert_eq!(
            Int::from(i64::MIN).sub(&Int::from(1_i64)).to_string(),
            "-9223372036854775809"
        );
        assert_eq!(
            int("99999999999999999999").add(&Int::from(1_i64)),
            int("100000000000000000000")
        );
        assert_eq!(
            int("100000000000000000000").sub(&int("100000000000000000000")),
            Int::from(0_i64)
        );
    }

    /// A fixed sequence of well mixed numbers, so every run tests the same values.
    struct Sequence(u64);

    impl Sequence {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mixed = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            let mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            mixed ^ (mixed >> 31)
        }

        fn below(&mut self, bound: u64) -> u64 {
            self.next() % bound
        }

        /// Decimal text of a number above zero with at most `longest` digits. Runs of 0 and
        /// of 9 are frequent, since they make the carries, the borrows and the zero limbs.
        fn digits(&mut self, longest: u64) -> String {
            let len = 1 + self.below(longest);
            let mut text = String::new();
            while (text.len() as u64) < len {
                let run = 1 + self.below(12);
                let digit = match self.below(4) {
                    0 => '0',
                    1 => '9',
                    _ => char::from(b'0' + self.below(10) as u8),
                };
                (0..run).for_each(|_| text.push(digit));
            }
            text.truncate(len as usize);
            let text = text.trim_start_matches('0');
            if text.is_empty() {
                "1".to_string()
            } else {
                text.to_string()
            }
        }

        /// A number of at most `longest` digits, negative about half the time.
        fn signed(&mut self, longest: u64) -> Int {
            let value = int(&self.digits(longest));
            if self.below(2) == 0 {
                value.neg()
            } else {
                value
            }
        }
    }

    fn div_rem(a: &Int, b: &Int) -> (Int, Int) {
        a.div_rem(b.positive().expect("a positive divisor"))
            .expect("a division without a defect")
    }

    /// Where the result fits a machine type, it must be the machine's own.
    #[test]
    fn products_and_quotients_agree_with_machine_arithmetic() {
        let edges: [i128; 16] = [
            0,
            1,
            2,
            7,
            999_999_999,
            1_000_000_000,
            1_000_000_001,
            3_037_000_499,
            3_037_000_500,
            999_999_999_999_999_999,
            1_000_000_000_000_000_000,
            i64::MAX as i128,
            i64::MAX as i128 + 1,
            u64::MAX as i128,
            999_999_999_999_999_999_999_999_999,
            1_000_000_000_000_000_000_000_000_000,
        ];
        let mut sequence = Sequence(1);
        let mut values: Vec<i128> = edges.iter().flat_map(|&edge| [edge, -edge]).collect();
        values.extend((0..400).map(|_| {
            let wide = (i128::from(sequence.next()) << 36) ^ i128::from(sequence.next());
            let narrowed = wide >> sequence.below(100);
            if sequence.below(2) == 0 {
                -narrowed
            } else {
                narrowed
            }
        }));
        let of = |value: i128| int(&value.to_string());
        for &a in &values {
            assert_eq!(of(a).to_string(), a.to_string());
            for &b in &values {
                if let Some(product) = a.checked_mul(b) {
                    assert_eq!(of(a).mul(&of(b)), of(product), "{a} * {b}");
                }
                assert_eq!(of(b).positive().is_some(), b > 0, "{b}");
                if b > 0 {
                    let expected = (of(a.div_euclid(b)), of(a.rem_euclid(b)));
                    assert_eq!(div_rem(&of(a), &of(b)), expected, "{a} / {b}");
                }
            }
        }
    }

    /// Division is checked against multiplication and multiplication against addition, on
    /// numbers of up to 40 limbs with divisors of one limb and of many.
    #[test]
    fn division_and_multiplication_keep_their_laws_on_long_numbers() {
        let (zero, one) = (Int::from(0_i64), Int::from(1_i64));
        let mut sequence = Sequence(2);
        for round in 0..3000 {
            let a = sequence.signed(360);
            let b = int(&sequence.digits(if round % 3 == 0 { 9 } else { 200 }));
            let (q, r) = div_rem(&a, &b);
            assert_eq!(q.mul(&b).add(&r), a, "{a} / {b}");
            assert!(zero <= r && r < b, "{a} % {b} is {r}");
            // A quotient and a remainder that are known beforehand.
            let c = sequence.signed(120);
            let known = int(&sequence.digits(200));
            let (_, below) = div_rem(&known, &b);
            assert_eq!(div_rem(&c.mul(&b).add(&below), &b), (c.clone(), below));
            // The product by its laws.
            assert_eq!(a.mul(&c), c.mul(&a));
            assert_eq!(a.mul(&c.add(&one)), a.mul(&c).add(&a));
            assert_eq!(a.mul(&c.add(&b)), a.mul(&c).add(&a.mul(&b)));
            assert_eq!(a.neg().mul(&c), a.mul(&c).neg());
            // Equal numbers have one representation, also through decimal text.
            for value in [a.mul(&c), q, r] {
                assert_eq!(int(&value.to_string()), value);
            }
        }
    }

    /// A product of two numbers made of nines has the largest carries there are, and its
    /// digits are known: `(10^n - 1)^2` is `n - 1` nines, an 8, `n - 1` zeros and a 1.
    #[test]
    fn the_largest_carries_are_kept() {
        for n in [1, 8, 9, 10, 17, 18, 19, 27, 100, 4600] {
            let nines = int(&"9".repeat(n));
            let square = format!("{}8{}1", "9".repeat(n - 1), "0".repeat(n - 1));
            assert_eq!(nines.mul(&nines).to_string(), square, "{n} nines");
            assert_eq!(nines.neg().mul(&nines).to_string(), format!("-{square}"));
            assert_eq!(div_rem(&int(&square), &nines), (nines, Int::from(0_i64)));
        }
    }

    /// The first estimate of a quotient limb can be one too small, here 999999998 for
    /// 999999999: once for a quotient of one limb, once for the last limb of a long one.
    #[test]
    fn a_quotient_limb_estimated_too_small_is_corrected() {
        let divisor = int("1000000000000000001");
        let dividend = int("999999999000000000999999999");
        let expected = (int("999999999"), Int::from(0_i64));
        assert_eq!(div_rem(&dividend, &divisor), expected);

        let divisor = int("1000000000999999999");
        let quotient = int(&"9".repeat(90));
        let dividend = quotient.mul(&divisor).add(&Int::from(1_i64));
        assert_eq!(div_rem(&dividend, &divisor), (quotient, Int::from(1_i64)));
    }

    /// One correction is all a quotient limb gets. An estimate that is too large or more than
    /// one too small is a defect at once, with no further corrections. 7000000005 holds
    /// 1000000001 six times with 999999999 left.
    #[test]
    fn a_quotient_limb_outside_its_bounds_is_a_defect_at_once() {
        let b = [1, 1];
        let step = |estimate: u128| {
            let mut rest = vec![5, 7];
            take_quotient_limb(&mut rest, &b, estimate).map(|digit| (digit, rest))
        };
        assert_eq!(step(6), Ok((6, vec![999_999_999])));
        assert_eq!(step(5), Ok((6, vec![999_999_999])));
        assert_eq!(step(4), Err(Defect));
        assert_eq!(step(0), Err(Defect));
        assert_eq!(step(7), Err(Defect));
        assert_eq!(step(u128::from(BASE)), Err(Defect));
        assert_eq!(step(u128::from(u32::MAX)), Err(Defect));
        assert_eq!(step(u128::MAX), Err(Defect));
        // A divisor longer than what is left holds it no times.
        let mut rest = vec![5];
        assert_eq!(take_quotient_limb(&mut rest, &b, 0), Ok(0));
        assert_eq!(take_quotient_limb(&mut rest, &b, 1), Err(Defect));
        // Twice 500000000000000000 is one limb longer than 7000000005. What is left over
        // from the limbs that are there looks like a remainder and is none.
        let mut rest = vec![5, 7];
        let half = [0, 500_000_000];
        assert_eq!(take_quotient_limb(&mut rest, &half, 2), Err(Defect));
    }

    /// Rounding is downward, so the remainder is never negative, and a result that fits the
    /// inline range is stored inline.
    #[test]
    fn division_rounds_down_on_both_sides_of_zero() {
        let pair = |a: &str, b: &str| {
            let (q, r) = div_rem(&int(a), &int(b));
            (q.to_string(), r.to_string())
        };
        let shown = |q: &str, r: &str| (q.to_string(), r.to_string());
        assert_eq!(pair("7", "2"), shown("3", "1"));
        assert_eq!(pair("-7", "2"), shown("-4", "1"));
        assert_eq!(pair("-6", "2"), shown("-3", "0"));
        assert_eq!(pair("-1", "2"), shown("-1", "1"));
        assert_eq!(pair("0", "5"), shown("0", "0"));
        let big = "123456789012345678901234567890";
        assert_eq!(
            pair(big, "1000000000000000000000"),
            shown("123456789", "12345678901234567890")
        );
        assert_eq!(
            pair(&format!("-{big}"), "1000000000000000000000"),
            shown("-123456790", "987654321098765432110")
        );
        assert_eq!(pair(&format!("-{big}"), big), shown("-1", "0"));
        assert_eq!(
            pair("-1", big),
            shown("-1", "123456789012345678901234567889")
        );
        assert_eq!(pair("5", big), shown("0", "5"));
        // Back inside the inline range, the value is the inline one.
        let (q, r) = div_rem(&int(big).mul(&int("-3")), &int(big));
        assert_eq!((q, r), (Int::from(-3_i64), Int::from(0_i64)));
        assert!(int("0").positive().is_none());
        assert!(int("-5").positive().is_none());
        assert!(int(&format!("-{big}")).positive().is_none());
        assert!(int(big).positive().is_some());
    }

    #[test]
    fn copies_of_a_long_number_share_its_limbs() {
        let long = int(&"7".repeat(900));
        match (&long.0, &long.clone().0) {
            (Repr::Big { limbs: a, .. }, Repr::Big { limbs: b, .. }) => assert!(Rc::ptr_eq(a, b)),
            other => panic!("expected two long numbers, got {other:?}"),
        }
    }

    #[test]
    fn length_counts_groups_of_nine_digits() {
        for (digits, limbs) in [(1, 1), (9, 1), (10, 2), (18, 2), (19, 3), (27, 3), (28, 4)] {
            let value = int(&"9".repeat(digits));
            assert_eq!(value.limbs(), limbs, "{digits} digits");
            assert_eq!(value.neg().limbs(), limbs, "{digits} digits below zero");
        }
        assert_eq!(Int::from(0_i64).limbs(), 1);
        assert_eq!(Int::from(i64::MIN).limbs(), 3);
        assert_eq!(int(&format!("1{}", "0".repeat(4600))).limbs(), 512);
    }

    #[test]
    fn order_is_numeric_across_representations() {
        let mut values = [
            int("5"),
            int("-100000000000000000000"),
            int("100000000000000000000"),
            int("-7"),
            int("99999999999999999999"),
        ];
        values.sort();
        let shown: Vec<String> = values.iter().map(Int::to_string).collect();
        assert_eq!(
            shown,
            [
                "-100000000000000000000",
                "-7",
                "5",
                "99999999999999999999",
                "100000000000000000000"
            ]
        );
    }
}
