//! Arithmetic in the prime field `F_P` with `P = 2^61 - 1` (a Mersenne prime).

#[cfg(not(hax))]
use rand::Rng;

/// The field modulus, the Mersenne prime `2^61 - 1`.
pub const P: u64 = 2305843009213693951;

/// Adds two field elements: returns `(a + b) mod P`.
///
/// Assumes `a, b < P`. Because `a + b < 2P < 2^62`, the sum never overflows a
/// [`u64`] and at most one subtraction of `P` is needed to bring it back into `[0, P)`.
#[cfg_attr(hax, hax_lib::requires(a < P && b < P))]
#[cfg_attr(hax, hax_lib::ensures(|result| result < P))]
pub fn field_add(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= P { s - P } else { s }
}

/// Subtracts two field elements: returns `(a - b) mod P`.
///
/// Assumes `a, b < P`. When `a < b` the result is computed as `a + P - b` to stay within unsigned arithmetic while landing in `[0, P)`.
#[cfg_attr(hax, hax_lib::requires(a < P && b < P))]
#[cfg_attr(hax, hax_lib::ensures(|result| result < P))]
pub fn field_sub(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + P - b }
}

/// Multiplies two field elements: returns `(a * b) mod P`.
///
/// Assumes `a, b < P`. The product is formed in [`u128`] to avoid overflow before reduction modulo `P`.
#[cfg_attr(hax, hax_lib::requires(a < P && b < P))]
#[cfg_attr(hax, hax_lib::ensures(|result| result < P))]
pub fn field_mul(a: u64, b: u64) -> u64 {
    let wide: u128 = (a as u128) * (b as u128);
    (wide % (P as u128)) as u64
}

/// Evaluates the line through `(0, s0)` and `(1, s1)` at the point `r`.
///
/// Returns `s0 + (s1 - s0) * r`, the degree-1 Lagrange interpolation used to
/// fold one round's claim.
#[cfg_attr(hax, hax_lib::ensures(|result| result < P))]
pub fn lin_eval_2(s0: u64, s1: u64, r: u64) -> u64 {
    let s0 = s0 % P;
    let s1 = s1 % P;
    let r = r % P;
    field_add(field_mul(field_sub(s1, s0), r), s0)
}

/// Draws a field element uniformly at random from `[0, P)`.
#[cfg(not(hax))]
pub fn sample_field<R: Rng + ?Sized>(rng: &mut R) -> u64 {
    const MASK_61: u64 = (1u64 << 61) - 1; // = P
    loop {
        let candidate = rng.next_u64() & MASK_61;
        if candidate < P {
            return candidate;
        }
    }
}
