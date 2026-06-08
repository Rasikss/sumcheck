module Sumcheck.Field
#set-options "--fuel 0 --ifuel 1 --z3rlimit 15"
open FStar.Mul
open Core_models

/// The field modulus, the Mersenne prime `2^61 - 1`.
let v_P: u64 = mk_u64 2305843009213693951

/// Adds two field elements: returns `(a + b) mod P`.
/// Assumes `a, b < P`. Because `a + b < 2P < 2^62`, the sum never overflows a
/// [`u64`] and at most one subtraction of `P` is needed to bring it back into `[0, P)`.
let field_add (a b: u64)
    : Prims.Pure u64
      (requires a <. v_P && b <. v_P)
      (ensures
        fun result ->
          let result:u64 = result in
          result <. v_P) =
  let s:u64 = a +! b in
  if s >=. v_P then s -! v_P else s

/// Subtracts two field elements: returns `(a - b) mod P`.
/// Assumes `a, b < P`. When `a < b` the result is computed as `a + P - b` to stay within unsigned arithmetic while landing in `[0, P)`.
let field_sub (a b: u64)
    : Prims.Pure u64
      (requires a <. v_P && b <. v_P)
      (ensures
        fun result ->
          let result:u64 = result in
          result <. v_P) = if a >=. b then a -! b else (a +! v_P <: u64) -! b

/// Multiplies two field elements: returns `(a * b) mod P`.
/// Assumes `a, b < P`. The product is formed in [`u128`] to avoid overflow before reduction modulo `P`.
let field_mul (a b: u64)
    : Prims.Pure u64
      (requires a <. v_P && b <. v_P)
      (ensures
        fun result ->
          let result:u64 = result in
          result <. v_P) =
  let (wide: u128):u128 = (cast (a <: u64) <: u128) *! (cast (b <: u64) <: u128) in
  cast (wide %! (cast (v_P <: u64) <: u128) <: u128) <: u64

/// Evaluates the line through `(0, s0)` and `(1, s1)` at the point `r`.
/// Returns `s0 + (s1 - s0) * r`, the degree-1 Lagrange interpolation used to
/// fold one round\'s claim.
let lin_eval_2_ (s0 s1 r: u64)
    : Prims.Pure u64
      Prims.l_True
      (ensures
        fun result ->
          let result:u64 = result in
          result <. v_P) =
  let s0:u64 = s0 %! v_P in
  let s1:u64 = s1 %! v_P in
  let r:u64 = r %! v_P in
  field_add (field_mul (field_sub s1 s0 <: u64) r <: u64) s0
