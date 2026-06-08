module Sumcheck.Poly
#set-options "--fuel 0 --ifuel 1 --z3rlimit 15"
open FStar.Mul
open Core_models

/// A multilinear polynomial over `{0,1}^m`, held as a dense evaluation table.
type t_MLPoly = {
  f_evals:Alloc.Vec.t_Vec u64 Alloc.Alloc.t_Global;
  f_num_vars:usize
}

/// Builds a polynomial from its evaluation table and variable count.
/// `evals` is expected to have length `2^num_vars`.
let impl_MLPoly__new (evals: Alloc.Vec.t_Vec u64 Alloc.Alloc.t_Global) (num_vars: usize) : t_MLPoly =
  { f_evals = evals; f_num_vars = num_vars } <: t_MLPoly

/// Fixes the leading variable to `r`, returning a polynomial on the remaining `num_vars - 1` variables.
/// halves from `2^k` to `2^{k-1}`.
assume
val impl_MLPoly__fix_variable': self: t_MLPoly -> r: u64 -> t_MLPoly

unfold
let impl_MLPoly__fix_variable = impl_MLPoly__fix_variable'

/// Computes the round polynomial for the leading variable, sampled at the points `0, 1, …, degree`.
assume
val impl_MLPoly__round_poly': self: t_MLPoly -> degree: usize
  -> Alloc.Vec.t_Vec u64 Alloc.Alloc.t_Global

unfold
let impl_MLPoly__round_poly = impl_MLPoly__round_poly'

/// Evaluates the polynomial at a full point by fixing each variable in turn.
assume
val impl_MLPoly__evaluate': self: t_MLPoly -> point: t_Slice u64 -> u64

unfold
let impl_MLPoly__evaluate = impl_MLPoly__evaluate'
