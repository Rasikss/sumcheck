module Sumcheck.Verifier
#set-options "--fuel 0 --ifuel 1 --z3rlimit 15"
open FStar.Mul
open Core_models

/// Outcome of a verification step or of a whole protocol run.
type t_VerifyResult =
  | VerifyResult_Ok : t_VerifyResult
  | VerifyResult_Err : t_VerifyResult

let t_VerifyResult_cast_to_repr (x: t_VerifyResult) : isize =
  match x <: t_VerifyResult with
  | VerifyResult_Ok  -> mk_isize 0
  | VerifyResult_Err  -> mk_isize 1

/// The verifier's state: the problem shape it expects and the sum it is checking.
type t_Verifier = {
  f_num_vars:usize;
  f_claimed_sum:u64;
  f_degree:usize
}

/// Validates one round message's two values and folds the claim forward.
let check_pair (s0 s1 current_claim r: u64) : Core_models.Result.t_Result u64 t_VerifyResult =
  if s0 >=. Sumcheck.Field.v_P || s1 >=. Sumcheck.Field.v_P
  then
    Core_models.Result.Result_Err (VerifyResult_Err <: t_VerifyResult)
    <:
    Core_models.Result.t_Result u64 t_VerifyResult
  else
    if (Sumcheck.Field.field_add s0 s1 <: u64) <>. current_claim
    then
      Core_models.Result.Result_Err (VerifyResult_Err <: t_VerifyResult)
      <:
      Core_models.Result.t_Result u64 t_VerifyResult
    else
      Core_models.Result.Result_Ok (Sumcheck.Field.lin_eval_2_ s0 s1 r)
      <:
      Core_models.Result.t_Result u64 t_VerifyResult

/// Checks that a round message has the expected shape, then validates it.
/// Requires `evals.len() == degree + 1` before delegating to [`check_pair`] on the first two values.
let check_round_impl (degree: usize) (msg: Sumcheck.Prover.t_RoundMessage) (current_claim r: u64)
    : Prims.Pure (Core_models.Result.t_Result u64 t_VerifyResult)
      (requires
        degree >=. mk_usize 1 && degree <. (Core_models.Num.impl_usize__MAX -! mk_usize 1 <: usize))
      (fun _ -> Prims.l_True) =
  if
    (Alloc.Vec.impl_1__len #u64 #Alloc.Alloc.t_Global msg.Sumcheck.Prover.f_evals <: usize) <>.
    (degree +! mk_usize 1 <: usize)
  then
    Core_models.Result.Result_Err (VerifyResult_Err <: t_VerifyResult)
    <:
    Core_models.Result.t_Result u64 t_VerifyResult
  else
    check_pair (msg.Sumcheck.Prover.f_evals.[ mk_usize 0 ] <: u64)
      (msg.Sumcheck.Prover.f_evals.[ mk_usize 1 ] <: u64)
      current_claim
      r

/// Creates a verifier for a `num_vars`-round run checking `claimed_sum`, with round polynomials of the given `degree`.
let impl_Verifier__new (num_vars: usize) (claimed_sum: u64) (degree: usize) : t_Verifier =
  { f_num_vars = num_vars; f_claimed_sum = claimed_sum; f_degree = degree } <: t_Verifier

/// Verifies one round against `current_claim` under challenge `r`.
/// Rejects out-of-range degrees, then returns the folded claim for the next round on success or [`VerifyResult::Err`] on any inconsistency.
let impl_Verifier__check_round
      (self: t_Verifier)
      (msg: Sumcheck.Prover.t_RoundMessage)
      (current_claim r: u64)
    : Core_models.Result.t_Result u64 t_VerifyResult =
  if
    self.f_degree =. mk_usize 0 ||
    self.f_degree >=. (Core_models.Num.impl_usize__MAX -! mk_usize 1 <: usize)
  then
    Core_models.Result.Result_Err (VerifyResult_Err <: t_VerifyResult)
    <:
    Core_models.Result.t_Result u64 t_VerifyResult
  else check_round_impl self.f_degree msg current_claim r

/// The final check: accepts iff the last folded claim equals the oracle's evaluation of `g` at the accumulated random point.
let impl_Verifier__check_final (self: t_Verifier) (final_claim oracle_val: u64) : t_VerifyResult =
  if final_claim =. oracle_val
  then VerifyResult_Ok <: t_VerifyResult
  else VerifyResult_Err <: t_VerifyResult
