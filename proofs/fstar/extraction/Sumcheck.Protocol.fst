module Sumcheck.Protocol
#set-options "--fuel 0 --ifuel 1 --z3rlimit 15"
open FStar.Mul
open Core_models

/// Runs the verifier over a complete transcript and returns the verdict.
/// Starting from `claimed_sum`, it checks each round message against the
/// current claim and challenge, folding the claim forward. Any failed round rejects immediately. After `num_vars` rounds
/// it compares the final claim against `oracle_value`. The per-variable degree is fixed to `1`, matching the multilinear case.
assume
val run_verifier':
    num_vars: usize ->
    claimed_sum: u64 ->
    messages: Alloc.Vec.t_Vec Sumcheck.Prover.t_RoundMessage Alloc.Alloc.t_Global ->
    challenges: Alloc.Vec.t_Vec u64 Alloc.Alloc.t_Global ->
    oracle_value: u64
  -> Sumcheck.Verifier.t_VerifyResult

unfold
let run_verifier = run_verifier'

/// Builds a full prover transcript for the polynomial given by `evals`.
/// Returns the claimed sum, the per-round messages, and the oracle evaluation at the challenge point.
/// If `tamper` is `Some((k, m))`, round `k`\'s honest message is replaced by `m`, which is how the cheating-prover scenarios are constructed.
assume
val build_transcript':
    evals: Alloc.Vec.t_Vec u64 Alloc.Alloc.t_Global ->
    num_vars: usize ->
    challenges: t_Slice u64 ->
    tamper: Core_models.Option.t_Option (usize & Sumcheck.Prover.t_RoundMessage)
  -> (u64 & Alloc.Vec.t_Vec Sumcheck.Prover.t_RoundMessage Alloc.Alloc.t_Global & u64)

unfold
let build_transcript = build_transcript'

/// Honest run with caller-supplied challenges; should always return [`VerifyResult::Ok`] (completeness).
assume
val simulate_sumcheck':
    evals: Alloc.Vec.t_Vec u64 Alloc.Alloc.t_Global ->
    num_vars: usize ->
    challenges: Alloc.Vec.t_Vec u64 Alloc.Alloc.t_Global
  -> Sumcheck.Verifier.t_VerifyResult

unfold
let simulate_sumcheck = simulate_sumcheck'

/// Cheating run: the honest message in round `tamper_round` is replaced by `bad_msg`, exercising the soundness direction.
assume
val simulate_with_bad_round':
    evals: Alloc.Vec.t_Vec u64 Alloc.Alloc.t_Global ->
    num_vars: usize ->
    tamper_round: usize ->
    bad_msg: Sumcheck.Prover.t_RoundMessage ->
    challenges: Alloc.Vec.t_Vec u64 Alloc.Alloc.t_Global
  -> Sumcheck.Verifier.t_VerifyResult

unfold
let simulate_with_bad_round = simulate_with_bad_round'

/// Cheating run: the prover claims `H + delta` instead of the true sum, exercising soundness against a wrong initial claim.
assume
val simulate_with_wrong_sum':
    evals: Alloc.Vec.t_Vec u64 Alloc.Alloc.t_Global ->
    num_vars: usize ->
    delta: u64 ->
    challenges: Alloc.Vec.t_Vec u64 Alloc.Alloc.t_Global
  -> Sumcheck.Verifier.t_VerifyResult

unfold
let simulate_with_wrong_sum = simulate_with_wrong_sum'
