module Sumcheck.Prover
#set-options "--fuel 0 --ifuel 1 --z3rlimit 15"
open FStar.Mul
open Core_models

/// One round's message from prover to verifier.
type t_RoundMessage = { f_evals:Alloc.Vec.t_Vec u64 Alloc.Alloc.t_Global }

let impl_2: Core_models.Clone.t_Clone t_RoundMessage =
  { f_clone = (fun x -> x); f_clone_pre = (fun _ -> True); f_clone_post = (fun _ _ -> True) }

/// Evaluates the round polynomial at the challenge `r`.
/// Interpolates the line through `(0, evals[0])` and `(1, evals[1])` at `r`.
assume
val impl_RoundMessage__eval_at': self: t_RoundMessage -> r: u64 -> u64

unfold
let impl_RoundMessage__eval_at = impl_RoundMessage__eval_at'

/// Returns `g_j(0) + g_j(1)`, the value this message claims for the previous round.
assume
val impl_RoundMessage__sum': self: t_RoundMessage -> u64

unfold
let impl_RoundMessage__sum = impl_RoundMessage__sum'

/// The honest prover: it owns the polynomial `g` and produces round messages.
type t_Prover = { f_poly:Sumcheck.Poly.t_MLPoly }

/// Creates a prover for the given multilinear polynomial.
let impl_Prover__new (poly: Sumcheck.Poly.t_MLPoly) : t_Prover = { f_poly = poly } <: t_Prover

/// Returns the claimed sum `H = Σ_{x ∈ {0,1}^v} g(x)` over the whole hypercube.
assume
val impl_Prover__claimed_sum': self: t_Prover -> u64

unfold
let impl_Prover__claimed_sum = impl_Prover__claimed_sum'

/// Produces the round message for the next variable.
assume
val impl_Prover__round_poly': self: t_Prover -> challenges: t_Slice u64 -> degree: usize
  -> t_RoundMessage

unfold
let impl_Prover__round_poly = impl_Prover__round_poly'

/// Evaluates `g` at `point`, standing in for the evaluation oracle the verifier queries once at the end of the protocol.
assume
val impl_Prover__oracle_eval': self: t_Prover -> point: Alloc.Vec.t_Vec u64 Alloc.Alloc.t_Global
  -> u64

unfold
let impl_Prover__oracle_eval = impl_Prover__oracle_eval'
