//! The verifier: a few cheap checks per round and one final comparison.

use crate::field::{field_add, lin_eval_2, P};
use crate::prover::RoundMessage;

/// Outcome of a verification step or of a whole protocol run.
pub enum VerifyResult {
    /// The transcript was accepted.
    Ok,
    /// The transcript was rejected.
    Err,
}

/// The verifier's state: the problem shape it expects and the sum it is checking.
pub struct Verifier {
    /// Number of variables `v`, i.e. the number of rounds.
    pub num_vars: usize,
    /// The sum `H` the prover initially claims.
    pub claimed_sum: u64,
    /// Per-variable degree of the round polynomials.
    pub degree: usize,
}

/// Validates one round message's two values and folds the claim forward.
fn check_pair(s0: u64, s1: u64, current_claim: u64, r: u64) -> Result<u64, VerifyResult> {
    if s0 >= P || s1 >= P {
        return Err(VerifyResult::Err);
    }
    if field_add(s0, s1) != current_claim {
        return Err(VerifyResult::Err);
    }
    Ok(lin_eval_2(s0, s1, r))
}

/// Checks that a round message has the expected shape, then validates it.
///
/// Requires `evals.len() == degree + 1` before delegating to [`check_pair`] on the first two values.
#[cfg_attr(hax, hax_lib::requires(degree >= 1 && degree < usize::MAX - 1))]
fn check_round_impl(
    degree: usize,
    msg: &RoundMessage,
    current_claim: u64,
    r: u64,
) -> Result<u64, VerifyResult> {
    if msg.evals.len() != degree + 1 {
        return Err(VerifyResult::Err);
    }
    check_pair(msg.evals[0], msg.evals[1], current_claim, r)
}

impl Verifier {
    /// Creates a verifier for a `num_vars`-round run checking `claimed_sum`, with round polynomials of the given `degree`.
    pub fn new(num_vars: usize, claimed_sum: u64, degree: usize) -> Verifier {
        Verifier {
            num_vars,
            claimed_sum,
            degree,
        }
    }

    /// Verifies one round against `current_claim` under challenge `r`.
    ///
    /// Rejects out-of-range degrees, then returns the folded claim for the next round on success or [`VerifyResult::Err`] on any inconsistency.
    pub fn check_round(
        &self,
        msg: &RoundMessage,
        current_claim: u64,
        r: u64,
    ) -> Result<u64, VerifyResult> {
        if self.degree == 0 || self.degree >= usize::MAX - 1 {
            return Err(VerifyResult::Err);
        }
        check_round_impl(self.degree, msg, current_claim, r)
    }

    /// The final check: accepts iff the last folded claim equals the oracle's evaluation of `g` at the accumulated random point.
    pub fn check_final(&self, final_claim: u64, oracle_val: u64) -> VerifyResult {
        if final_claim == oracle_val {
            VerifyResult::Ok
        } else {
            VerifyResult::Err
        }
    }
}
