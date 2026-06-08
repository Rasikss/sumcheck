//! End-to-end protocol: the pure verifier loop and `simulate_*` drivers.
//!
//! The `simulate_*` wrappers build a transcript with an honest or deliberately
//! cheating prover and feed it to that verifier, which is how the test suite
//! exercises completeness and soundness.

use crate::field::field_add;
use crate::poly::MLPoly;
use crate::prover::{Prover, RoundMessage};
use crate::verifier::{Verifier, VerifyResult};

#[cfg(not(hax))]
use crate::field::sample_field;
#[cfg(not(hax))]
use rand::Rng;

/// Runs the verifier over a complete transcript and returns the verdict.
///
/// Starting from `claimed_sum`, it checks each round message against the
/// current claim and challenge, folding the claim forward. Any failed round rejects immediately. After `num_vars` rounds
/// it compares the final claim against `oracle_value`. The per-variable degree is fixed to `1`, matching the multilinear case.
#[cfg_attr(hax, hax_lib::opaque)]
pub fn run_verifier(
    num_vars: usize,
    claimed_sum: u64,
    messages: Vec<RoundMessage>,
    challenges: Vec<u64>,
    oracle_value: u64,
) -> VerifyResult {
    let degree = 1;
    let verifier = Verifier::new(num_vars, claimed_sum, degree);
    let mut current_claim = claimed_sum;
    let mut failed = false;
    let mut round = 0;

    while round < num_vars && !failed {
        let msg = &messages[round];
        let r = challenges[round];
        match verifier.check_round(msg, current_claim, r) {
            Err(_) => failed = true,
            Ok(new_claim) => current_claim = new_claim,
        }
        round += 1;
    }

    if failed {
        return VerifyResult::Err;
    }
    verifier.check_final(current_claim, oracle_value)
}

/// Builds a full prover transcript for the polynomial given by `evals`.
///
/// Returns the claimed sum, the per-round messages, and the oracle evaluation at the challenge point.
/// If `tamper` is `Some((k, m))`, round `k`'s honest message is replaced by `m`, which is how the cheating-prover scenarios are constructed.
#[cfg_attr(hax, hax_lib::opaque)]
fn build_transcript(
    evals: Vec<u64>,
    num_vars: usize,
    challenges: &[u64],
    tamper: Option<(usize, RoundMessage)>,
) -> (u64, Vec<RoundMessage>, u64) {
    let degree = 1;
    let poly = MLPoly::new(evals, num_vars);
    let prover = Prover::new(poly);
    let claimed_sum = prover.claimed_sum();

    let mut messages: Vec<RoundMessage> = Vec::new();
    let mut round = 0;
    while round < num_vars {
        let msg = match &tamper {
            Some((k, m)) if *k == round => RoundMessage {
                evals: m.evals.clone(),
            },
            _ => prover.round_poly(&challenges[..round], degree),
        };
        messages.push(msg);
        round += 1;
    }

    let oracle_value = prover.oracle_eval(&challenges.to_vec());
    (claimed_sum, messages, oracle_value)
}

/// Honest run with caller-supplied challenges; should always return [`VerifyResult::Ok`] (completeness).
#[cfg_attr(hax, hax_lib::opaque)]
pub fn simulate_sumcheck(evals: Vec<u64>, num_vars: usize, challenges: Vec<u64>) -> VerifyResult {
    let (h, msgs, oracle) = build_transcript(evals, num_vars, &challenges, None);
    run_verifier(num_vars, h, msgs, challenges, oracle)
}

/// Cheating run: the honest message in round `tamper_round` is replaced by `bad_msg`, exercising the soundness direction.
#[cfg_attr(hax, hax_lib::opaque)]
pub fn simulate_with_bad_round(
    evals: Vec<u64>,
    num_vars: usize,
    tamper_round: usize,
    bad_msg: RoundMessage,
    challenges: Vec<u64>,
) -> VerifyResult {
    let (h, msgs, oracle) =
        build_transcript(evals, num_vars, &challenges, Some((tamper_round, bad_msg)));
    run_verifier(num_vars, h, msgs, challenges, oracle)
}

/// Cheating run: the prover claims `H + delta` instead of the true sum, exercising soundness against a wrong initial claim.
#[cfg_attr(hax, hax_lib::opaque)]
pub fn simulate_with_wrong_sum(
    evals: Vec<u64>,
    num_vars: usize,
    delta: u64,
    challenges: Vec<u64>,
) -> VerifyResult {
    let (true_h, msgs, oracle) = build_transcript(evals, num_vars, &challenges, None);
    run_verifier(num_vars, field_add(true_h, delta), msgs, challenges, oracle)
}

/// Draws one uniform field element per variable as the verifier's challenges.
#[cfg(not(hax))]
fn random_challenges<R: Rng + ?Sized>(num_vars: usize, rng: &mut R) -> Vec<u64> {
    (0..num_vars).map(|_| sample_field(rng)).collect()
}

/// [`simulate_sumcheck`] with challenges drawn at random from `rng`.
#[cfg(not(hax))]
pub fn simulate_sumcheck_random<R: Rng + ?Sized>(
    evals: Vec<u64>,
    num_vars: usize,
    rng: &mut R,
) -> VerifyResult {
    simulate_sumcheck(evals, num_vars, random_challenges(num_vars, rng))
}

/// [`simulate_with_bad_round`] with challenges drawn at random from `rng`.
#[cfg(not(hax))]
pub fn simulate_with_bad_round_random<R: Rng + ?Sized>(
    evals: Vec<u64>,
    num_vars: usize,
    tamper_round: usize,
    bad_msg: RoundMessage,
    rng: &mut R,
) -> VerifyResult {
    simulate_with_bad_round(
        evals,
        num_vars,
        tamper_round,
        bad_msg,
        random_challenges(num_vars, rng),
    )
}

/// [`simulate_with_wrong_sum`] with challenges drawn at random from `rng`.
#[cfg(not(hax))]
pub fn simulate_with_wrong_sum_random<R: Rng + ?Sized>(
    evals: Vec<u64>,
    num_vars: usize,
    delta: u64,
    rng: &mut R,
) -> VerifyResult {
    simulate_with_wrong_sum(evals, num_vars, delta, random_challenges(num_vars, rng))
}
