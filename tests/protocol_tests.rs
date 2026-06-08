// Integration tests for the sum-check protocol.
//
//   Part 1: Completeness with fixed challenges - honest prover
//   Part 2: Completeness with random challenges
//   Part 3: Soundness with fixed challenges - cheating prover
//   Part 4: Soundness with random challenges
//   Part 5: Direct run_verifier tests

use rand::{SeedableRng, rngs::StdRng};

use sumcheck::field::P;
use sumcheck::poly::MLPoly;
use sumcheck::protocol::{
    run_verifier, simulate_sumcheck, simulate_sumcheck_random, simulate_with_bad_round,
    simulate_with_bad_round_random, simulate_with_wrong_sum, simulate_with_wrong_sum_random,
};
use sumcheck::prover::{Prover, RoundMessage};
use sumcheck::verifier::VerifyResult;

fn is_ok(r: VerifyResult) -> bool {
    matches!(r, VerifyResult::Ok)
}
fn is_err(r: VerifyResult) -> bool {
    matches!(r, VerifyResult::Err)
}

// Reproducible challenges r_k = k + 2.
fn fixed_challenges(num_vars: usize) -> Vec<u64> {
    (0..num_vars).map(|i| (i as u64) + 2).collect()
}

// ===========================================================================
// PART 1 — COMPLETENESS, FIXED CHALLENGES
// ===========================================================================

#[test]
fn honest_m1_identity() {
    // g(b1) = b1, sum = 1.
    assert!(is_ok(simulate_sumcheck(vec![0, 1], 1, fixed_challenges(1))));
}

#[test]
fn honest_m1_all_zeros() {
    assert!(is_ok(simulate_sumcheck(vec![0, 0], 1, fixed_challenges(1))));
}

#[test]
fn honest_m1_constant_nonzero() {
    // g = 5 constant, sum = 10.
    assert!(is_ok(simulate_sumcheck(vec![5, 5], 1, fixed_challenges(1))));
}

#[test]
fn honest_m2_sum_of_vars() {
    // g(b1,b2) = b1 + b2,  sum = 4.
    assert!(is_ok(simulate_sumcheck(
        vec![0, 1, 1, 2],
        2,
        fixed_challenges(2)
    )));
}

#[test]
fn honest_m2_constant() {
    // g = 7 everywhere, sum = 28.
    assert!(is_ok(simulate_sumcheck(
        vec![7, 7, 7, 7],
        2,
        fixed_challenges(2)
    )));
}

#[test]
fn honest_m2_only_corner_nonzero() {
    // g(1,1)=1, rest 0,  sum = 1.
    assert!(is_ok(simulate_sumcheck(
        vec![0, 0, 0, 1],
        2,
        fixed_challenges(2)
    )));
}

#[test]
fn honest_m3_product() {
    // g = b1*b2*b3, only g(1,1,1)=1, sum = 1.
    assert!(is_ok(simulate_sumcheck(
        vec![0, 0, 0, 0, 0, 0, 0, 1],
        3,
        fixed_challenges(3)
    )));
}

#[test]
fn honest_m3_weighted_sum() {
    // g(b1,b2,b3) = b1 + 2*b2 + 4*b3. Sum = 28.
    let evals = vec![0u64, 4, 2, 6, 1, 5, 3, 7];
    assert!(is_ok(simulate_sumcheck(
        evals.clone(),
        3,
        fixed_challenges(3)
    )));

    let prover = Prover::new(MLPoly::new(evals, 3));
    assert_eq!(prover.claimed_sum(), 28);
}

#[test]
fn honest_m4_all_ones() {
    // g = 1 everywhere over {0,1}^4, sum = 16.
    assert!(is_ok(simulate_sumcheck(
        vec![1u64; 16],
        4,
        fixed_challenges(4)
    )));
}

#[test]
fn honest_m4_single_nonzero_at_all_ones() {
    let mut evals = vec![0u64; 16];
    evals[15] = 1;
    assert!(is_ok(simulate_sumcheck(evals, 4, fixed_challenges(4))));
}

// ---- completeness under varied challenge ranges ----

#[test]
fn honest_accepts_under_zero_challenges() {
    assert!(is_ok(simulate_sumcheck(vec![0, 1, 1, 2], 2, vec![0, 0])));
}

#[test]
fn honest_accepts_under_one_challenges() {
    assert!(is_ok(simulate_sumcheck(vec![0, 1, 1, 2], 2, vec![1, 1])));
}

#[test]
fn honest_accepts_under_pminus1_challenges() {
    let rm1 = P - 1;
    assert!(is_ok(simulate_sumcheck(
        vec![0, 1, 1, 2],
        2,
        vec![rm1, rm1]
    )));
}

#[test]
fn honest_accepts_under_mixed_challenges() {
    assert!(is_ok(simulate_sumcheck(
        vec![0u64, 4, 2, 6, 1, 5, 3, 7],
        3,
        vec![0, P - 1, 1]
    )));
}

#[test]
fn honest_accepts_under_large_challenges() {
    assert!(is_ok(simulate_sumcheck(
        vec![0u64, 4, 2, 6, 1, 5, 3, 7],
        3,
        vec![1_234_567_891, 2_345_678_901, 99_999_999_983]
    )));
}

// ===========================================================================
// PART 2 — COMPLETENESS, RANDOM CHALLENGES
// ===========================================================================

#[test]
fn completeness_random_challenges_many_trials() {
    // 100 trials, fixed seed. Honest prover must always accept.
    let mut rng = StdRng::seed_from_u64(0xC0FFEE);
    let num_vars = 4;
    for trial in 0..100u64 {
        let evals: Vec<u64> = (0..(1 << num_vars))
            .map(|i| (i as u64).wrapping_add(trial) % P)
            .collect();
        assert!(
            is_ok(simulate_sumcheck_random(evals, num_vars, &mut rng)),
            "honest prover rejected on trial {trial}"
        );
    }
}

#[test]
fn completeness_random_challenges_larger_m() {
    let mut rng = StdRng::seed_from_u64(0xDECAFBAD);
    for num_vars in [1usize, 2, 3, 4, 5] {
        let evals: Vec<u64> = (0..(1 << num_vars)).map(|i| i as u64).collect();
        assert!(
            is_ok(simulate_sumcheck_random(evals, num_vars, &mut rng)),
            "honest prover rejected at num_vars = {num_vars}"
        );
    }
}

// ===========================================================================
// PART 3 — SOUNDNESS, FIXED CHALLENGES
// ===========================================================================

// ---- wrong claimed sum ----

#[test]
fn soundness_inflated_sum_m1() {
    assert!(is_err(simulate_with_wrong_sum(
        vec![0, 1],
        1,
        1,
        fixed_challenges(1)
    )));
}

#[test]
fn soundness_inflated_sum_m2() {
    assert!(is_err(simulate_with_wrong_sum(
        vec![0, 1, 1, 2],
        2,
        1,
        fixed_challenges(2)
    )));
}

#[test]
fn soundness_inflated_sum_large_delta() {
    assert!(is_err(simulate_with_wrong_sum(
        vec![0, 1, 1, 2],
        2,
        1_000_000,
        fixed_challenges(2)
    )));
}

// ---- wrong round-poly sum (caught by sum check) ----

#[test]
fn soundness_bad_round_sum_round_0() {
    let bad = RoundMessage { evals: vec![2, 3] };
    assert!(is_err(simulate_with_bad_round(
        vec![0, 1, 1, 2],
        2,
        0,
        bad,
        fixed_challenges(2)
    )));
}

#[test]
fn soundness_bad_round_sum_round_1() {
    let bad = RoundMessage { evals: vec![0, 0] };
    assert!(is_err(simulate_with_bad_round(
        vec![0, 1, 1, 2],
        2,
        1,
        bad,
        fixed_challenges(2)
    )));
}

#[test]
fn soundness_bad_round_sum_final_round() {
    // Tamper at the last round, verifier must still catch via the sum check.
    let bad = RoundMessage {
        evals: vec![999, 999],
    };
    assert!(is_err(simulate_with_bad_round(
        vec![0, 1, 1, 2, 1, 2, 2, 3],
        3,
        2,
        bad,
        fixed_challenges(3)
    )));
}

// ---- wrong message length ----

#[test]
fn soundness_too_few_evals() {
    let bad = RoundMessage { evals: vec![1] };
    assert!(is_err(simulate_with_bad_round(
        vec![0, 1, 1, 2],
        2,
        0,
        bad,
        fixed_challenges(2)
    )));
}

#[test]
fn soundness_too_many_evals() {
    let bad = RoundMessage {
        evals: vec![1, 3, 5],
    };
    assert!(is_err(simulate_with_bad_round(
        vec![0, 1, 1, 2],
        2,
        0,
        bad,
        fixed_challenges(2)
    )));
}

#[test]
fn soundness_empty_evals() {
    let bad = RoundMessage { evals: vec![] };
    assert!(is_err(simulate_with_bad_round(
        vec![0, 1, 1, 2],
        2,
        0,
        bad,
        fixed_challenges(2)
    )));
}

// ===========================================================================
// PART 4 — SOUNDNESS, RANDOM CHALLENGES
// ===========================================================================

#[test]
fn soundness_wrong_sum_random_rejects_every_trial() {
    let mut rng = StdRng::seed_from_u64(0xBADCAFE);
    let mut accepted = 0;
    for _ in 0..1_000 {
        let evals = vec![3u64, 1, 4, 1, 5, 9, 2, 6];
        if is_ok(simulate_with_wrong_sum_random(evals, 3, 1, &mut rng)) {
            accepted += 1;
        }
    }
    assert_eq!(accepted, 0, "wrong-sum cheater should always be rejected");
}

#[test]
fn soundness_bad_round_random_rejected_with_overwhelming_probability() {
    let mut rng = StdRng::seed_from_u64(42);
    let bad_msg = RoundMessage {
        evals: vec![11, 25],
    };

    let mut accepted = 0;
    for _ in 0..10_000 {
        let r = simulate_with_bad_round_random(
            vec![1u64, 2, 3, 4, 5, 6, 7, 8],
            3,
            0,
            bad_msg.clone(),
            &mut rng,
        );
        if is_ok(r) {
            accepted += 1;
        }
    }
    assert_eq!(
        accepted, 0,
        "bad-round cheater should be rejected with overwhelming probability"
    );
}

// ===========================================================================
// PART 5 — DIRECT run_verifier TESTS
// ===========================================================================

#[test]
fn run_verifier_accepts_honest_m1() {
    // g(b1) = b1.  H = 1.  s(0)=0, s(1)=1.  r=2 -> claim s(2)=2 = g(2).
    let messages = vec![RoundMessage { evals: vec![0, 1] }];
    assert!(is_ok(run_verifier(1, 1, messages, vec![2], 2)));
}

#[test]
fn run_verifier_accepts_thesis_example() {
    let messages = vec![
        RoundMessage { evals: vec![1, 3] },
        RoundMessage { evals: vec![2, 3] },
    ];
    assert!(is_ok(run_verifier(2, 4, messages, vec![2, 3], 5)));
}

#[test]
fn run_verifier_rejects_wrong_claimed_sum() {
    // Honest first msg, but claimed_sum = 999.  Round 0 sum check fails.
    let messages = vec![RoundMessage { evals: vec![0, 1] }];
    assert!(is_err(run_verifier(1, 999, messages, vec![2], 2)));
}

#[test]
fn run_verifier_rejects_wrong_oracle_value() {
    let messages = vec![
        RoundMessage { evals: vec![1, 3] },
        RoundMessage { evals: vec![2, 3] },
    ];
    // Honest oracle would be 5, here 6.
    assert!(is_err(run_verifier(2, 4, messages, vec![2, 3], 6)));
}

#[test]
fn run_verifier_rejects_tamper_in_first_round() {
    // s(0)+s(1) = 5 but claim = 1.
    let messages = vec![RoundMessage { evals: vec![2, 3] }];
    assert!(is_err(run_verifier(1, 1, messages, vec![2], 5)));
}

#[test]
fn run_verifier_rejects_tamper_in_second_round() {
    let messages = vec![
        RoundMessage { evals: vec![1, 3] }, // honest
        RoundMessage { evals: vec![0, 0] }, // bad
    ];
    assert!(is_err(run_verifier(2, 4, messages, vec![2, 3], 5)));
}

#[test]
fn run_verifier_rejects_subtle_tamper_caught_at_final() {
    let messages = vec![
        RoundMessage { evals: vec![0, 4] },
        RoundMessage { evals: vec![3, 5] },
    ];
    assert!(is_err(run_verifier(2, 4, messages, vec![2, 3], 5)));
}

#[test]
fn run_verifier_accepts_challenge_zero() {
    let messages = vec![RoundMessage { evals: vec![0, 1] }];
    assert!(is_ok(run_verifier(1, 1, messages, vec![0], 0)));
}

#[test]
fn run_verifier_accepts_challenge_one() {
    let messages = vec![RoundMessage { evals: vec![0, 1] }];
    assert!(is_ok(run_verifier(1, 1, messages, vec![1], 1)));
}

#[test]
fn run_verifier_accepts_challenge_pminus1() {
    let r = P - 1;
    let messages = vec![RoundMessage { evals: vec![0, 1] }];
    assert!(is_ok(run_verifier(1, 1, messages, vec![r], r)));
}
