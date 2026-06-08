// Unit tests for the Prover and RoundMessage types.
//
//   - RoundMessage::sum
//   - Prover::claimed_sum
//   - Prover::round_poly
//   - Prover::oracle_eval

use sumcheck::field::{P, field_add, field_mul, field_sub};
use sumcheck::poly::MLPoly;
use sumcheck::prover::{Prover, RoundMessage};

// ===========================================================================
// RoundMessage
// ===========================================================================

#[test]
fn round_message_sum_is_s0_plus_s1() {
    let msg = RoundMessage { evals: vec![3, 7] };
    assert_eq!(msg.sum(), 10);
}

#[test]
fn round_message_sum_wraps_mod_p() {
    // (P-1) + 2 = P + 1 ≡ 1 (mod P)
    let msg = RoundMessage {
        evals: vec![P - 1, 2],
    };
    assert_eq!(msg.sum(), 1);
}

// ===========================================================================
// Prover::claimed_sum
// ===========================================================================

#[test]
fn claimed_sum_of_zero_polynomial_is_zero() {
    let prover = Prover::new(MLPoly::new(vec![0, 0], 1));
    assert_eq!(prover.claimed_sum(), 0);
}

#[test]
fn claimed_sum_matches_manual_hypercube_sum() {
    let evals = vec![3u64, 1, 4, 1, 5, 9, 2, 6];
    let expected: u64 = evals.iter().fold(0, |acc, &e| field_add(acc, e));
    let prover = Prover::new(MLPoly::new(evals, 3));
    assert_eq!(prover.claimed_sum(), expected);
}

#[test]
fn claimed_sum_uses_field_addition_wraps_mod_p() {
    // Fill 4 entries with P-1 ( = -1).  Sum should be -4 ≡ P-4 (mod P).
    let p_minus_1 = P - 1;
    let prover = Prover::new(MLPoly::new(vec![p_minus_1; 4], 2));
    assert_eq!(prover.claimed_sum(), P - 4);
}

// ===========================================================================
// Prover::round_poly
// ===========================================================================

#[test]
fn round_poly_has_length_degree_plus_one() {
    // For degree d, round_poly produces d+1 evaluations.
    let prover = Prover::new(MLPoly::new(vec![1, 2, 3, 4], 2));
    let msg = prover.round_poly(&[], 1);
    assert_eq!(msg.evals.len(), 2);
}

#[test]
fn round_poly_first_round_s0_s1_are_halfsums() {
    // s_0(0) = sum over first half (X1 = 0),  s_0(1) = sum over second half.
    let evals = vec![1u64, 2, 3, 4, 5, 6, 7, 8];
    let s0_expected: u64 = evals[..4].iter().fold(0, |a, &x| field_add(a, x)); // 10
    let s1_expected: u64 = evals[4..].iter().fold(0, |a, &x| field_add(a, x)); // 26

    let prover = Prover::new(MLPoly::new(evals, 3));
    let msg = prover.round_poly(&[], 1);
    assert_eq!(msg.evals[0], s0_expected);
    assert_eq!(msg.evals[1], s1_expected);
}

#[test]
fn round_poly_round_0_sum_matches_claimed_sum() {
    let evals = vec![3u64, 1, 4, 1, 5, 9, 2, 6];
    let prover = Prover::new(MLPoly::new(evals, 3));
    let msg = prover.round_poly(&[], 1);
    assert_eq!(msg.sum(), prover.claimed_sum());
}

#[test]
fn round_poly_after_challenge_consistent_with_fix_variable() {
    let evals = vec![1u64, 2, 3, 4, 5, 6, 7, 8];
    let prover = Prover::new(MLPoly::new(evals, 3));
    let msg0 = prover.round_poly(&[], 1);
    let r = 7u64;

    let s0_r = field_add(
        field_mul(msg0.evals[0], field_sub(1, r)),
        field_mul(msg0.evals[1], r),
    );

    let msg1 = prover.round_poly(&[r], 1);
    assert_eq!(msg1.sum(), s0_r);
}

// ===========================================================================
// Prover::oracle_eval
// ===========================================================================

#[test]
fn oracle_eval_at_boolean_corner_returns_table_entry() {
    let evals = vec![1u64, 2, 3, 4, 5, 6, 7, 8];
    let prover = Prover::new(MLPoly::new(evals.clone(), 3));
    for i in 0..8usize {
        let b1 = ((i >> 2) & 1) as u64;
        let b2 = ((i >> 1) & 1) as u64;
        let b3 = (i & 1) as u64;
        assert_eq!(prover.oracle_eval(&vec![b1, b2, b3]), evals[i]);
    }
}

#[test]
fn oracle_eval_matches_direct_mlpoly_evaluate() {
    let evals = vec![3u64, 1, 4, 1, 5, 9, 2, 6];
    let direct = MLPoly::new(evals.clone(), 3);
    let prover = Prover::new(MLPoly::new(evals, 3));

    let point = vec![7u64, 11, 13];
    assert_eq!(prover.oracle_eval(&point), direct.evaluate(&point));
}
