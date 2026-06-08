// Unit tests for Verifier::check_round and Verifier::check_final.

use sumcheck::field::P;
use sumcheck::prover::RoundMessage;
use sumcheck::verifier::{Verifier, VerifyResult};

fn is_ok(r: VerifyResult) -> bool {
    matches!(r, VerifyResult::Ok)
}
fn is_err(r: VerifyResult) -> bool {
    matches!(r, VerifyResult::Err)
}

// ===========================================================================
// check_round — accept path
// ===========================================================================

#[test]
fn check_round_accepts_honest_message() {
    // s(X) = 1 + 2X.  s(0)=1, s(1)=3 (sum=4).
    let verifier = Verifier::new(2, 4, 1);
    let msg = RoundMessage { evals: vec![1, 3] };
    assert!(matches!(verifier.check_round(&msg, 4, 2), Ok(_)));
}

#[test]
fn check_round_returns_correct_new_claim() {
    // s(X) = 1 + 2X.  At r = 7, s(7) = 15.
    let verifier = Verifier::new(2, 4, 1);
    let msg = RoundMessage { evals: vec![1, 3] };
    match verifier.check_round(&msg, 4, 7) {
        Ok(new_claim) => assert_eq!(new_claim, 15),
        Err(_) => panic!("check_round should have accepted"),
    }
}

#[test]
fn check_round_accepts_at_edge_challenges() {
    // s(X) = 1 + 2X.  s(0) = 1, s(1) = 3, s(P-1) = 1 + 2(P-1) ≡ -1 ≡ P-1.
    let verifier = Verifier::new(2, 4, 1);
    let msg = RoundMessage { evals: vec![1, 3] };

    match verifier.check_round(&msg, 4, 0) {
        Ok(v) => assert_eq!(v, 1),
        _ => panic!(),
    }
    match verifier.check_round(&msg, 4, 1) {
        Ok(v) => assert_eq!(v, 3),
        _ => panic!(),
    }
    match verifier.check_round(&msg, 4, P - 1) {
        Ok(v) => assert_eq!(v, P - 1),
        _ => panic!(),
    }
}

#[test]
fn check_round_accepts_distinct_polynomial_that_still_passes() {
    // The Schwartz-Zippel case from per_round_soundness_deterministic
    //
    // Honest:  evals = [1, 3]  (slope 2, intercept 1, sum 4)
    // Cheater: evals = [0, 4]  (slope 4, intercept 0, sum 4)
    let verifier = Verifier::new(2, 4, 1);
    let cheater = RoundMessage { evals: vec![0, 4] };
    assert!(matches!(verifier.check_round(&cheater, 4, 2), Ok(_)));
}

// ===========================================================================
// check_round — rejection paths
// ===========================================================================

// ---- length rejection ----

#[test]
fn check_round_rejects_too_few_evals() {
    let verifier = Verifier::new(2, 4, 1);
    let msg = RoundMessage { evals: vec![1] };
    assert!(matches!(verifier.check_round(&msg, 4, 2), Err(_)));
}

#[test]
fn check_round_rejects_too_many_evals() {
    let verifier = Verifier::new(2, 4, 1);
    let msg = RoundMessage {
        evals: vec![1, 3, 5],
    };
    assert!(matches!(verifier.check_round(&msg, 4, 2), Err(_)));
}

#[test]
fn check_round_rejects_empty_evals() {
    let verifier = Verifier::new(2, 4, 1);
    let msg = RoundMessage { evals: vec![] };
    assert!(matches!(verifier.check_round(&msg, 4, 2), Err(_)));
}

// ---- sum-check rejection ----

#[test]
fn check_round_rejects_wrong_sum() {
    // sum=5 but current_claim=4
    let verifier = Verifier::new(2, 4, 1);
    let msg = RoundMessage { evals: vec![2, 3] };
    assert!(matches!(verifier.check_round(&msg, 4, 2), Err(_)));
}

#[test]
fn check_round_rejects_sum_off_by_one() {
    let verifier = Verifier::new(2, 4, 1);
    let msg = RoundMessage { evals: vec![1, 2] }; // sum=3, claim=4
    assert!(matches!(verifier.check_round(&msg, 4, 2), Err(_)));
}

// ===========================================================================
// check_final
// ===========================================================================

#[test]
fn check_final_accepts_equal_values() {
    let verifier = Verifier::new(1, 1, 1);
    assert!(is_ok(verifier.check_final(42, 42)));
}

#[test]
fn check_final_rejects_unequal_values() {
    let verifier = Verifier::new(1, 1, 1);
    assert!(is_err(verifier.check_final(42, 43)));
}

#[test]
fn check_final_accepts_zero_equals_zero() {
    let verifier = Verifier::new(1, 0, 1);
    assert!(is_ok(verifier.check_final(0, 0)));
}

#[test]
fn check_final_accepts_large_values() {
    let verifier = Verifier::new(1, 0, 1);
    assert!(is_ok(verifier.check_final(P - 1, P - 1)));
}
