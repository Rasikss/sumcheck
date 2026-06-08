// Unit tests for MLPoly methods (fix_variable, round_poly, evaluate).

use sumcheck::field::{P, field_add, field_mul, field_sub};
use sumcheck::poly::MLPoly;

#[test]
fn evaluate_at_boolean_corners_returns_table_entry() {
    let evals = vec![10u64, 20, 30, 40, 50, 60, 70, 80];
    let poly = MLPoly::new(evals.clone(), 3);
    for i in 0..8usize {
        let b1 = ((i >> 2) & 1) as u64;
        let b2 = ((i >> 1) & 1) as u64;
        let b3 = (i & 1) as u64;
        assert_eq!(
            poly.evaluate(&[b1, b2, b3]),
            evals[i],
            "({b1},{b2},{b3}) disagrees with eval[{i}]"
        );
    }
}

#[test]
fn evaluate_is_correct_multilinear_extension() {
    let poly = MLPoly::new(vec![1, 2, 3, 5], 2);
    assert_eq!(poly.evaluate(&[2, 3]), 14);
    assert_eq!(poly.evaluate(&[5, 7]), 53);
    assert_eq!(poly.evaluate(&[0, 0]), 1);
}

#[test]
fn evaluate_constant_polynomial() {
    let poly = MLPoly::new(vec![7, 7, 7, 7], 2);
    assert_eq!(poly.evaluate(&[0, 0]), 7);
    assert_eq!(poly.evaluate(&[1, 1]), 7);
    assert_eq!(poly.evaluate(&[42, 99]), 7);
    assert_eq!(poly.evaluate(&[P - 1, P - 1]), 7);
}

// ---------------------------------------------------------------------------
// fix_variable
// ---------------------------------------------------------------------------

#[test]
fn fix_variable_zero_gives_first_half() {
    let evals = vec![1u64, 2, 3, 4, 5, 6, 7, 8];
    let poly = MLPoly::new(evals, 3);
    let fixed = poly.fix_variable(0);
    assert_eq!(fixed.num_vars, 2);
    assert_eq!(fixed.evals, vec![1, 2, 3, 4]);
}

#[test]
fn fix_variable_one_gives_second_half() {
    let evals = vec![1u64, 2, 3, 4, 5, 6, 7, 8];
    let poly = MLPoly::new(evals, 3);
    let fixed = poly.fix_variable(1);
    assert_eq!(fixed.num_vars, 2);
    assert_eq!(fixed.evals, vec![5, 6, 7, 8]);
}

#[test]
fn fix_variable_blends_halves_linearly() {
    let evals = vec![10u64, 20, 30, 40];
    let poly = MLPoly::new(evals.clone(), 2);
    let r = 5u64;
    let fixed = poly.fix_variable(r);

    let one_minus_r = field_sub(1, r);
    for i in 0..2 {
        let expected = field_add(field_mul(evals[i], one_minus_r), field_mul(evals[i + 2], r));
        assert_eq!(fixed.evals[i], expected, "mismatch at i={i}");
    }
}

#[test]
fn fix_variable_consistent_with_evaluate() {
    let evals = vec![3u64, 1, 4, 1, 5, 9, 2, 6];
    let poly = MLPoly::new(evals, 3);

    for &r in &[0u64, 1, 2, 17, P - 1] {
        let fixed = poly.fix_variable(r);
        for b2 in 0..=1u64 {
            for b3 in 0..=1u64 {
                assert_eq!(
                    poly.evaluate(&[r, b2, b3]),
                    fixed.evaluate(&[b2, b3]),
                    "fix_variable disagrees with evaluate at r={r}, (b2,b3)=({b2},{b3})"
                );
            }
        }
    }
}

#[test]
fn fix_variable_repeated_equals_full_evaluate() {
    let evals = vec![1u64, 2, 3, 4, 5, 6, 7, 8];
    let poly = MLPoly::new(evals, 3);

    let point = [7u64, 11, 13];
    let direct = poly.evaluate(&point);

    let mut p = MLPoly::new(poly.evals.clone(), poly.num_vars);
    for &r in &point {
        p = p.fix_variable(r);
    }
    assert_eq!(p.evals.len(), 1);
    assert_eq!(p.evals[0], direct);
}
