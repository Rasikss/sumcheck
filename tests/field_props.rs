// Property-based tests for the field arithmetic
//
//   Section 1: ring axioms
//   Section 2: field axioms
//   Section 3: subtraction & negation
//   Section 4: implementation-level

use proptest::prelude::*;

use sumcheck::field::{P, field_add, field_mul, field_sub};

// ---------------------------------------------------------------------------
// Strategy helpers
// ---------------------------------------------------------------------------

fn field_elem() -> impl Strategy<Value = u64> {
    0u64..P
}
fn nonzero_field_elem() -> impl Strategy<Value = u64> {
    1u64..P
}

// ===========================================================================
// SECTION 1 — RING AXIOMS
// ===========================================================================

// ---- Closure ----

proptest! {
    #[test]
    fn prop_add_closed(a in field_elem(), b in field_elem()) {
        prop_assert!(field_add(a, b) < P);
    }

    #[test]
    fn prop_sub_closed(a in field_elem(), b in field_elem()) {
        prop_assert!(field_sub(a, b) < P);
    }

    #[test]
    fn prop_mul_closed(a in field_elem(), b in field_elem()) {
        prop_assert!(field_mul(a, b) < P);
    }
}

// ---- Commutativity ----

proptest! {
    #[test]
    fn prop_add_commutative(a in field_elem(), b in field_elem()) {
        prop_assert_eq!(field_add(a, b), field_add(b, a));
    }

    #[test]
    fn prop_mul_commutative(a in field_elem(), b in field_elem()) {
        prop_assert_eq!(field_mul(a, b), field_mul(b, a));
    }
}

// ---- Associativity ----

proptest! {
    #[test]
    fn prop_add_associative(a in field_elem(), b in field_elem(), c in field_elem()) {
        prop_assert_eq!(field_add(field_add(a, b), c), field_add(a, field_add(b, c)));
    }

    #[test]
    fn prop_mul_associative(a in field_elem(), b in field_elem(), c in field_elem()) {
        prop_assert_eq!(field_mul(field_mul(a, b), c), field_mul(a, field_mul(b, c)));
    }
}

// ---- Identities & absorbing zero ----

proptest! {
    #[test]
    fn prop_add_identity(a in field_elem()) {
        prop_assert_eq!(field_add(a, 0), a);
        prop_assert_eq!(field_add(0, a), a);
    }

    #[test]
    fn prop_mul_identity(a in field_elem()) {
        prop_assert_eq!(field_mul(a, 1), a);
        prop_assert_eq!(field_mul(1, a), a);
    }

    #[test]
    fn prop_mul_zero_absorbing(a in field_elem()) {
        prop_assert_eq!(field_mul(a, 0), 0);
        prop_assert_eq!(field_mul(0, a), 0);
    }
}

// ---- Additive inverse ----

proptest! {
    #[test]
    fn prop_additive_inverse(a in field_elem()) {
        let neg_a = if a == 0 { 0 } else { P - a };
        prop_assert_eq!(field_add(a, neg_a), 0);
        prop_assert_eq!(field_add(neg_a, a), 0);
    }
}

// ---- Distributivity (both sides) ----

proptest! {
    // a * (b + c) = a*b + a*c
    #[test]
    fn prop_distributive_left(a in field_elem(), b in field_elem(), c in field_elem()) {
        let lhs = field_mul(a, field_add(b, c));
        let rhs = field_add(field_mul(a, b), field_mul(a, c));
        prop_assert_eq!(lhs, rhs);
    }

    // (b + c) * a = b*a + c*a
    #[test]
    fn prop_distributive_right(a in field_elem(), b in field_elem(), c in field_elem()) {
        let lhs = field_mul(field_add(b, c), a);
        let rhs = field_add(field_mul(b, a), field_mul(c, a));
        prop_assert_eq!(lhs, rhs);
    }

    // a * (b - c) = a*b - a*c.
    #[test]
    fn prop_mul_distributes_over_sub(a in field_elem(), b in field_elem(), c in field_elem()) {
        let lhs = field_mul(a, field_sub(b, c));
        let rhs = field_sub(field_mul(a, b), field_mul(a, c));
        prop_assert_eq!(lhs, rhs);
    }
}

// ===========================================================================
// SECTION 2 — FIELD AXIOMS
// ===========================================================================

proptest! {
    // No zero divisors: a*b = 0  =>  a = 0 or b = 0.
    #[test]
    fn prop_no_zero_divisors(a in field_elem(), b in field_elem()) {
        if field_mul(a, b) == 0 {
            prop_assert!(a == 0 || b == 0,
                "field_mul({a}, {b}) = 0 with both nonzero");
        }
    }

    // Left cancellation: a != 0 and a*x = a*y  =>  x = y.
    #[test]
    fn prop_mul_left_cancellation(
        a in nonzero_field_elem(),
        x in field_elem(),
        y in field_elem(),
    ) {
        if field_mul(a, x) == field_mul(a, y) {
            prop_assert_eq!(x, y);
        }
    }

    // Subtraction right-injectivity: a - c = b - c => a = b.
    #[test]
    fn prop_fsub_right_injective(
        a in field_elem(),
        b in field_elem(),
        c in field_elem(),
    ) {
        if field_sub(a, c) == field_sub(b, c) {
            prop_assert_eq!(a, b);
        }
    }
}

// ===========================================================================
// SECTION 3 — SUBTRACTION & NEGATION
// ===========================================================================

proptest! {
    // (a - b) + b = a
    #[test]
    fn prop_sub_then_add(a in field_elem(), b in field_elem()) {
        prop_assert_eq!(field_add(field_sub(a, b), b), a);
    }

    // a - b = a + (-b)
    #[test]
    fn prop_sub_equals_add_neg(a in field_elem(), b in field_elem()) {
        let neg_b = if b == 0 { 0 } else { P - b };
        prop_assert_eq!(field_sub(a, b), field_add(a, neg_b));
    }

    // a - a = 0
    #[test]
    fn prop_sub_self(a in field_elem()) {
        prop_assert_eq!(field_sub(a, a), 0);
    }

    // -(-a) = a
    #[test]
    fn prop_double_negation(a in field_elem()) {
        let neg_a = field_sub(0, a);
        let neg_neg_a = field_sub(0, neg_a);
        prop_assert_eq!(neg_neg_a, a);
    }

    // -(a + b) = (-a) + (-b)
    #[test]
    fn prop_neg_of_sum(a in field_elem(), b in field_elem()) {
        let neg = |x| field_sub(0, x);
        prop_assert_eq!(neg(field_add(a, b)), field_add(neg(a), neg(b)));
    }
}

// ===========================================================================
// SECTION 4 — IMPLEMENTATION-LEVEL
// ===========================================================================

fn field_mul_ref(a: u64, b: u64) -> u64 {
    let wide = (a as u128) * (b as u128);
    let lo = (wide & (P as u128)) as u64;
    let hi = (wide >> 61) as u64;
    let s = lo + hi;
    if s >= P { s - P } else { s }
}

#[test]
fn mul_correctness_fixed_corner_cases() {
    let cases = [
        0u64,
        1,
        2,
        P - 1,
        P / 2,
        123456789,
        999999999,
        (1 << 30) - 1,
        1 << 30,
        (1 << 31) - 1,
    ];
    for &a in &cases {
        for &b in &cases {
            assert_eq!(
                field_mul(a, b),
                field_mul_ref(a, b),
                "field_mul({a}, {b}) disagrees with u128 reference"
            );
        }
    }
}

proptest! {
    #[test]
    fn prop_mul_matches_u128_reference(a in field_elem(), b in field_elem()) {
        prop_assert_eq!(field_mul(a, b), field_mul_ref(a, b));
    }
}
