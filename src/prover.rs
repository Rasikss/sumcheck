//! The prover and the per-round message it sends to the verifier.

use crate::field::{field_add, lin_eval_2};
use crate::poly::MLPoly;

/// One round's message from prover to verifier.
#[derive(Clone)]
pub struct RoundMessage {
    /// Evaluations of the round polynomial. Two entries for the multilinear case.
    pub evals: Vec<u64>,
}

impl RoundMessage {
    /// Evaluates the round polynomial at the challenge `r`.
    ///
    /// Interpolates the line through `(0, evals[0])` and `(1, evals[1])` at `r`.
    #[cfg_attr(hax, hax_lib::opaque)]
    pub fn eval_at(&self, r: u64) -> u64 {
        lin_eval_2(self.evals[0], self.evals[1], r)
    }

    /// Returns `g_j(0) + g_j(1)`, the value this message claims for the previous round.
    #[cfg_attr(hax, hax_lib::opaque)]
    pub fn sum(&self) -> u64 {
        field_add(self.evals[0], self.evals[1])
    }
}

/// The honest prover: it owns the polynomial `g` and produces round messages.
pub struct Prover {
    poly: MLPoly,
}

impl Prover {
    /// Creates a prover for the given multilinear polynomial.
    pub fn new(poly: MLPoly) -> Prover {
        Prover { poly }
    }

    /// Returns the claimed sum `H = Σ_{x ∈ {0,1}^v} g(x)` over the whole hypercube.
    #[cfg_attr(hax, hax_lib::opaque)]
    pub fn claimed_sum(&self) -> u64 {
        let mut s = 0u64;
        let mut i = 0;
        while i < self.poly.evals.len() {
            s = field_add(s, self.poly.evals[i]);
            i += 1;
        }
        s
    }

    /// Produces the round message for the next variable.
    #[cfg_attr(hax, hax_lib::opaque)]
    pub fn round_poly(&self, challenges: &[u64], degree: usize) -> RoundMessage {
        let mut residual = MLPoly::new(self.poly.evals.clone(), self.poly.num_vars);
        let mut j = 0;
        while j < challenges.len() {
            residual = residual.fix_variable(challenges[j]);
            j += 1;
        }
        let evals = residual.round_poly(degree);
        RoundMessage { evals }
    }

    /// Evaluates `g` at `point`, standing in for the evaluation oracle the verifier queries once at the end of the protocol.
    #[cfg_attr(hax, hax_lib::opaque)]
    pub fn oracle_eval(&self, point: &Vec<u64>) -> u64 {
        self.poly.evaluate(point)
    }
}
