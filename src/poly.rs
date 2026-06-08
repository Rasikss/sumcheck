//! Multilinear polynomials, the prover's internal representation of `g`.

use crate::field::{field_add, field_mul, field_sub};

/// A multilinear polynomial over `{0,1}^m`, held as a dense evaluation table.
pub struct MLPoly {
    /// Dense table of `2^num_vars` evaluations on the boolean hypercube.
    pub evals: Vec<u64>,
    /// Number of variables `m`; the table length is `2^m`.
    pub num_vars: usize,
}

impl MLPoly {
    /// Builds a polynomial from its evaluation table and variable count.
    ///
    /// `evals` is expected to have length `2^num_vars`.
    pub fn new(evals: Vec<u64>, num_vars: usize) -> MLPoly {
        MLPoly { evals, num_vars }
    }

    /// Fixes the leading variable to `r`, returning a polynomial on the remaining `num_vars - 1` variables.
    /// halves from `2^k` to `2^{k-1}`.
    #[cfg_attr(hax, hax_lib::opaque)]
    pub fn fix_variable(&self, r: u64) -> MLPoly {
        let half = self.evals.len() / 2;
        let one_minus_r = field_sub(1, r);
        let mut new_evals: Vec<u64> = Vec::new();
        let mut i = 0usize;
        while i < half {
            let e0 = self.evals[i];
            let e1 = self.evals[i + half];
            let v = field_add(field_mul(e0, one_minus_r), field_mul(e1, r));
            new_evals.push(v);
            i += 1;
        }
        MLPoly::new(new_evals, self.num_vars - 1)
    }

    /// Computes the round polynomial for the leading variable, sampled at the points `0, 1, …, degree`.
    #[cfg_attr(hax, hax_lib::opaque)]
    pub(crate) fn round_poly(&self, degree: usize) -> Vec<u64> {
        let half = self.evals.len() / 2;
        let num_points = degree + 1;
        let mut sums: Vec<u64> = Vec::new();
        let mut k = 0usize;
        while k < num_points {
            let kf = k as u64;
            let one_minus_kf = field_sub(1, kf);
            let mut s = 0u64;
            let mut i = 0usize;
            while i < half {
                let v = field_add(
                    field_mul(self.evals[i], one_minus_kf),
                    field_mul(self.evals[i + half], kf),
                );
                s = field_add(s, v);
                i += 1;
            }
            sums.push(s);
            k += 1;
        }
        sums
    }

    /// Evaluates the polynomial at a full point by fixing each variable in turn.
    #[cfg_attr(hax, hax_lib::opaque)]
    pub fn evaluate(&self, point: &[u64]) -> u64 {
        let mut poly = MLPoly::new(self.evals.clone(), self.num_vars);
        let mut j = 0;
        while j < point.len() {
            poly = poly.fix_variable(point[j]);
            j += 1;
        }
        poly.evals[0]
    }
}
