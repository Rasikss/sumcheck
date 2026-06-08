//! A multilinear **sum-check protocol** in Rust, written for extraction to F\*.
//!
//! # Module map
//!
//! - [`field`] — arithmetic in `F_{2^61-1}` (add, sub, mul, interpolation, sampling).
//! - [`poly`] — [`MLPoly`](poly::MLPoly), a multilinear polynomial held as a dense evaluation table; the prover-internal machinery.
//! - [`prover`] — the [`Prover`](prover::Prover) and the [`RoundMessage`](prover::RoundMessage) it sends each round.
//! - [`verifier`] — the [`Verifier`](verifier::Verifier): two arithmetic checks and a canonicality guard per round, plus one final comparison.
//! - [`protocol`] — the pure [`run_verifier`](protocol::run_verifier) loop and `simulate_*` wrappers that drive an honest or cheating prover against it.
//!
//!
//! # Relationship to the F\* proof
//!
//! The Rust source is also the input to a formal proof. Items carry
//! `#[cfg_attr(hax, …)]` attributes that are inert during a normal build but are
//! read by the [hax](https://github.com/hacspec/hax) toolchain when the crate is
//! extracted to F\*.

pub mod field;
pub mod poly;
pub mod protocol;
pub mod prover;
pub mod verifier;
