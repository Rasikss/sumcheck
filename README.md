# sumcheck

A multilinear **sum-check protocol** implemented in Rust and extracted to
[F\*](https://www.fstar-lang.org/) via the [hax](https://github.com/hacspec/hax)
toolchain, so that the same source code that compiles and runs is also the
subject of a machine-checked soundness proof.

## Project layout

```
src/
  lib.rs        crate root and overview docs
  field.rs      arithmetic in F_{2^61-1}
  poly.rs       MLPoly: multilinear polynomials as dense evaluation tables
  prover.rs     Prover and the RoundMessage it sends each round
  verifier.rs   Verifier: per-round checks plus the final comparison
  protocol.rs   run_verifier loop and the simulate_* drivers
tests/
  field_props.rs    property-based tests of the field axioms
  poly_tests.rs     unit tests for MLPoly
  prover_tests.rs   unit tests for the prover
  verifier_tests.rs unit tests for the verifier
  protocol_tests.rs end-to-end completeness and soundness
```

Alongside the Rust crate, the repository also carries the F\* extraction and the soundness proof.

## Building and testing

```bash
cargo build        # compile the library
cargo test         # run the unit, property, and integration tests
```

## Environment

Developed and verified with the toolchain below. hax and F\* track git revisions
rather than stable releases.

| Component            | Version                                             |
| -------------------- | --------------------------------------------------- |
| Rust (rustc / cargo) | `1.94.0`                                            |
| hax                  | commit `492a34e33c8744b9672eb3cf1c982ac40469f7d4`   |
| F\*                  | `2025.10.06~dev`                                    |
| Z3                   | `4.8.5`                                             |
| jq                   | `1.8.1`                                             |

The crate builds and tests on the active **stable** toolchain (`1.94.0`).
hax's extraction runs on a pinned nightly (`nightly-2025-11-08`).

## Documentation

API documentation is written as in-source doc comments. Generate and open the HTML locally with:

```bash
cargo doc --no-deps --open
```
