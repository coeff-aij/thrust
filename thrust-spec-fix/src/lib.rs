//! Applies the machine-applicable suggestions of the `thrust::` spec-style lints
//! (`negated_implication` and `noncanonical_bounds`) to the sources of a crate.
//!
//! The crate is compiled with `--error-format=json` and the two lints on, `scripts/answer-sat.sh`
//! standing in for the solver (it answers `sat` to every query, so no verdict comes out of it).
//! The suggestions are applied in rounds until a compilation brings none. One is taken only if
//! its span is in a real file under a source directory and is not from a macro expansion, so the
//! `std.rs` the driver injects is never edited. The driver also inserts
//! `#[thrust_macros::context]` into the source it compiles, so [`injected`] places an edit by the
//! line and the column of its span, not by its byte offsets.

pub mod edits;
pub mod injected;
pub mod rounds;
