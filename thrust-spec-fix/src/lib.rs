//! Applies the machine-applicable suggestions of the `thrust::` spec-style lints
//! (`negated_implication` and `noncanonical_bounds`) to the sources of a crate.
//!
//! The crate is compiled as `<thrust-rustc> --error-format=json -W thrust::negated_implication
//! -W thrust::noncanonical_bounds <rustc arguments...>` with `scripts/answer-sat.sh` as the
//! solver, which answers `sat` to every query: no solver runs and no verdict comes out of it.
//! The sources are rewritten by the suggestions of those two lints, in rounds until a compilation
//! brings none. A suggestion is taken only if its span is in a real file under a source directory
//! and is not from a macro expansion, so the `std.rs` the driver injects is never edited.
//!
//! The driver inserts `#[thrust_macros::context]` into the source it compiles, so the byte
//! offsets of a diagnostic are those of the inserted text; [`injected`] places the edits by the
//! line and the column of the span instead.

pub mod apply;
pub mod edits;
pub mod injected;
pub mod rounds;
