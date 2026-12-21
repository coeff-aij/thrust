//! What Thrust's specification macros and attributes are called and how they are written, in one
//! place for `thrust-macros` (which expands them), the driver's loader (which decides where to put
//! `#[thrust_macros::context]`) and `thrust-spec-fmt` (which formats them). A proc-macro crate
//! exports only macros, so none of them could share it with the others before.

pub mod closure_clauses;
pub mod findings;
pub mod formula;
pub mod names;
pub mod regions;
