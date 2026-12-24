//! Code of the case study that is not rustc's: the iterator adapters of rewrites.md R8, the
//! `Model` declarations, specifications of std functions and the lemmas of the drafts.

use crate::thrust_models;

#[path = "../../lib/mod.rs"]
pub mod index_lib;
pub mod iter;
pub mod counts;
pub mod lemmas;
pub mod models;
pub mod std_specs;
pub mod weights;
pub mod selection_weights;

pub use index_lib::USize;

/// `tracing`'s `debug!` and `trace!`, which rustc's code calls; they do nothing, as with logging
/// off, so that the calls stay as rustc has them.
pub mod tracing {
    macro_rules! debug {
        ($($t:tt)*) => {};
    }
    macro_rules! trace {
        ($($t:tt)*) => {};
    }
    pub(crate) use {debug, trace};
}
