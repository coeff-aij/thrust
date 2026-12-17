// The names of the attributes that state a function's contract. This file is a module of
// thrust-macros and is included by the driver's loader (`src/context_inject.rs`), so that the
// loader and `context` agree on which attributes of a method are its contract.

/// The attributes written on a function whose expansion `context` redirects to the method's impl.
/// They are found by their last path segment, as `use thrust_macros::requires;` writes them bare.
pub(crate) const CLAUSE_ATTRS: &[&str] = &["requires", "ensures", "_requires_ensures"];
