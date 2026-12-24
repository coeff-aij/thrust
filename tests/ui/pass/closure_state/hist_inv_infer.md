# Inferring `hist_inv!` of a closure's by-value captures

An `FnMut` closure's `hist_inv!` relation is derived from its captures, and says nothing of a
capture taken by value, which the closure may replace. A `closure!` can state that part in a
`hist_inv` clause (`closure_hist_inv_clause*.rs`); without one, Thrust infers it as an unknown
over the by-value captures at two states, reflexive and transitive by clauses and implied by each
call's postcondition. The tests here are the clause tests without the clause, and the steps
toward std's `filter`, whose `Filter::next` calls `find(&mut self.predicate)`. Each fail twin
(`../../fail/closure_state/hist_inv_infer_*.rs`) makes a claim no closure contract implies.

| file | what it needs | state |
| --- | --- | --- |
| `hist_inv_infer_counter.rs` | a counter owned by the closure, never decreasing | verifies |
| `hist_inv_infer_owned_closure.rs` | a closure owning an `F: FnMut`, related through `F`'s `hist_inv!` (the unknown depends on that universal predicate) | verifies |
| `hist_inv_infer_generic_owner.rs`, `hist_inv_infer_generic_owner_generic_caller.rs`, `hist_inv_infer_generic_owner_same_name_caller.rs` | `hist_inv_infer_counter.rs`'s closure written in a generic function, called at a concrete type argument, at a caller's type parameter, and at a caller's parameter of the same name with a capture of it: the unknown at those arguments is defined by the closure's body analyzed there | verifies |
| `hist_inv_infer_mut_ref_closure.rs` | `&mut F` passed as an `FnMut` by value, its states read back as `f`'s | ignored, with its fail twin: the frontend panics (`src/analyze/annot_fn.rs`, precondition of a non-closure parameter) |
| `hist_inv_infer_find.rs` | std's `find` through `try_fold`, `check` without its clause | verifies (fptprove `7d11252b2` on) |
