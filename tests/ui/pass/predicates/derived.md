# Derived trait predicates

A `#[thrust_macros::predicate(derived)]` of a trait that an impl leaves out is an unknown of the
query, inferred like a loop invariant: every clause that mentions it is checked as with a written
body, and a solution gives the program's safety whatever relation it picks. It is declared with
no dependency on forall predicates, and a contract Thrust assumes without checking it against a
body (trusted, unselected, an extern specification, an inherited law not checked for its
impl) may not mention it or a predicate depending on it (`src/analyze/derived_pred.rs`). An
analyzed function whose precondition mentions it, entered from unanalyzed code, must accept every
argument there (D59). A generic impl may leave it out only under `THRUST_PER_INSTANCE_GENERICS=1`:
each concrete instance is then an unknown of its own, and the laws over it are checked at every
instance the crate uses. Fail twins and rejected files are in `../../fail/predicates/derived_*.rs`.

| file | what it shows | state |
| --- | --- | --- |
| `derived_map_call.rs` | `Map` over `Range` at a call site with a partial closure, with `Range::produces` left out; `main` assumes it through `Map::invariant` | verifies; the fail twin is refuted |
| `derived_take.rs` | `creusot/take` with `Range::produces` left out; `main` reads the first item of `Take<Range>` through it | verifies; the fail twins `derived_take.rs` (a defect in `Take::produces`) and `derived_take_value.rs` (an item `Range` never yields first) are refuted |
| `derived_try_fold.rs` | `creusot/try_fold` with `Range::produces` left out | verifies; the fail twin is refuted |
| `derived_checked_assumption.rs` | an analyzed function's `ensures` negates `produces`, and `main` assumes it | verifies |
| `derived_law_only_impl.rs` | an impl with no function; the rule is the inherited law | verifies |
| `derived_client_requires.rs`, `derived_call_in_rule_site.rs`, `derived_default_in_rule_site.rs`, `derived_inherent_impl.rs`, `derived_loop_invariant.rs`, `derived_other_trait_args.rs` | a check outside the impl's `ensures` concludes the predicate of an item `next` never yields (a call's precondition, a call inside `next`, a default method, an inherent impl, a loop invariant, another trait instance) | verify: the inferred relation includes the item, and the program does not depend on what the relation is |
| `derived_disjunctive_rule.rs` | `next`'s `ensures` concludes it of one of two states | verifies, likewise |
| `../../fail/predicates/derived_trusted_next.rs`, `derived_trusted_assumption.rs`, `derived_trusted_generic.rs`, `derived_trusted_default.rs`, `derived_refine.rs`, `derived_method_post.rs` | a trusted function's contract mentions it (`next`, a function, generic or a default method, an impl method weaker than the trait's, a method without a trait specification) | rejected |
| `../../fail/predicates/derived_extern_spec.rs` | an extern specification of a foreign function mentions it | rejected |
| `../../fail/predicates/derived_raw_derived.rs` | a trusted contract mentions a raw SMT-LIB2 predicate that names it | rejected: a raw body, which is not read, counts as depending on it |
| `../../fail/predicates/derived_unselected_law.rs` | the inherited law outside `THRUST_VERIFY_ONLY` | rejected |
| `../../fail/predicates/derived_via_trusted.rs`, `derived_via_impl.rs`, `derived_via_indirect.rs`, `derived_via_closure.rs` | a trusted contract behind a verified generic function, through a trait method, a written trait predicate defined through it, a closure's contract | rejected |
| `../../fail/predicates/derived_law_other.rs` | a law of another trait states that `Small` yields nothing | refuted: the predicate depends on no forall predicate |
| `../../fail/predicates/derived_requires_premise.rs`, `derived_requires_negated.rs` | a function whose precondition has it in a premise, negated, entered from a trusted function | refuted: the precondition must accept every argument there (D59) |
| `derived_generic_take.rs` | `derived_take.rs` with `Take<I>`'s `produces` left out too, under `THRUST_PER_INSTANCE_GENERICS=1`: `Take<Range>` has an unknown of its own | verifies; the fail twin `derived_generic_take_value.rs` (an item `Range` never yields first) is refuted |
| `derived_generic_law_instance.rs`, `derived_generic_law_override.rs`, `derived_generic_other_trait_law.rs` | under `THRUST_PER_INSTANCE_GENERICS=1`, a law over it of a generic impl that leaves it out is checked at the instance `main` uses: inherited, written by the impl, of a subtrait | verify where `next` yields only what the law allows; the fail twins, where it yields more, are refuted |
| `../../fail/predicates/derived_generic_impl.rs` | a generic impl leaves it out without `THRUST_PER_INSTANCE_GENERICS=1` | rejected |
| `../../fail/predicates/derived_not_in_trait.rs`, `derived_impl_item.rs` | the attribute on a free function, on an impl's item | rejected |
