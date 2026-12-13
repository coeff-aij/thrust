# Optional `-> T` on `ghost!` (change A)

Base: origin/develop 5820bfb4. Branch ghost-optional-type.

## Goal

`ghost!(|words: &Vec<Word>| *words)` with the value type left to inference: the type fixed by the
place the `Ghost<T>` is used (a lemma's `Ghost<Seq<USize>>` parameter, a `let` with a type), as Creusot's
`snapshot!` and Verus's proof-mode arguments leave it. Today `-> T` is required
(`thrust-macros/src/ghost.rs`, `expand_ghost`). Written, it stays valid and checked as now.
Change B (context-carrying `use_lemma!`) is not part of this change; it waits for #558.

## Approach

The formula function of `ghost!` has the value as parameter 0, typed `T` (lowered to its model), and
the body `log_eq_args(&value, &(body)).log_eq()`. A generic value type cannot be inferred from that body:
inside the function the parameter is rigid and `LogEq` is not provable for it.

Reuse the mechanism of closure locals (`|f: _|`): a type parameter the formula leaves open, instantiated
at the reference by a placeholder that meets its bound, replaced by the analyzer.

1. `thrust-macros`: with no `-> T`, `lift` declares a type parameter `__ThrustGhostValue` for the value
   (`lift_inner` gets the hole beside the closure-local ones), bound `GhostValueHole`; the reference
   instantiates it with `thrust_models::GhostValuePlaceholder`; the marker is
   `__ghost_marker::<_, _>(..)`, so rustc infers the marker's `T` from the use of the `Ghost<T>`.
2. `std.rs`: marker trait `GhostValueHole`, struct `GhostValuePlaceholder`, and
   `impl<T: GhostValueHole, U: ?Sized> LogEq<U> for T`, so the unchanged body `log_eq_args(..).log_eq()`
   type-checks for the hole (`LogEq` is a `#[marker]` trait: impls may overlap).
3. Analyzer: `formula_marker_call` replaces the hole in the formula's generic arguments with
   `<T as Model>::Ty`, `T` being the marker's own second generic argument (rustc's inference), exactly
   the type `-> T` lowers to. All consumers of a ghost marker go through that function, so the value sort
   is the one the written form has.
4. README: ghost section says the type may be omitted and when it cannot be inferred (rustc's
   "type annotations needed" at the `ghost!`).

## Rejected alternatives

- Infer from the body inside the formula function (`T` fixed by `log_eq_args`): rigid parameter, does not type-check.
- A new relation function the analyzer recognizes (`ghost_term_is`): a second translation path for equality
  instead of an impl in std.rs.
- A per-arity trait linking the marker's `T` to the formula's first parameter: changes the marker's signature
  and needs impls per arity.
- Taking the type from the live variable or the lemma signature in the macro: the macro sees neither.

## Acceptance

1. Existing emissions byte-identical (THRUST_SOLVER=true stub: all rustc_coroutine roots and tests/ui/pass
   creusot, paper, traits, via thrust-research scripts/emission_diff.py).
2. ui pass/fail twin pair, the omitted type concrete and generic (`F`, `Self`), showing the value sort
   comes from the marker's generic arguments (the fail twin is refuted, the pass twin verified).
3. compile-fail test where the type cannot be inferred, with rustc's message at the `ghost!`.
4. `cargo fmt --check`, `cargo clippy -D warnings`, `THRUST_UI_SKIP_COAR=1 cargo test`.
5. No change to existing `ghost!` lines in the case study; no new `assume!`/trusted.

## Risks

- The hole reaches an analyzer path that reads the marker's formula signature without `formula_marker_call`
  (liveness `ghost_term_reads`, lemma checks): grep every consumer; the generic parameter must never be
  read unresolved.
- The blanket `LogEq` impl changes method resolution of `log_eq_args` somewhere: caught by the emission diff.
- A hole whose bound the analyzer instantiates with real types may be checked (as closure locals are in
  `check_closure_local_bounds`): the bound is on the hole only; confirm no predicate check runs on it.

## Next step (update at each commit)


Implemented (macro hole, std.rs impl, formula_marker_call). Next: run the new ui tests with one solver container (`cargo test --test ui -- ghost_value_type`), the emission diff, fmt/clippy/test, README, then the PR.
