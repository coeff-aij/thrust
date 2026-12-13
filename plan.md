# Nested `ghost!` in the arguments of `use_lemma!` under the context rule (change B)

Base: origin/develop 9139ffd8 (#558 crate-level context injection and the optional `-> T` of `ghost!` are in).
Branch use-lemma-ghost-args.

## Goal

`use_lemma!(lemma(ghost!(|v: &Vec<T>| *v), n))` works in a function that names a type parameter or `Self`, with
no `let` rebind: today the tokens of a `use_lemma!` are opaque to both the driver's context rule
(`src/context_inject.rs`, which decides which items get `#[thrust_macros::context]`) and the macro's own context
injection (`ContextInjector`), so a nested `ghost!` neither triggers the attribute nor receives the enclosing
generics, and cannot name `F` or `Self`. A plain use already accepts a nested `ghost!` as an argument expression
(`let __thrust_proof_argN = <arg>;`), also in the quantified form for an argument that names no binder.

## Approach

1. Driver (`src/context_inject.rs`, `Finder::visit_macro`): for `use_lemma!`, parse the body as an expression and
   visit it, so a nested formula macro that names a generic makes the item need the attribute.
2. `thrust-macros/src/context.rs` (`ContextInjector::visit_macro_mut`): a `use_lemma!` whose tokens contain a nested
   `ghost!`/`choose!` is rewritten to `_use_lemma_with_context!(#outer_attr #sig; call)`; any other `use_lemma!`
   is left untouched, so the emission of every existing use does not change.
3. `thrust-macros/src/lemma.rs`: `expand_use_lemma_with_context` parses the context and the call, runs the existing
   `EnclosingContext::inject_into` over the call (it rewrites nested `ghost!` to `_ghost_with_context!`), then expands
   as `expand_use_lemma` does (plain or quantified). `lib.rs` exports the hidden macro.
4. README: the lemma section says an argument may be a `ghost!` term and gives the context rule's trigger.
5. `thrust-spec-fmt`: confirm a nested `ghost!` in `use_lemma!` is kept or formatted idempotently (`--debug-check`).

## Rejected alternatives

- Rewriting every `use_lemma!` into the context form: changes the expansion (and risks the emission) of uses that
  need nothing.
- A closure head `use_lemma!(|w| lemma(*w, n))` or a new `term!` macro: ambiguity of bare binders, a second name for
  `ghost!` (see the change A plan).
- Making the context rule treat the whole function as needing context when it has a `use_lemma!`: attaches `Model`
  bounds to functions that callers may not meet (the reason the rule is selective).

## Acceptance

- A generic function and a method (`Self`) with `use_lemma!(lemma(ghost!(|..| term), ..))` and no `let`/attribute
  verify; a twin with a wrong term is refuted (Unsat).
- A `use_lemma!` with no nested formula macro expands exactly as before (not rewritten; checked by the existing
  lemma ui tests).
- Scoped tests only: `lemma`, `ghost`, `context` ui tests through heavy-run; fmt, clippy; thrust-spec-fmt tests.
- No new `assume!`/trusted; no case-study line is rewritten.

## Risks

- The nested macro is found by name (`ghost`, `choose`) in a token scan, as the rule finds macros by last path
  segment; a renamed import is missed (documented already).
- Nested formula macros two levels deep (`use_lemma!(l(f(ghost!(..))))`): `inject_into` visits all nested macros.
- `thrust-spec-fmt` may lay out the nested closure differently; checked with `--debug-check`.
