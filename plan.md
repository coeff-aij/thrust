# Plan: type invariants in every mode, THRUST_INT_RANGE adds bit widths

Base: fork develop 833d99ef (#519 merged). Branch `type-invariants-every-mode`,
worktree `~/Remotes/thrust/.claude/worktrees/type-invariants`.

## Decision being implemented (user, 2026-12-11)

The invariants of a type hold in every mode: `0 <=` of an unsigned integer, a `char`'s code
point, an array's length. They are assumed of values, of enum payloads and of quantifier
binders alike. `THRUST_INT_RANGE` only chooses whether bit widths (upper bounds, signed lower
bounds, `all`'s overflow checks) are modelled. No mode that ignores invariants.

## Relation to #517, #519, #521

- #517 (merged into develop through #519): a binder gets `rty::int_range_type_formula` of its
  type, the facts a binding has.
- #519 (develop): gates that on the mode with `rty::binder_facts_formula`; without the option a
  binder only gets array lengths and `char` code points (`facts_guard(.., ranges=false)` plus
  `char_domain_formula`). This leaves the documented default-mode gap
  (`fail/quantifier_struct_field_trusted.rs` verifies its wrong assert without the env).
- #521 (draft, option (a)): values' enum payloads get their integer facts in every mode (removes
  `FactsCx::{chars_only, states_int_facts}` and the mode gates of `enum_payload_facts`,
  `has_payload_facts`, `has_facts_within`, `int_range_type_facts`, `TypeBuilder`'s enum
  registration), and payload checks use the selector form `is_C(v) => checks(sel_C(v))`
  (Z3 Spacer answers `unknown` on the quantified form). It was based on #517 (c54e4fdc), before
  #519.

This branch = #521's two src commits cherry-picked onto develop (14b7968e, e5fea0ae; the test
commit 3fe616e6 is already on develop as 8abec7d7) + removal of #519's mode gate. #521 is then
superseded (closed, pointing here).

## Change on top of develop

1. Port #521 (payload facts every mode, selector-form checks).
2. `rty::binder_facts_formula`: no mode branch. A binder ranges over `int_range_type_formula` of
   its type, the same facts a binding of the type is assumed to have. `facts_guard`'s `ranges`
   flag goes; `domain_guard` is back to its pre-#519 body (byte-identical).
3. One home per decision. Which facts a type has is decided by `RefinedType::facts`/`FactsCx`
   (value facts) and `int_range`/`int_range_bounds` (the only place that reads the mode for
   widths); `basic_block`'s `IntRange::All` check stays for overflow. After the change the only
   `int_range_mode()` reads are `int_range` (widths) and `IntRange::All` (overflow checks), plus
   `std.rs`'s `UIntN`/`IntN` model under the option.
4. The binder's error: a variable whose type's facts cannot all be stated (an enum recurring in
   its own payload, or nested past `ENUM_NESTING_LIMIT`, holding facts) is rejected. Today only
   `char`s are checked (`char_domain_formula`), so `forall(|l: List| ..)` over
   `enum List { Nil, Cons(u64, Box<List>) }` silently drops the inner `0 <=` and an assumed
   `forall` can assume false (also under `conversions` on develop). The error now comes from
   `rty::type_fact_checks`, which already names exactly the enums whose facts no finite formula
   states; `char_domain_formula` and its helpers (`char_domain_within`, `enum_char_domain`,
   `holds_char`, `char_seq_elem_var`), used only for that error, are removed. Message:
   "the facts of a variable of type `T` cannot all be stated: ...".
5. Comments that still describe the mode gate (`int_range_type_formula`, `subtyping.rs`'s enum
   arm, `logic_fn_elem_law`'s example) are updated.

## README

`THRUST_INT_RANGE` entry restructured: the option chooses bit widths; a paragraph "in every
mode" states the type invariants of values, payloads and binders, with the prior-work sentence,
the tests, and the unsupported recursive-enum cases (now also for unsigned integers without the
option). The default-mode gap paragraph of #519 is removed. The opaque `:law` sentence: facts
needing an existential (an enum payload's) are left out in every mode. Line 144's example
"(one a quantifier binds without `THRUST_INT_RANGE`)" is replaced by a recursive-enum payload.

## Prior work

- Verus: machine integers and `nat` have a type invariant (`typ_invariant`, `uInv`/`iInv` for
  `u64`/`i64`, `0 <=` for `nat`), assumed of parameters and of every quantified variable
  (`vir/src/sst_to_air.rs` `exp_to_expr`, `BndX::Quant`: `forall` gets it as a premise, `exists`
  as a conjunct), in every mode. Bit widths of machine integers are always modelled; `nat` is
  the analogue of this branch's default mode (non-negative, no width).
- Creusot (3620de437): a machine integer is a Why3 range type (`prelude-generator/int.in.coma`,
  `type t = < range 0 max >`), so every value, field and binder is in range by typing; no mode
  drops it.
- Prusti (prusti-dev main 682edd0677, `prusti-encoder/src/encoders/ty/kinds/primitive.rs`):
  each integer and `char` snapshot domain has a `bounds` axiom `forall s. min <= value(s) <= max`
  (code points for `char`), unconditional, so it holds of quantified snapshots too. The legacy
  encoder had `ENCODE_UNSIGNED_NUM_CONSTRAINT` (non-negativity only, default off) beside
  `CHECK_OVERFLOWS`, i.e. non-negativity separable from widths, as here.

Thrust follows Verus's form (premise / conjunct per binder) and keeps widths optional because
the case study's arithmetic is verified on unbounded integers by default.

## Tests (default mode, CoAR)

- Binder, top level and enum-typed: new `{pass,fail}/quantifier_unsigned_binder.rs` (checked
  `forall(|n: u64| n + 1 > 0)`, `forall(|o: Option<u64>| match o {Some(n) => n + 1 > 0, ..})`;
  fail twin: an assumed `forall` over `u64` / `Option<u64>` must not prove `z == 1`).
- Binder, struct field: `{pass,fail}/quantifier_struct_field_facts.rs`,
  `fail/quantifier_struct_signed_field.rs`, `fail/quantifier_struct_field_exists.rs`,
  `fail/quantifier_struct_field_trusted.rs` back to default mode (revert of 36e6b1c7);
  `{pass,fail}/int_range_quantifier_struct.rs` keep `conversions`.
- Binder against an enum payload: `{pass,fail}/quantifier_payload_witness.rs` (exists).
- Value payload: `fail/unsigned_soundness_enum_payload.rs` (exists; check of a payload entering).
- Recursive enum binder: new `fail/quantifier_recursive_enum_unsigned.rs` (error);
  `fail/quantifier_char_nested.rs` expectation follows the new message.
- Probes (not committed): ghost term / logic fn of a recursive enum with a `u64` payload in the
  default mode (now an error, as under `conversions`); opaque logic fn of an `Option<u64>` result
  (law left out); `THRUST_NO_INJECT_STD`.

## Acceptance criteria

- `cargo fmt --check`, `cargo clippy --all-targets -- -D warnings`,
  `THRUST_UI_SKIP_COAR=1 cargo test` pass.
- CoAR ui tests matching `quantifier`, `unsigned_soundness`, `int_range` pass on `coar:latest`.
- Under `THRUST_INT_RANGE=conversions`: emission identical to #521's except the payload-check
  selector form (no other change under the option) -- checked by the case-study diff: roots run
  under the option change only in payload checks.
- Case-study emission diff against develop: no root changes its errors or exit status; changed
  parts listed; changed parts solved where the machine is free (2 containers, 4 CPUs/16 GB/300 s)
  and parts that lose an answer listed (known: univariant part 72, fptprove thrust-benchmarks
  a9bfda40ac). Constraints are not reshaped for solver speed.
- Wrong programs rejected: the fail twins above, and the recursive-enum binder.

## Risks

- Solver cost (#517's table: 2.8x pass-side query size, univariant part 72 no answer). Accepted
  by the decision; handed to fptprove.
- Usability: a binder, ghost term or logic function of a recursive enum with an unsigned payload
  is now an error without the option too (was accepted, unsound for binders). Watched in the
  case-study emission (exit status).
- An opaque logic function whose result has an enum payload with an unsigned integer keeps no
  `:law` (an existential), as under the option; its definition still carries the facts.

## Rejected alternatives

- Keep #519's gate (option (b)): leaves the default-mode gap the decision closes.
- #517's default-mode form without payload facts: loses payload-witness proofs.
- A separate binder-only facts walk (`facts_guard` with flags): a parallel implementation of
  `RefinedType::facts`.
- A mode without invariants: not wanted (decision).
