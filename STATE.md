# State of PR #527 (type-invariants-every-mode), checkpoint 2026-12-11 21:40 JST

Remove STATE.md and plan.md from the branch before the PR leaves draft.

## Task (coordinator, 4th message)

1. State the checked facts of enum payloads by one defined predicate per enum type instance
   (`inv_E(v)`, as Creusot `inv` / Verus `has_type`), at every site this PR adds facts.
2. Re-measure query sizes (case study pass side; univariant, univariant_biased, layout) and
   re-solve the univariant goals against develop on the same build (coar:latest).
3. A goal still unanswered that develop answers: hand the with/without pair to fptprove
   thrust-benchmarks `unsolved/<name>_2026-12-11/` (procedure: ~/.claude/procedures/thrust-pcsat.md,
   thrust-research docs/working-with-fptprove.md); note in the PR; do not hold the PR.
4. Push, CI, update PR body (`gh api -X PATCH repos/coeff-aij/thrust/pulls/527 -F body=@file`),
   report via SendMessage to main. Do not merge. No claude-review.yml runs (API credit used up);
   the main session runs a local substitute audit.

## Done (local commits, 6 unpushed before this WIP commit; remote head 72b236c2)

- a4a64d2f: `inv_E` predicates. rty.rs `enum_payload_facts` -> `invariant_pred` (symbol
  `inv_<datatype><scope>` at the instance sorts; scope "" / `_in_elem` / `_without_elems` /
  `_elems_only`; none for Param/Forall sorts) and `invariant_facts` (defines once via
  `EnumDefProvider::define_invariant`, only when no unsupported enum was met). Checked use only.
  EnumDefs keeps `invariants` + `pending_invariants`; `Analyzer::define_invariants` flushes them
  in `solve()` via `System::push_type_invariant`. smtlib2 writer emits type invariants right after
  the datatypes (before forall preds / opaque decls, whose `:law` may call them);
  components::reached_definitions follows `result_facts`. Unit test
  `a_part_defines_a_type_invariant_an_opaque_law_calls_before_the_law`. README passage after the
  Verus/Creusot/Prusti sentence of THRUST_INT_RANGE.
- ae830ead: merged origin/develop 82421587 (clean).
- bdb0fd4e: body `simplify()` (Spacer answered unknown on a goal headed by `(and true ...)`).
- 05800e20: tests/ui/fail/logic_fn_seq_elem_facts_from_args.rs asks `>= 1` (a quantified Layout
  now has `>= 0`; the twin failed already at 72b236c2, not in the old CoAR subset).
- bb41d78f + fb312fe9: tried assumed facts via `inv_E` too; reverted: Z3 Spacer answers unknown on
  a selector in a clause body (7 ui tests; selector atom alone reproduces, tester alone does not).
  Assumed facts keep `exists f. discr(v)=d => v=C(f) && facts(f)`; doc of enum_payload_facts says why.

## Test results

- fmt, clippy clean at fb312fe9. Skip-COAR `cargo test` all pass at 05800e20 (666 ui ok);
  fb312fe9 differs only by a doc comment.
- CoAR ui on coar:latest = coar:d37820462 (fptprove d37820462, newer than the cc212e2e7 the
  coordinator named): subset (quantifier|unsigned_soundness|int_range|opaque_logic|lemma_forall|
  law|hist_inv|seq_elem|payload|logic_fn) 250 ok, 1 failed (the twin above, fixed, pair re-run ok).
  Full default ui at 05800e20: 1888 ok, 0 failed when stopped (incomplete); at fb312fe9: 1837 ok,
  0 failed when stopped (incomplete). Next: rerun full CoAR ui to completion.

## Query sizes (case study pass side, THRUST_SPLIT=1; develop 82421587 vs bdb0fd4e = fb312fe9 facts)

| | develop | 72b236c2 (selectors) | inv_E (bdb0fd4e) |
|---|---|---|---|
| total | 405 MB / 4521 parts | 1443 MB (vs 394 dev then) | 777 MB / 4546 parts |
| univariant | 12 MB / 94 | 307 MB | 90 MB / 108 |
| univariant_biased | 44 MB / 300 | 289 MB | 104 MB / 301 |
| layout | 215 MB / 750 | 662 MB | 413 MB / 757 |

Emission diff: status-changed 0, errors-changed 0. Remaining growth in univariant goal parts is
the assumed existential payload facts (part for layout.rs:863:5: 16,747 `datatype_discr` vs 60 on
develop, 290 `inv_` calls); S3 (selector form for assumptions) is blocked by Spacer (above).

univariant goal parts (by `; goal:` comment), develop part -> candidate parts, sizes:
818:37 66 (0.24 MB) -> 66 (1.07 MB); 819:38 67,68 (0.38) -> 67,68 (1.84);
822:42 69-72 (0.44-0.50) -> 18 parts (~2.6 MB, e.g. 74,75,78,84); 825:41 73 (0.56) -> 87 (2.96);
829:45 74 (0.73) -> 88 (3.57); 831:29 75,76 (0.91) -> 89,90 (4.42); 863:5 77-79 (1.28) -> 91-93 (8.5).

## Next steps

1. Rebuild release binaries (target/ survives; /tmp does not): develop worktree
   ~/Remotes/thrust/.claude/worktrees/ti-dev (detached 82421587) and this worktree.
2. Re-emit univariant (and the case study pass side if sizes need refreshing) with
   thrust-research `scripts/emission_diff.py` (CASE_TIMEOUT_SECS raised for layout /
   univariant_biased; a copy is in the artifacts dir), `--env THRUST_SPLIT=1`, tests tree with
   tests/ui/pass/rustc_coroutine copied and tests/rustc_coroutine symlinked.
3. Solve the goal parts above on coar:latest both sides, 60 s then 300 s for those without answer,
   ≤4 containers (`solve2.sh` in the artifacts dir; env T, IMG). Map parts by `; goal:` lines.
4. Hand any goal develop answers but the candidate does not to fptprove thrust-benchmarks
   (step 3 of the task). 5. Full CoAR ui run. 6. Remove STATE.md/plan.md, push, CI, PR body,
   report. Clean up: worktree ti-dev after the comparison.
