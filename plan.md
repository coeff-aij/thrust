# Library extraction of the case study's counting and sum lemmas: plan

Base: origin/develop 5820bfb4 (includes #512, the sum-family dedupe). Branch `lib-extract`.
Not committed; scratch, deleted when the PR is opened.

## Criteria (provisional, from the lib-criteria memo; the memo is gone, rebuilt from HANDOVER)

1. Client-type-free: no `IndexVec`, `Idx`, `FieldIdx` or case-study type in the statement.
2. Stated for all lengths and indices (no instance bound).
3. At least two uses (user 12/10, D1: the copies in `tests/ui/{pass,fail}/lemma_count_*.rs` and
   `probes/permutation_split.rs` count as a second use for the counting lemmas; pow2 does not).
4. One module per theory. 5. Names `<op>_<property>`. 6. Every lemma proved (no assume!/trusted).
7. Library lines reported in their own column (decisions.md D131 default: counted once, out of the rows).

## Inventory at 5820bfb4

Counting theory, [lemmas.rs](tests/rustc_coroutine/thrust/lemmas.rs) (241 lines; all over `IndexVec<u32, I>` read
through `I::index_logic`, so none qualifies as written):
`occ`, `cnt_lt`, `cnt_ge`, `distinct` (logic/predicate); lemmas `l3`, `absent`, `l4_all`, `l4`, `l0`, `l5`, `l6`,
`permutation_split`, `permutation_split_le`, `distinct_of_injective`, `all_below`, `below_at_least`, `occurs`,
`index_occurs`, `every_index_occurs`.
Uses: `distinct` 29 mentions in the case study (layout.rs etc.); `permutation_split`, `every_index_occurs`,
`distinct_of_injective`, `permutation_split_le`, `occurs`, `l4_all`, `cnt_ge`, `occ` in rustc_abi; the rest are
reached only inside lemmas.rs plus the copies below. Copies in fork tests: `lemma_count_{l3,pigeonhole,distinct,split,generic}`
(pass and fail, over `&[usize]` or `&[I]`) and `probes/permutation_split.rs` (over `Vec<I>`): l3, absent, l4(_all), l0, l5, l6,
`permutation_split`, `distinct_of_injective`, `occ`, `cnt_lt`, `cnt_ge`, `distinct` each have a second use under D1.
`all_below`, `below_at_least`, `index_occurs`, `every_index_occurs`, `permutation_split_le`, `occurs`: one use
(the case study's), so they stay in the case study (lemmas.rs) and call the library.

Weighted theory, [weights.rs](tests/rustc_coroutine/thrust/weights.rs) (203 lines, over `Seq<Int>` and `IndexVec<u32, I>`):
`weight_first` (= the sum of the first k, rustc-free), `weight_at`, `weight_below`, `weight_of`, and lemmas
`weight_l3`, `weight_of_le`, `weight_l0`, `weight_l5`, `weight_all_below`, `weight_at_le` (subset-sum bound),
`weight_at_nonneg`, `weight_at_common_prefix`, `weight_at_le_distinct`, `weight_at_le_repeated`. Client-type-free once the
index sequence is abstracted. Second use: only `weight_first` (layout.rs `sum_first_*`, `weight_seq`,
`probes/weight_sum_of_push.rs`'s `sum_of`) and `weight_at` ( layout.rs/coroutine.rs); the other weighted items have one use
(the case study) and no copy: they would move only as the weighted analogue of a counting lemma that moves
(same theory, one module), which is a criteria judgement for the user (see Open points).

Not candidates: `counts.rs` (`class_cnt`, `acc_*`, `selects*`, filter/map lemmas: over `IndexVec<K,T>`/`Map`/`Filter`
of the case study, one use each), `pow2` x4 in layout.rs (one use, per D1), `weight_seq*` in layout.rs (over the
case study's `Weighted`), `selection_weights.rs`.

## Library design (D2 option A: a library trait)

A trait describing "a sequence of indices" so one definition serves `IndexVec<u32, I>`, `&[usize]`, `Vec<I>`:

```rust
#[thrust_macros::context]
pub trait IndexSeq {            // name to settle; one logic fn is enough
    #[thrust_macros::logic] fn at(self, i: USize) -> USize;   // the index held by entry i
}
```
Library counts/lemmas are `fn occ<S: IndexSeq>(x, s: S, k)`; the case study implements it for `IndexVec<u32, I>` via
`I::index_logic(s[i])`, the ui copies for `&[usize]` (`s[i]`) and `&[I]`. This replaces `I::index_logic(s[k-1])` by
`S::at(s, k-1)`. A trait logic function is applied as a forall function in generic proofs, as `Idx::index_logic` is
today, so the solver burden of the generic proofs is expected unchanged (the instances are the same); to be confirmed by
emission.
Weighted: `weight_at<S: IndexSeq>(ts: Seq<Int>, s, k)` over the same trait.

Layout (new directory outside the case study, usable from any ui test by `#[path]`):
`tests/lib/index_count.rs` (counting theory), `tests/lib/index_weight.rs` (weighted theory), `tests/lib/mod.rs`.
Open: whether the fork has a better home (e.g. a `thrust-lib` crate); check `tests/cargo` conventions before step 2.
Names: existing `l3`, `l4`, `l5`, `l0`, `l6`, `absent` become `<op>_<property>` (e.g. `cnt_lt_succ`, `occ_le_one_of_distinct`,
`cnt_lt_zero`, `cnt_lt_le_bound_of_occ_le_one`, `cnt_lt_add_cnt_ge`, `occ_zero_of_distinct`); renaming is its own step.

## Order of steps (each: build, scoped tests, emission comparison)

1. Counting trait + module in the library with the definitions only (`occ`, `cnt_lt`, `cnt_ge`, `distinct`) and the
   `IndexSeq` impl for `IndexVec<u32, I>` in the case study; lemmas.rs re-exports/uses them. Emission check: layout.rs and
   lemmas.rs stub emissions byte-identical modulo symbol names.
2. Move the lemmas (`l3`..`l6`, `permutation_split`, `distinct_of_injective`) with unchanged bodies; the case-study-only
   ones stay in lemmas.rs.
3. Point the ui copies (`lemma_count_*`, `probes/permutation_split.rs`) at the library: delete their duplicated definitions
   (-~450 lines) keeping each test's client code and its fail twin's mutation. Fail twins must stay refuted.
4. Weighted module: move `weight_first/at/below/of` and the lemmas that call counting ones; weights.rs keeps the
   case-study-only lemmas. Fail twin `--cfg thrust_weights_fail` keeps its meaning.
5. Rename to `<op>_<property>` (separate commit, mechanical, emission differs only in names).
6. Docs: README of the case study, count-annotations (library column), D131 row update, test README tables.

## Acceptance criteria

- No new `assume!`/trusted; no weaker contracts; every goal still emitted (THRUST_REPORT function/part counts equal;
  `layout.rs` 401-part, `counts.rs` 416-part, `weights.rs`, `lemmas.rs` roots unchanged in count).
- Stub-solver emission (THRUST_SOLVER=true) of every rustc_coroutine root and the ui copies equal before/after, modulo
  renamed symbols; any non-name difference is explained or the step is rejected.
- Solver: only the roots that import the library (`lemmas.rs`, `weights.rs`, `counts.rs`, `permutation_split` probe,
  `lemma_count_*`) on coar:latest, one container, 4 CPUs/16 GB for case-study roots; `layout.rs` full run left to the user
  (gate: only if an emission differs beyond names).
- Net line count down; each remaining library item meets all criteria; library lines reported in their own column.
- Fork public: PR text without thrust-research links; `cargo fmt`/clippy clean; CI skip-coar suite green.

## Risks

- Trait-based logic functions change how generic proofs unfold (`S::at` vs `I::index_logic(s[i])`); mitigated by
  emission comparison and one solver run per changed root.
- `&[usize]` copies have a different element model (`s[k]` on a slice, not a generated `at`); the impl must be a plain
  `s[i]` so the lemma_count_* emissions only gain the trait indirection.
- Resolving a trait logic function at `IndexVec<u32,I>` inside `#[thrust::reveal]` paths in layout.rs may need the path
  names updated.
- Moving files shifts spans: `fse2027` and the case-study README cite lines; update only fork docs here.
- Reported counts (annotation counts in the paper, D131) change when lines move; that is the author's decision, not
  made here.

## Open points for the user

1. Home of the library (`tests/lib/` vs a crate), trait name (`IndexSeq`?).
2. Weighted lemmas with a single use: move as the second half of the theory (one module per theory) or keep local.
3. Whether the renaming (step 5) belongs in this PR or a follow-up.

## Decisions (coordinator, 12/13) and progress

- Library at tests/lib/ (index_count.rs, index_weight.rs, mod.rs), trait `IndexSeq`; each theory one module,
  single-use weighted lemmas move with it, except lemmas stated over client entries (`weight_at_common_prefix`,
  the cfg fail twin `weight_at_le_repeated`, `permutation_split_le`, `distinct_of_injective`, which use `Idx::index_is`
  or element equality) which stay in the case study and call the library.
- Renames (step 5) are a follow-up PR. D131 and reported numbers untouched; the PR lists the count change.
- Limits: CARGO_BUILD_JOBS=2, at most 1 solver container; commit locally at each step.
- Done: steps 1-2 (library in tests/lib, `IndexSeq::at(self, i: USize)` plus law `at_nonneg`, whose proof in
  thrust/lemmas.rs goes through the lemma `index_logic_nonneg`), call sites use `::<IndexVec<u32, L>>`.
  Findings: stub emission is not name-only (the lemmas are generic over `S`, so forall sorts and goal counts shift:
  weights root 235 -> 237 goals); the check is the solver on the changed roots. Quantifier binders over
  `at` are `USize` (the trait takes `USize`; `Int`/`UInt` do not convert).
- Next: solver on pass/fail weights and selection_weights (running, log ~/.cache/libx/ui-w.log); then step 3
  (ui copies lemma_count_* and probes/permutation_split.rs use the library), step 6 docs, draft PR.
