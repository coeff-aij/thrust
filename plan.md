# Plan: re-examining the quantified lemma use in the case study (1-C)

Base: origin/develop 149b30ed. Scope of this document: the decision and its checks. Nothing in
`src/` or `tests/` is changed by the investigation (the measurement edits were reverted).

## Question

Today a lemma that must hold at every value of some parameters is lifted at the use site by
`thrust_macros::use_lemma!(forall(|x, ..| lemma(..)))` (fork PRs 494, 496, 499; README, "quantified
lemma use"). Alternatives: (a) state the lemma quantified once; (b) lemmas as global axioms, as
Creusot; (c) a function-scoped opt-in such as `#[thrust::uses(lemma)]`.

## Inventory (tests/rustc_coroutine at 149b30ed)

Counted with a script over `**/*.rs` (statements, continuation lines included).

| file | `use_lemma!` | lines | quantified | quantified lines | `ghost!` rebinds | `proof_assert!` |
| --- | --- | --- | --- | --- | --- | --- |
| rustc_abi/src/layout/coroutine.rs | 51 | 77 | 0 | 0 | 18 | 60 |
| rustc_abi/src/layout.rs | 36 | 40 | 8 | 10 | 14 | 70 |
| rustc_index/src/bit_set.rs | 32 | 32 | 1 | 1 | 27 | 0 |
| rustc_abi/src/lib.rs | 1 | 1 | 0 | 0 | 0 | 0 |
| thrust/iter.rs | 0 | 0 | 0 | 0 | 19 | 0 |
| total | 120 | 150 | 9 | 11 | 78 | 130 |

(The tree has 124 textual `use_lemma!` hits; four are comments or doc text.)

- The quantified form is 9 statements, 11 lines, of 10,777 lines in the tree (0.1 %). 8 are in
  `layout.rs` (7 at the head of `selection_weight_bound`, 1 in `weight_at_le_of_order_ok`), 1 in
  `BitMatrix::iter` (`ones_le`).
- Every lemma used quantified is used at one site, except `l4_all`, `weight_seq_sum_nonneg`,
  `weight_at_le_distinct` and `ones_le`, which also have 1 to 2 plain uses. So no lemma is
  lifted at "many points"; the form is not repeated boilerplate today.
- Larger repeated boilerplate is elsewhere: 78 `ghost!` rebinds (a program value lifted to a
  `Ghost` argument, 27 in bit_set.rs), 130 `proof_assert!` and 120 plain uses, among them the same
  lemma several times (`pow2_pos` 4, `aligned_within` 3, `univariant_biased_post_of_conjuncts` 3).
  Neither alternative below touches those.
- No `*_upto` lemma remains in the tree (`grep -rn upto tests/rustc_coroutine` is empty), so the
  twins that `docs/design/code-unification-survey.md` C6 lists (thrust-research) are already merged.
  The "second round of `*_upto`" has to be re-derived from the current lemma set before it is
  planned (see Follow-on).

## What a use costs in the query (measured)

`type_quantified_lemma_use` (`src/analyze/basic_block.rs`) adds `forall xs. facts(xs) /\ pre ==>
post` to the environment, so it is a conjunct of the body of every clause reachable after the
point (nothing is pruned: an assumption).

Measurement, emission only (`THRUST_SOLVER=true`, `THRUST_SPLIT=1`, the debug build of 149b30ed,
`THRUST_VERIFY_ONLY=rustc_abi::layout::selection_weight_bound`, root `layout.rs`), the same
function with and without its 7 quantified statements (no solving; verdicts of the variant are
meaningless):

- 144 parts in both. Total emission 1,130,374 B with, 894,611 B without (the 7 facts cost +236 kB,
  +26 %).
- Only 8 of 144 parts differ: the goals after the uses. Their growth is 29 kB on average and 47 kB at
  most; the largest part goes from 39.6 kB (46 `(forall`) to 86.1 kB (83 `(forall`), i.e. about 5
  quantifiers and 4 kB per fact per affected part.

The second planned data point (`BitMatrix::iter` in `index.rs`) did not emit with the same
invocation (the root needs its test crate); it has one fact and is not needed for the decision.

## Alternatives

### (a) State the lemma quantified once

- Mechanism already exists: `ensures(forall(..))` (as `bits_to_come_at_start`, `l4_all`).
  A plain call then assumes the same quantified fact.
- Soundness: unchanged; the body proves the forall for arbitrary values.
- Saving: removes the `forall(|..|` wrapper at the user, and the twin lemma (e.g. `l4`, whose only
  caller is `l4_all`). Spec lines: about 1 per use plus 1 twin per lemma; 11 lines at most today.
- Limit: the lifted variable must not be the lemma's induction variable, and the lemma's
  `requires` must not name the lifted variables, which would have to move into the `ensures`
  as premises. `weight_at_le`, `weight_total_of_list`, `weight_at_le_distinct` and `ones_le`
  are lifted at the variable (`k`, `m`) their proof inducts on, and `sel_list_distinct` and
  `weight_at_le` have `requires` on the lifted `f`, `m`, `s`, `k`; at `layout.rs:267` `occurs`
  is lifted at `s` and `k` too. A recursive lemma could not call itself with a forall in its own
  postcondition at the same `k`.
- What qualifies: `occurs` at `layout.rs:259` (lifted at `x` only; `occurs` inducts on `k`, and
  `x` is free in the recursive call, which would give the forall at `k - 1`), and `l4`
  (fixed-index form whose only caller is `l4_all`). Spec lines: 1 at that site, plus the 5-line twin
  `l4`.
- Query cost: same as today (one quantified fact at the call).

### (b) Lemmas as global axioms (Creusot, Verus `broadcast`, Dafny)

Prior work, checked:

- Creusot 3620de437: a `#[logic]` function with a contract gets, per `ensures`, a Why3 axiom
  `forall args. requires ==> ensures[result := f args]` (`spec_axioms`,
  `creusot/src/backend/logic.rs:239`). It is emitted only for what the verified item's dependency
  graph mentions (`clone_map/elaborator.rs`, `expand_laws`: the laws of a trait are added when any
  item of the trait is used, and not into a trusted or bodiless item). So Creusot is demand-driven by
  mention, not global: a function sees the facts of the lemmas it names, as a function-scoped
  opt-in does. The trigger is Why3's (the call term).
- Verus: `broadcast proof fn` makes a lemma an ambient quantified fact, brought into scope by
  `broadcast use` for one proof or a module, with a user-chosen `#[trigger]`; the guide warns that
  "every extra ambient fact slows the prover's overall performance" (verus-lang.github.io/verus/guide/broadcast_proof.html,
  read 12/13). Grouping is by `broadcast group`.
- Dafny: a lemma is a fact only where called (`forall m | P(m) { L(m); }` lifts it, as our
  quantified use); no ambient lemmas, `{:axiom}` aside. Prusti: pure lemma functions called explicitly.

Fit to Thrust:

- Soundness: an axiom must be a verified lemma. Thrust already requires this for the quantified
  use (contract written, no inferred part, no cycle). A global set adds: (1) a lemma's own proof,
  and that of every lemma it calls, must not see its own fact or its dependents'
  (circularity: `l ==> l` proves anything), so each lemma body needs the set minus its
  dependents; (2) trusted or extern contracts are not lemmas and must stay out; (3) laws of traits
  at type parameters stay as they are.
- Triggers: Thrust gives users none; a quantified fact in a clause body goes to PCSat/Z3 with
  its automatic patterns. Facts whose conclusion builds new terms of the pattern's own shape
  (`weight_total_push`, `sel_list` pushes) loop under matching. Today a loop is confined to the
  functions that wrote the use.
- Query cost, estimated from the measurement: about 4 kB and 5 quantifiers per fact per
  affected part. The tree has about 160 lemma functions (`#[thrust_macros::lemma]` counts: bit_set 42,
  coroutine 31, layout 30, counts 23, lemmas 15, weights 10, iter 5, ...), of which tens could
  be global. Even at 30 facts every part with a clause body would carry ~120 kB more, against the
  parts of the `layout.rs` root whose median is 32 B and largest is 39.6 kB without any: the emission
  would grow by one to two orders of magnitude and cut the solver's quantifier budget in every
  part. Pruning facts by the declarations a part reads (as the part pruning of THRUST_CACHE_DIR)
  would recover only the unrelated ones.
- Saving: the 11 quantified lines and, in principle, the 120 plain uses (150 lines), if every plain
  use also became ambient; the plain uses give the solver the exact instance, and an ambient
  version needs a trigger it must find, which is the instability the user rejects (a
  verdict depending on matching).
- Rejected.

### (c) Function-scoped opt-in (`#[thrust::uses(lemma)]`, Verus `broadcast use` per proof)

- Semantics: the facts assumed at entry of the function, all parameters quantified (the closure's
  captures become binders; `BitMatrix::iter`'s `ones_le(s, j)` with the captured ghost `s` would
  become `forall s, j`, a larger fact).
- Soundness: as the quantified use today (verified lemma, written contract, no cycle through the
  uses relation, which the checker already builds). No new gap.
- Saving: the 9 statements move from the body to attribute lines: net 0 to 2 lines at the present
  sites (the 7 at the head of `selection_weight_bound` become one attribute, but the 3 `ghost!`
  captures `vf_g`, `a_g`, `e_g` it needs, 3 lines, disappear too: -3 more). At most 5 lines
  saved of 11.
- Query cost: the same as today where the uses already sit at the head of the function, which is
  the case for 8 of 9; the opt-in does not widen the scope there.
- It adds an attribute, a checker (unknown lemma, cycle, trait lemmas) and README text for 5 lines.
  Rejected for now; its value appears only if the second round spreads quantified uses past
  about 30 sites. Verus's `broadcast use` is the model if that happens (scope = function, with an
  explicit list, not module-wide).

## Recommendation

Keep the per-use quantified form as the mechanism, add no global axioms, and apply (a) where it
is free:

1. `occurs` stated `forall x` (an `ensures(forall(|x| ..))` of its current contract, the body
   unchanged: the recursive call gives the forall at `k - 1`) and called plainly at
   `layout.rs:259`; keep the quantified use at `layout.rs:267`, which lifts `s` and `k` too, so
   that site calls the quantified lemma through its own `use_lemma!(forall(|s, k| ..))`. If the
   body does not verify with the forall, keep both forms as they are. Drop `l4` (one caller) in
   favour of `l4_all`.
2. Leave the other quantified uses (`weight_at_le`, `weight_total_of_list`,
   `weight_seq_sum_nonneg`, `weight_at_le_distinct`, `sel_list_distinct`, `ones_le`): see (a)'s
   limit.
3. Do not implement (c) now. Record the trigger for revisiting it: more than about 30 quantified
   use statements, or a root whose uses of one lemma repeat in 3+ functions.

Reasons: the form costs 11 lines of 10,777; the measured query cost is in the facts, not in how
they are written (+26 % emission and up to 2.2x on the goal parts that read them), so only fewer
or smaller facts help, and no alternative reduces them; a global scope multiplies the cost
by the number of parts and lemmas and needs the trigger control Thrust does not offer; the
function-scoped opt-in is Creusot's and Verus's actual behaviour but saves about 5 lines here.

The real annotation savings in lemma use are outside this decision (120 plain uses; 78 `ghost!`
rebinds; 130 `proof_assert!`, 38 `Temporary (triage)` comments). This plan does not take them up.

## Acceptance criteria for the implementation (step 1, only item 1 above)

- Emission byte-identical per part where the fact is unchanged: roots `layout.rs` and
  `univariant_biased.rs` (`THRUST_VERIFY_ONLY` of the root, `THRUST_SOLVER=true`, `THRUST_OUTPUT_DIR`,
  `diff -r` of the two output directories), for every function outside `selection_weight_bound`
  and the lemma bodies touched. For the touched function the parts that read the fact may differ
  in the fact's form only.
- Verdict level: `layout.rs`, `lemmas.rs`, `weights.rs`, `selection_weights.rs` (pass and fail twins)
  on `coar:latest` at the 4 CPU/16 GB case-study limit, at most 2 containers; every part `sat`/
  `unsat` as before, no part newly timing out, goal counts equal (report).
- No new `assume!`, `trusted`, dropped goal or weaker contract: the diff touches no `requires` or
  `ensures` except the removed twin's; `git diff` is reviewed for that.
- Fail twins `fail/lemmas.patch` and `fail/counts.patch` still refute (their patches apply).
- Checks: `cargo fmt`, the README sentence on quantified use unchanged unless a form is removed.

## Risks

- The `occurs` body may not verify with the forall in its postcondition (matching on the
  recursive call's forall); then nothing changes and the saving of (a) is 1 line (`l4`).
- The measured growth is from the debug build of 149b30ed with `THRUST_SOLVER=true`; the solver
  time of the facts was not measured (emission size only).
- A root's total cost is in a few goal parts; stating a lemma quantified moves the fact from the
  caller's environment to the call's postcondition, which should emit the same formula but is
  checked by the byte comparison above, not assumed.

## Follow-on steps this unblocks

- Second round of selection annotations: proceed on the quantified use as it is (no need to wait
  for a scope feature). First list which fixed-instance lemma pairs remain (`_upto` names are gone
  at 149b30ed; the pairs now are lemma plus its quantified use sites in `selection_weight_bound`),
  and add a quantified use only where the lemma's lifted variable is an induction variable,
  watching the +4 kB/fact/part growth in the goals after the use: put the uses at the head of the
  function that needs them and no earlier.
- Library extraction (counting lemmas into a shared library): independent of this decision. The
  quantified uses name the lemma by path (`lemmas::occurs`), so moving a lemma changes paths only;
  if (b) were chosen the library would also have to say which lemmas are ambient, which is why (b)
  is rejected before the extraction. With (a) applied first, `l4` is not moved at all.

## Reproduction of the measurement

`THRUST_SOLVER=true THRUST_TRY_SPECS=1 THRUST_SPLIT=1 THRUST_VERIFY_ONLY=rustc_abi::layout::selection_weight_bound THRUST_OUTPUT_DIR=<dir> thrust-rustc --edition 2024 -Adead_code -C debug-assertions=off -A unused-variables -A unused_parens --crate-type lib tests/ui/pass/rustc_coroutine/layout.rs`
(with `LD_LIBRARY_PATH` at the rustc sysroot's `lib`), once on the tree and once with
`tests/rustc_coroutine/compiler/rustc_abi/src/layout.rs` lines 259 and 264 to 271 removed; compare
`ls <dir> | wc -l` and the bytes of `<dir>/*.smt2`.

# Part 2: larger reductions (plan, nothing run yet)

Base origin/develop 5820bfb4. Counts are those of Part 1 (149b30ed); recount before starting.

## Scope (user, readability first)

Only two kinds of change are made:

1. Removing duplicated definitions by abstraction: a shared predicate, lemma or helper in place
   of copies (the repeated premises and `where` clauses of the code-unification survey C5 are of
   this kind, as is dropping `l4` for `l4_all` in Part 1).
2. Dropping explicit `use_lemma!` and `proof_assert!` statements that the solver proves without.

Excluded: denser encodings, tricks to shave lines, restructuring a proof to save lines, and
hand rewriting of `ghost!` rebinds. A change is kept only if the result reads no worse than
before; a removal that leaves a gap a reader must fill (a goal that now needs a step the code no
longer states) is put back even if the solver passes.

## (i) The 78 `ghost!` rebinds (analysis only; nothing is rewritten by hand)

Classified by script (`let x = ghost!(..)` and `place = ghost!(..)` statements):

| kind | count | what it does | where |
| --- | --- | --- | --- |
| lift | 51 | `ghost!(|w: &Vec<Word>| -> Seq<USize> { *w })`: a program value turned into its model so that a `Ghost<..>` lemma parameter can take it | iter.rs 18, bit_set.rs 12, coroutine.rs 11, layout.rs 10 |
| derived | 9 | a logic term of live values (`weight_seq(..)`, `no_flags()`) bound once to pass to several lemmas | bit_set 3, coroutine 3, layout 3 |
| snapshot | 6 | the value before a mutation (`current_before`, `total_before`, `*this` of a `Filter`) | coroutine 4, iter 1, layout 1 |
| ghost field | 12 | assignment of a struct's ghost field (`this.rest = ghost!(..)`) | bit_set 12 |

Why each is needed:

- lift and derived: a lemma's parameters are `Ghost<T>` values, i.e. program-level variables, and
  `use_lemma!(lemma(args))` evaluates `args` as Rust expressions, so a model value has to be made
  by a program statement first. `proof_assert!` and `use_lemma!(forall(..))` take a closure over
  live variables and write terms directly, which is why they need no rebind. This is a
  limitation of the plain use's argument form, not of the logic.
- snapshot: Thrust has `old!(x)` for a parameter's entry value in an invariant, but no
  expression for "the value at an earlier point of the same function"; Dafny's `old` and Prusti's
  `old()` are entry-state too, so a mid-function snapshot is a binding there as well (Creusot
  `snapshot!`, Verus `Ghost` locals). Inherent; these 6 stay.
- ghost field: the field is state; assigning it is the program. Inherent.

General tool-side fix (one, not per case): give `use_lemma!(lemma(args))` the closure form that
`proof_assert!` and the quantified use already have, `use_lemma!(|w: &Vec<Word>, n: usize|
lemma(*w, n))`, whose arguments are terms over the live variables (a model value by `*w`, a logic
function applied, as in `ensures`), evaluated at the use and passed at the lemma's parameter
type. It removes the lift and derived kinds (60 of 78) with no new notion, since the quantified
use's capture mechanism (`QuantifiedArg::Captured`) already reads such arguments. Soundness is
unchanged (same precondition check, same assumed postcondition). Costs: a parser path in
`thrust-macros`, `thrust-spec-fmt` support, README sentence, ui tests (pass/fail) for the form.
Prior work: Creusot's lemma call is a term (`lemma(@w)`), Dafny's lemma call takes expressions,
Verus's takes `Ghost` or spec expressions via `proof` mode: all pass terms directly.
Nothing is changed in the case study for this item. The closure form is only a candidate Thrust
feature: it would be proposed to the user (own issue, draft PR, audit) after (ii), and the
`ghost!` lines stay as they are until then, except those orphaned when (ii) removes the use
they fed (that deletion is part of the removal, not a rewrite).

## (ii) Removal sweep of `proof_assert!` and duplicated plain `use_lemma!`

Scope: 130 `proof_assert!` (layout.rs 70, coroutine.rs 60) and 120 plain `use_lemma!`; 38
`Temporary (triage)` comments mark the statements added to get past timeouts, the first
candidates. Duplicated uses: `pow2_pos` 4, `aligned_within` 3,
`univariant_biased_post_of_conjuncts` 3, `weights_nonneg` 2, `ones_le` 2, `ones_past` 2 and more
(15 lemmas used twice or more).

Procedure, per function (one root at a time):

1. Candidate = one statement (a `proof_assert!` or a use; a `ghost!` binding only when the
   removal orphans it). Order inside a function: `Temporary (triage)` first, then duplicates
   within one function (the second use of a lemma at the same arguments), then the rest.
   Kind (1) abstractions of duplicated definitions (survey C5 premise copies, `where` clauses,
   the repeated `Map<Filter<..>>` type) are separate commits, each checked by byte-identical
   emission where the survey says the emission is kept, by verdicts where it is not; they come
   after the removals of their root so that a failure is attributable to one kind.
2. Remove the candidate (or a block of candidates with no data dependence), run only that
   root with `THRUST_UI_CACHE_DIR` set, so a part whose text is unchanged is read from the cache
   ("from earlier runs") and only the parts that read the removed fact are solved. The cache
   must be primed once by a full run of the root on the same image (the cost below). A part's key
   ignores unknown numbering, so deleting a statement changes only the parts whose clauses it
   fed (measured above: a quantified fact reaches 8 of 144 parts).
3. All parts `sat`/`unsat` as before: keep the removal. A part that now times out or is `unknown`:
   put the candidates of that run back by bisection (halves, then single statements), at most
   `log2(block)` re-runs of the affected parts only. A removed `proof_assert!` also removes a
   goal; a goal that was a conjunct of what a later step needs is not "dropped", it is proved
   inside the later goal, and the part count falls. Confirm that no goal of the contract itself
   disappears: the function's contract goals (return, `ensures`, callee `requires`) stay, which
   the per-function report (`THRUST_REPORT`) lists and is diffed against.
4. Commit per function (so a bisection is a git bisect on commits); after the roots, one full run
   of the root and its fail twin without the cache for the verdict record.

Acceptance (a removal sweep may only remove annotations):
- Pass roots: same verdict on the same parts (part counts may fall only by removed
  `proof_assert!` goals, listed in the commit message); fail twins still refuted (`check.sh`
  clean, `Unsat` where marked).
- A removal commit has only deletions of `use_lemma!`, `proof_assert!` and comments, plus the
  `ghost!` bindings they orphaned; an abstraction commit only replaces copies by one definition.
- Readability: every removed `proof_assert!` or use is reviewed in the diff for a lost step
  (the sentence a comment says it proves); such a statement stays. No new `assume!`, `trusted`, `extern` contract, dropped
  `split_goals` or selection, no changed `requires` or `ensures`: checked by `git diff` filtered
  for added lines (must be none except moved comments) and by the report's assumption list
  (`AssumeSite`) being unchanged.
- No timing-driven acceptance: a removal that only passes at 300 s in one run of three is put
  back (the release rule: a verdict is judged by a single run alone, rerun before reporting).

Solver-time estimate (recorded, 11/13 ab598199 with solver 44c298e58 and 11/27 release run; one
run per cell, so rough). Priming costs one full run per root; each candidate then re-solves a few
parts, estimated at 5 to 10 % of the root's summed time (8 of 144 parts for one fact above) and
only the first removals of a function touch more.

| order | root | parts | summed solver time (one full run) | wall (4 CPUs, 2 containers) |
| --- | --- | --- | --- | --- |
| 1 | `lemmas` | not split | 36 s | 36 s |
| 2 | `univariant` | 57 | 184 s | 68 s |
| 3 | `scalar_pair` | 54 | 114 s | 44 s |
| 4 | `index` (bit_set `ghost!`, 32 uses) | 618 | 1,560 s | 407 s |
| 5 | `univariant_biased` (not `sat` in the last release; timeouts in `Size::bytes` goals) | 132 to 237 | 659 to 755 s | 268 s and more |
| 6 | `layout` (coroutine.rs: 51 uses, 60 `proof_assert!`) | 350 to 456 | 1,404 to 1,626 s | 377 to 505 s |

Priming all roots about 4,300 s summed, about 1.3 h wall at 2 containers. If a removal touches 8 %
of a root's parts and a function needs 3 bisection rounds, a root's sweep is about 0.2 to 0.5 of one
full run per function over the candidates removed together (blocks of 5 to 10 statements), about 4
to 8 h of wall in total for layout.rs and coroutine.rs, the rest under 2 h. The solver instability
of `univariant_biased` makes it the last root of the order despite its size: it is swept only
after it is `sat` on the current build.

Not run until this plan is read.

## (iii) Second round of selection annotations, re-targeted

State at 5820bfb4: no `_upto` lemma remains; `selection_weights.rs` has 4 lemmas (93 lines, down
from 170 in the survey's C7); `selection_weight_bound` states 6 quantified uses. What can still
be reduced there, in order:

1. After Part 1 (`occurs` quantified once), re-read `selection_weight_bound`'s head: the three
   `ghost!` lifts `vf_g`, `a_g`, `e_g` (kind lift) exist only to pass the selection's inputs to
   `sel_list_distinct`; with (i)'s closure form they disappear.
2. For each of the 6 remaining quantified uses, check whether its goal still needs it
   by the sweep of (ii) (removal of the statement, the root `layout`): the order in the
   function is `Temporary`-free, so these go with the sweep, not a separate round.
3. A new quantified use is added only where a lemma's lifted variable is the induction variable
   (the old `_upto` pattern) and the lemma has at least two use sites; the 30-site condition of
   Part 1 for revisiting (c) stays.

So the "second round" is folded into the sweep and into (i); no selection-specific work is
planned beyond it.

# Part 3: state (12/13 night; resume from here)

Build: fork worktree at origin/develop 5820bfb4 plus branch commits 80620964 (occurs, l4) and 86346325
(`SelectedMap`); solver image coar:latest = coar:51cd35885 (id 7f7d253f3f98); runs at 4 CPUs/16 GB
(`THRUST_PCSAT_CPUS=4 THRUST_PCSAT_MEMORY=16g`), 300 s a part, `THRUST_CACHE_DIR` (scratch dir, salt
7f7d253f3f98). Earlier timeouts (layout parts 501/750 and 316 to 323/750, `selection_weight_bound`
part 145/146) were runs at 2 CPUs/16 GB on the previous image.

Verified:
- `lemmas` root (pass and fail): ok (80620964, 2 CPUs).
- `selection_weight_bound` alone: develop 144 parts all answered; 80620964 144 parts all answered.
- `promote_locals` + `combine_offsets` (text identical on develop and the branch): 339 parts all answered.
- `counts` root emission with `SelectedMap`: 294 parts equal to develop's modulo comment lines.
- Removal trial 1 (the `produces` proof_asserts of `promote_locals`, 69 lines): rejected, part 260/260
  (`IndexVec::push` goal) Timeout(300s).
- Removal trial 2 (the `distinct` steps of `promote_locals`: the proof_assert that the new local is none of
  those picked, the `use_lemma!(distinct_after_push ..)`, the `distinct` proof_assert): 265 parts all
  answered on coar:51cd35885. The then unused lemma `distinct_after_push` is deleted, with its name in the
  `THRUST_VERIFY_ONLY` lists of the pass root, fail twins and patches, and the README sentence.
  Reason it was tried: the steps were added 12/05 for the solver gap and fptprove 8143bf7f3d (12/06,
  graph option candidates on in pcsat_thrust.json) gave a gain on the univariant family.

Pending: confirmation run of the final tree on `promote_locals` (`/tmp/.../lu/t3.log` in the scratch
directory; its log ends with `done` when finished); full `layout` pass and fail twin at 4 CPUs/16 GB, one
container (about 1,600 s summed solver time for the pass root); `check.sh` is clean.

Next step: if the confirmation run answers every part, run the `layout` pass root and its fail twin once
(`THRUST_UI_CASE_STUDY=1 THRUST_UI_THREADS=1 THRUST_PCSAT_CPUS=4 THRUST_PCSAT_MEMORY=16g COAR_IMAGE=coar:latest
cargo test --test ui -- rustc_coroutine/layout.rs`), then push the branch.
Candidates not tried (no fptprove change points to them): the remaining `Temporary (triage)` steps of
`univariant_biased` (added 12/04; the root is not `sat` on the current build), `layout.rs:2321`/`2402`
(named solver gaps with no later fix found), `runs_to_completion` for the three `exists(visited, ..)` copies in
`thrust/iter.rs` (changes emission; needs a verdict run).
