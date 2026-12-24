# rustc coroutine `layout()` case study

The target is rustc's `rustc_abi::layout::coroutine` and its dependencies. `target.rs` is the
whole extraction in one file (`//@ignore-on-host`). The verified code lives in rustc's module
layout under `tests/rustc_coroutine/compiler/` (`rustc_hashes`, `rustc_index`, `rustc_abi`, one
crate of three modules), with the case study's own code (the iterator adapters of rewrites.md R8,
`Model` declarations, std specifications, lemmas) under
`tests/rustc_coroutine/thrust/`. The counting and sum lemmas that do not mention a case-study type are
the library `tests/lib/` (`index_count.rs`, `index_sum.rs`, `index_weight.rs`, over a sequence of indices, `IndexSeq`),
which a crate includes with `#[path]`. The goal is a proof that `layout()` does not panic. The module
tree is meant to keep the smallest part of rustc's code that compiles with `layout()`: an item nothing
needs in order to compile is dropped, also where `target.rs` still has it.

`cargo test --test ui` skips these roots and their twins in `tests/ui/fail/rustc_coroutine/` and the probes under `probes/` unless `THRUST_UI_CASE_STUDY=1`; the evaluation's scripts run them by path.

Each root is a crate root that includes the whole tree and selects part of it with a
`//@rustc-env: THRUST_VERIFY_ONLY=..` header; functions outside the selection that have a contract
are trusted. Most roots are generated from the call graph of `layout()` by the rules below (the
comment after their `//@` headers starts with `// Generated root:`). The generator and its inputs
(the earlier roots' settings, the functions with a root of their own by name, the parked functions,
the companions) are kept with the case study's
evaluation; it rewrites these roots, so a change to one by hand does not last. Every function that
`layout()` can run is in scope: the functions its calls reach, every impl of a reached trait method,
and the law proofs, lemmas and specifications that go with a reached type, impl or module (a law of
a reached impl is assumed by reached code, so it is proved). A reached rustc function of at least 40
lines of code has a root of its own, named after it (`layout.rs`, `univariant_biased.rs`,
`univariant.rs`, `coroutine_saved_local_eligibility.rs`), and so has a function a rewrite extracted
from `univariant_biased` whose proof runs with split settings of its own (`place_fields.rs`,
`univariant_biased_place.rs`); every other reached function is in the
root of its Table row and module, `<row>_<module>_helpers.rs` (`standins` for the case study's own code that no row holds by its place: the stand-ins for std, and the lemmas of `thrust/` that the evaluation counts in the row of the code that uses them), split by the settings (edition, flags, split options, memory) the
earlier hand-written roots gave its functions. A split root's name ends with the `THRUST_` options
that tell its setting apart from the others of its row and module (`_split_goals`,
`_pcsat_memory_16g`, ...), or all its options when those do not; the setting the others extend
keeps the plain name. A function whose contract Thrust infers is checked
where a selected caller calls it, in each such root. A root also selects the functions through which
code outside its selection enters a function whose contract is inferred (`Size::unsigned_int_max`,
entered through `Niche::available`): at such an entry Thrust would fix the precondition to `true`,
and the function panics on overflow; and a lemma whose closure argument Thrust follows only when it
is analyzed with its caller is selected with that caller too. A function with type parameters, a
body and a written contract is checked at an instance only in a root that analyzes it with the
function that makes the instance (outside the selection it is trusted unread, see the README's
`THRUST_VERIFY_ONLY`), so a root also selects those its functions run at their instances, directly
or through a call of a trait method at a type parameter (every impl of that method), and through
such functions in turn, and a function can be selected by several roots. A function with a root
of its own is not added to its callers' roots. Seven calls are left out so: `layout()` calling
`coroutine_saved_local_eligibility` and `univariant`, `variant_layout` calling `univariant`,
`univariant` calling `univariant_biased`, `univariant_biased` calling `univariant_biased_place`,
`univariant_biased_place` calling `place_fields`, and `drive` in `univariant_caller.rs` calling
`univariant`. Each passes the caller's own
type parameters through unchanged (`FieldIdx`, `VariantIdx`, `LocalIdx`, `F`, and `C` as the
calculator's `Cx`), so what the callee assumes at its type parameters becomes an assumption of the
caller at the same parameters, and the chain ends at `layout()` and `drive`, which no function of
the case study instantiates; the trait methods these callees call at a type parameter are
`HasDataLayout::data_layout` and `Idx::new`, whose impls in the tree are not generic, and
`Deref::deref`, whose impls in the tree are `AbiAlign`'s and `IndexVec`'s (which
`univariant_biased.rs` selects). Selecting them would add no check, only the analysis of the largest
functions again in their callers' roots. A root whose functions another root with the same settings
selects too is not written. A reached function whose goals are not all answered can be parked: its
root of its own is then `//@ignore-on-host`; none is parked now. Three defined
functions are not reached and no root selects them: `IndexVec::extend_from` (thrust/iter.rs), and
the lemma `index_logic_nonneg` and `IndexVec`'s proof of the law `IndexSeq::at_nonneg`
(thrust/lemmas.rs).
The roots written by hand drive the code with their own functions (`crate`, `main`), which take the
case study's functions on their contracts, and select besides the functions with type parameters
they run at their instances: `index.rs`, `values.rs`, `lemmas.rs`, `scalar_pair.rs`, `simple.rs`,
`univariant_caller.rs`; `repr_options_default.rs` checks the derived
`ReprOptions::default`, which no source line holds; `indexvec_int_range.rs` checks an option.
A root that splits splits by goal (`THRUST_SPLIT_GOALS`, or `THRUST_SPLIT` with
`#[thrust::split_goals]`; `indexvec_int_range.rs` splits only into the classes of clauses that
share no unknown), so `THRUST_REPORT=functions` lists a function without a contract that no
selected caller reaches as checked in no part.
`tests/ui/fail/rustc_coroutine/<file>.rs` is a fail twin; it is a pass root with its driver or a
`--cfg` broken, regenerated and checked by `tests/rustc_coroutine/fail/check.sh` from the patch
that names its pass root.
`rustc_hashes_helpers.rs` has no fail twin. `coroutine_saved_local_eligibility`'s twin
(`eligibility.rs`) sets `--cfg thrust_eligibility_fail`, under which the block contract of the last
loop's write to `assignments` says what the write refutes. The patch of each twin names the root
that now selects its functions (`counts` on `standins_case_study_counts_helpers.rs`, `filter` on
`standins_case_study_iter_helpers_split_goals.rs`, `place_field` on
`univariant_biased_rustc_abi_layout_helpers_split_split_goals.rs`, `selection_weights` and `weights` on
`standins_case_study_selection_weights_helpers.rs` and `standins_case_study_weights_helpers.rs`,
`univariant` on `univariant_caller.rs`); a twin keeps the selection it was refuted with.
The hand-written `Debug::fmt` impls (`Hash64`, `IndexVec`, `Endian`, `Size`, `Align`,
`WrappingRange`) are `#[thrust::unreachable]` (`#[thrust::trusted]` with `requires(false)`): no
root checks their bodies, and a call of one from a function a root verifies must be unreachable.
Nothing in the case study formats a value of one of these six types; std code that would format
one (`Result::unwrap` printing its error) is not analyzed, so what it runs is std's
responsibility, as with any trusted contract. Verifying the bodies instead is not
done: `Hash64`, `Endian` and `IndexVec` would need only a panic-freedom spec of `Debug::fmt` and
`Formatter::write_str`, but `Size`, `Align` and `WrappingRange` use `write!`, which builds
`fmt::Arguments` through `fmt::rt` functions that Thrust leaves without a specification on purpose
(a panic message is built by them, and its branch is checked unreachable). A derived `Debug::fmt`
is taken as `#[thrust::unreachable]` too (`AddressSpace`'s, formatted in `pointer_size_in`'s
panic messages).
`LocalIdx: Model<Ty: PartialEq>` on the stage function is a verification
bound on a type parameter, not a change to rustc's code: the proved `DenseBitSet::insert` requires it.
So are `VariantIdx: Model<Ty: PartialEq>` and `Cx: Model<Ty: PartialEq>` on `univariant` and
`univariant_biased`, which `scalar_pair`'s contract needs.
`layout.rs`'s fail twin defines property 3 at the promoted fields, `ineligible_promoted`, as `true` (`--cfg thrust_layout_fail`),
and each point where `layout()` had an `assume!` has a reachability root, `layout_reach_<name>.rs`
(`--cfg thrust_layout_reach_<name>`), with a `proof_assert!(false)` after the proof that replaced it: a
refutation shows that the path after the proof is reachable. `layout_reach_pair.rs` follows the `proof_assert!` that replaced the
pair's `assume!`. `layout_reach_prefix.rs` and
`layout_reach_variant.rs` put the `proof_assert!(false)` after the proofs that replaced the prefix's and the
variants' `assume!`s (`prefix_fits_in_any_order` and `variant_weights_ok_of`). On fork 2788e57e with fptprove
3354a3d6d at 300 s a part, 4 CPUs and 16 GB, one run each, `layout_reach_pair`'s target (part 325 of 763) is
`unsat` in 22 s, so the closure's `requires`, which proves the pair, leaves the path after it reachable; the
targets of `layout_reach_prefix` (part 678 of 966) and `layout_reach_variant` (part 702 of 956) get no answer
(fptprove's thrust-benchmarks branch holds them at 20a02ca429). So the goals after those proofs are not
shown to hold non-vacuously.
Seventeen of `univariant_biased.rs`'s goals are `proof_assert!`s that were `assume!`s or a wrapper's
assumption: the index bounds `offsets[i]` and `offsets[j]` of the pair step (layout.rs 1671, 1672),
`scalar_pair`'s `requires` on the ordered pair (1267), `offsets[j]` of the condition (1301), the
`requires` of the first two `map_or` calls (892, 908), the sort's over its key closure (959), the third `map_or`'s (933, `niche.map_or(0, end_offset_of_niche)`), `iter_enumerated`'s (the field count passes `can_new`), `offsets[i]` of the condition, `VariantIdx::new(0)`'s, and those of `Filter::new` (1201) and of its
three `next` calls (1210, 1216, 1222), and `Map::new`'s for `largest_niche_size` (below); the last six are `sat` with fptprove e74f0750b within 300 s a
part (the parts holding each goal, solved once); the five proved last add six parts (two for the third `map_or`, one for each other), all `sat` with fptprove 16064279f at 300 s a part: 29 s for each of the `map_or` parts, 134 s for `offsets[i]`, within 2 s for the others. The
`assume!`s left are listed in the table's `univariant_biased.rs` row.
`Map::new`'s `requires` for `largest_niche_size` (the block at layout.rs 1201) is proved in a block contract:
`requires` (`layout_pre`, `*dl == Cx::dl(*me)`, and the formula's closure and iterator facts), the lemma call
`fields_ok_of_layout_pre`, the lemma call `Map::preservation_inv_of_stable_closure` (thrust/iter.rs), and
`ensures` of the site's formula; the block scopes the lemma call because calling it at the start of
`univariant_biased` changes 99 other parts. `preservation_inv_of_stable_closure` gives `Map`'s `preservation_inv`
from the closure's `requires` at the last item of every produced sequence and from the closure's history invariant
keeping its precondition; the other law it needs, a call ends in a state `hist_inv!` allows (Creusot's
`postcondition_mut_hist_inv`), Thrust gives for a closure type parameter. With fptprove 16064279f (PR #377), at 60 s a part, 2 CPUs and 6 GB:
the 38 parts of `univariant_biased.rs` that change against fork main 81a956bb are all `sat`, and the lemma's 44 parts
(`THRUST_VERIFY_ONLY=case_study::iter::Map::preservation_inv_of_stable_closure` with this root's header;
`univariant_biased.rs` takes the lemma on its contract, and `layout.rs`, which selects `case_study::iter`, checks it) are all `sat`.
The remaining `assume!`s of `univariant_biased.rs` each have a reachability root, `univariant_biased_reach_<name>.rs`
(`--cfg thrust_univariant_biased_reach="<name>"`); the twins `map_or`, `iter_enumerated` and `variant_index`
are removed with their `assume!`s. A twin's target parts are those that differ from a dump of the same file with
a `--cfg` value no twin uses. At 300 s a part and 4 CPUs, one run each: `largest_niche` and
`alignment_group_key` are refuted on fork b61282ac with fptprove a67f21d71 (`unsat` target parts), and `map`
on fork abc2980d with fptprove 8388e6403 and 16 GB (its four target parts `unsat` in 4 s). On abc2980d with
8388e6403 and 16 GB, `arbitrary`, `pair`, `scalar_pair` and `pair_condition` get no answer on their one
target part each, in `__block_contract_5_of_univariant_biased_finish` (fptprove's thrust-benchmarks branch
holds them at 67ec2bb894), so the goals after those points are not shown to hold non-vacuously.
The twins `pair`, `scalar_pair` and `pair_condition` follow goals that are `proof_assert!`s.
The probe `probes/arbitrary_parts.rs` (`arbitrary_parts` alone) is `//@ignore-on-host` groundwork and not counted.
The twins are `//@ignore-on-host` diagnostics run on demand; one runs with
`THRUST_UI_CASE_STUDY=1 COAR_IMAGE=<image> cargo test --test ui -- --ignored univariant_biased_reach_<name>`
(`THRUST_PCSAT_CPUS` sets the CPUs per solver container, `THRUST_UI_THREADS` how many twins run at once).
Their `--cfg` value is single-quoted in the `//@compile-flags` header (`--cfg 'thrust_univariant_biased_reach="<name>"'`),
because the harness splits the header like a shell and drops unquoted double quotes.

| root | Table row | kind | selection |
| --- | --- | --- | --- |
| `coroutine_saved_local_eligibility.rs` | coroutine_saved_local_eligibility | own | `rustc_abi::layout::coroutine::coroutine_saved_local_eligibility` and 20 functions it runs at its instances or with it |
| `layout.rs` | layout | own | `rustc_abi::layout::coroutine::layout` and 125 functions it runs at its instances or with it |
| `layout_rustc_abi_layout_coroutine_helpers_split_goals.rs` | layout | group | 3 functions |
| `layout_rustc_abi_layout_coroutine_helpers_pcsat_memory_16g.rs` | layout | group | 119 functions |
| `place_fields.rs` | univariant_biased | own | `rustc_abi::layout::LayoutCalculator::place_fields` and 31 functions it runs at its instances or with it |
| `rustc_abi_helpers.rs` | rustc_abi | group | 4 functions |
| `rustc_abi_helpers_try_specs_split_split_goals.rs` | rustc_abi | group | 47 functions |
| `rustc_hashes_helpers.rs` | rustc_hashes | group | 2 functions |
| `rustc_index_bit_set_helpers.rs` | rustc_index | group | 62 functions |
| `rustc_index_idx_helpers.rs` | rustc_index | group | 15 functions |
| `rustc_index_slice_helpers.rs` | rustc_index | group | 33 functions |
| `rustc_index_vec_helpers.rs` | rustc_index | group | 16 functions |
| `standins_case_study_counts_helpers.rs` | standins | group | 23 functions |
| `standins_case_study_index_lib_index_count_helpers.rs` | standins | group | 14 functions |
| `standins_case_study_index_lib_index_sum_helpers.rs` | standins | group | 14 functions |
| `standins_case_study_index_lib_index_weight_helpers.rs` | standins | group | 10 functions |
| `standins_case_study_iter_helpers_split_goals.rs` | standins | group | 11 functions |
| `standins_case_study_iter_helpers_pcsat_memory_16g.rs` | standins | group | 15 functions |
| `standins_case_study_lemmas_helpers.rs` | standins | group | 8 functions |
| `standins_case_study_selection_weights_helpers.rs` | standins | group | 2 functions |
| `standins_case_study_weights_helpers.rs` | standins | group | `case_study::weights::weight_at_common_prefix` |
| `standins_rustc_index_bit_set_helpers.rs` | standins | group | 4 functions |
| `standins_rustc_index_idx_helpers.rs` | standins | group | 5 functions |
| `standins_rustc_index_slice_helpers.rs` | standins | group | 4 functions |
| `univariant.rs` | univariant | own | `rustc_abi::layout::LayoutCalculator::univariant` and 2 functions it runs at its instances or with it |
| `univariant_biased.rs` | univariant_biased | own | `rustc_abi::layout::LayoutCalculator::univariant_biased` and 29 functions it runs at its instances or with it |
| `univariant_biased_case_study_iter_helpers.rs` | univariant_biased | group | 2 functions |
| `univariant_biased_place.rs` | univariant_biased | own | `rustc_abi::layout::LayoutCalculator::univariant_biased_place` and 27 functions it runs at its instances or with it |
| `univariant_biased_rustc_abi_layout_helpers_split_pcsat_memory_16g.rs` | univariant_biased | group | 22 functions |
| `univariant_biased_rustc_abi_layout_helpers_split_split_goals.rs` | univariant_biased | group | 17 functions |
| `univariant_biased_rustc_abi_layout_helpers_split_call_result_direct.rs` | univariant_biased | group | 22 functions |
| `univariant_biased_rustc_abi_layout_helpers_split_4_split_goals_call_result_direct.rs` | univariant_biased | group | 3 functions |
| `univariant_biased_rustc_abi_layout_simple_helpers.rs` | univariant_biased | group | 7 functions |
| `univariant_rustc_abi_layout_helpers_split_split_goals.rs` | univariant | group | 17 functions |
| `univariant_rustc_abi_layout_helpers_split_call_result_direct.rs` | univariant | group | `rustc_abi::layout::LayoutCalculator::fields_ok_of_layout_pre` |
| `univariant_rustc_abi_layout_helpers_split_4_split_goals_call_result_direct.rs` | univariant | group | 2 functions |
| `index.rs` | rustc_index | by hand | `crate`: `filled`, `two_members`, `column_bound` and their drivers, over rustc_index |
| `values.rs` | rustc_abi | by hand | `main`, over the value types of rustc_abi's lib.rs |
| `lemmas.rs` | layout | by hand | `split`, the permutation split as `layout()` uses it |
| `scalar_pair.rs` | univariant_biased | by hand | `drive_max_by_key`, a call of `Iterator::max_by_key` as `scalar_pair` makes it |
| `simple.rs` | univariant_biased | by hand | `crate`: `drive`, which reads `scalar_pair`'s result as `univariant_biased` does |
| `univariant_caller.rs` | univariant | by hand | `crate`: `drive`, a caller of `univariant` that establishes its precondition |
| `repr_options_default.rs` | rustc_abi | by hand | `ReprOptions` with its derived `default`, and `main` |
| `indexvec_int_range.rs` | - | by hand | a check of `THRUST_CHECK_OVERFLOW=conversions` over rustc_index's vec and slice |

The states below were measured on the earlier hand-written roots, which selected the functions named
in the second column together; the generated roots regroup them (root by root above). The generated
roots have not been run end to end yet.

| earlier root | selection | state |
| --- | --- | --- |
| `hashes.rs` | `rustc_hashes` | verified, each goal on its own (`THRUST_SPLIT_GOALS`); `Hash64::new` is checked where `scalar_pair` calls it, in the `scalar_pair.rs` root |
| `values.rs` | `rustc_abi` (lib.rs) | verified, each goal on its own; `main` reveals `TargetDataLayout::pointer_space_ok` and `pointer_size_is`, which it reads (#132) |
| `repr_options_default.rs` | `ReprOptions` (lib.rs), whose derived `default` is checked against the extern spec `_extern_spec_repr_options_default` that `layout()` reads; `main` reads that contract | verified; the fail twin states `align != None` in the spec (`--cfg thrust_repr_default_fail`) and its `main` asserts nothing, so the derived body is what is refuted |
| `index.rs` | `rustc_index::**` (`Idx`, `IndexVec`, `IndexSlice`, the bit sets, the own iterators `IdxRange`, `WordIter`, `IterEnumerated`), and `crate`: the clients `filled`, `two_members` and `column_bound` | verified, each goal on its own |
| `indexvec_int_range.rs` | `rustc_index::vec`, the functions of `rustc_index::slice` but `IterEnumerated::yields_last` (assumed on its contract, which `index.rs` checks; under this option its goal gets no answer), `filled`, `IndexVec::at` (the drivers' element read), under `THRUST_CHECK_OVERFLOW=conversions` | verified, each class of clauses on its own (`THRUST_SPLIT`); a check of the option, not a run of the case study: with it `count_ones` of bit_set.rs has no specification of `sum` |
| `simple.rs` | `crate`: `drive`, which reads `LayoutData::scalar_pair`'s fields as `univariant_biased` does; `scalar_pair` assumed on its contract, which the `scalar_pair.rs` root checks | verified |
| `scalar_pair.rs` | `LayoutData::scalar_pair` (layout/simple.rs), with std's `Iterator::max_by_key` on std.rs's contract; `Niche::from_scalar` and `Scalar::size` assumed on their contracts, which `values.rs` checks | verified, each goal on its own (`THRUST_SPLIT_GOALS`); the fail twin asserts, before the niches are computed, that the second scalar is placed at 0, and false after a call of `max_by_key` on a chain of two concrete options (`drive_max_by_key`), which shows the code after such a call reachable under its contract for `u32` items; that it is reachable for `scalar_pair`'s `Niche` items is inferred from this, not run |
| `univariant.rs` | `LayoutCalculator::univariant`, `univariant_biased` trusted on its contract | verified, one part per goal (`THRUST_SPLIT_GOALS`), with the predicates its contracts pass on unchanged `#[thrust::opaque]`: `layout_pre`, which `univariant`'s body reveals, `fits_in_any_order`, `weighs`, `unsized_misplaced`, `some_field_niche` (layout.rs), `Primitive::size_in`, `FieldsShape::arbitrary_of`, `TargetDataLayout::pointer_space_ok`, `TargetDataLayout::pointer_size_is` (lib.rs); `univariant_biased`, `Primitive::size`, `layout()`, `pointer_size_in` and `pointer_align_in` reveal those they read (#132) |
| `univariant_biased.rs` | `LayoutCalculator::univariant_biased`, with the field loop in `place_fields` (rewrites.md R19) and `univariant_biased_place` (the `place_fields` call, the size check and the `Ok` of the layout) taken on their contracts, which the `place_fields.rs` and `univariant_biased_place.rs` roots verify, `univariant_biased_finish` (the code after the size check, with a block contract on the backend representation), `arbitrary_parts` of layout.rs (the match on a scalar pair's fields) | verified under its fallback, each goal on its own, its functional contract taken on `univariant_biased_place` (below) (`THRUST_SPLIT_GOALS`, `THRUST_CALL_RESULT_DIRECT`): no `assume!` (the `requires` at calls, including `Map::new`'s for `largest_niche_size` at layout.rs 1201, the unreachable `panic!` arm after `scalar_pair`, the alignment key's `wf_in`, and the goals above are proved), and no trusted helper; `arbitrary_parts`, `iter_enumerated_trusted` of `thrust/iter.rs` and the lemma `fields_ok_of_layout_pre` are checked against their contracts. Its postcondition is one opaque predicate, `univariant_biased_post`, the conjunction of the nine conjuncts `univariant` reads, which `univariant_biased_place` and `univariant` reveal; it rests on `univariant_biased_place`'s contract, which ensures the same predicate under `order_ok`, which the root proves at the call. What the root checks of `univariant_biased` is the code before the call (the field order, the sort keys and that the order is a permutation), and `univariant_biased_finish`, whose `requires` that `offsets` has as many entries as the fields `univariant_biased_place`'s body establishes: `univariant_biased` ends with the call of `univariant_biased_place`, so its goal reads the callee's postcondition through one unknown, which the solver answers for the one atom and not for the nine conjuncts. With fptprove develop e74f0750b8 at 300 s a part, one at a time, 4 CPUs and 8 GB per container, the ui test passes (37 min wall, one run, machine load about 10 to 15 with other solvers beside it). With fptprove 8cc32e67f (cvc5 1.4.1), six at a time, the root's 132 parts (before `arbitrary_parts` was selected) were `sat` in one of two runs; in the other, part 26 (`IndexSlice::iter`'s goal cone, 45 s alone) exceeded 300 s with six at once |
| `univariant_biased_place.rs` | `LayoutCalculator::univariant_biased_place` (rewrites.md R24: the `place_fields` call, the size check and the `Ok` of the layout) against the contract `univariant_biased.rs` takes it on, and the lemmas it uses: `fields_ok_of_layout_pre`, which `univariant_biased.rs` also checks, and `niche_ends_by_unfold`, `pack_lowers`, `weighs_bound_of_unfolded`, `arbitrary_of_of_order_ok` and `univariant_biased_post_of_conjuncts`, which no other root checks; `place_fields`, `univariant_biased_finish` and the other lemmas trusted on their contracts, which the place_fields, univariant_biased, place_field and weights roots verify | verified under its fallback, each goal on its own (`THRUST_SPLIT_GOALS`, `THRUST_CALL_RESULT_DIRECT`): without the fallback, with fptprove fbbddb1db at 60 s, parts 98 and 107 of 145 get no answer, the `proof_assert!` that the size is below the object size bound after the size check and the `requires` of `univariant_biased_post_of_conjuncts` at the `Ok` return, which read the results of the calls of `place_fields` and `univariant_biased_finish`; with fptprove fbbddb1db at 300 s a part, four at a time (4 CPUs, 16 GB), the ui test passes (4 min wall, one run); at 60 s 144 of its 145 parts are `sat`, and part 87 (`place_fields`' `requires` that the offset is at most 2^62) is `sat` in 56 s alone. Proof steps: the bounds from the prefix, the `repr` alignment and `place_fields`' growth up to `weighs` (`proof_assert!`s and the lemmas `pack_lowers`, `aligned_within`, `niche_ends_by_unfold`, `weighs_bound_of_unfolded`, `arbitrary_of_of_order_ok`), the postcondition at each of the three returns from its conjuncts (`univariant_biased_post_of_conjuncts`), and a `match` in place of `?` at `place_fields`' `Err`: the solver does not carry these facts across the joins and the call of `place_fields` to the postcondition within 300 s without them |
| `place_field.rs` | `LayoutCalculator::place_field`, the field loop's body after the unsized checks (rewrites.md R18), with block contracts on the padding and the alignment and on the write of the offset, its helper `offer_niche` (the niche choice), and the lemmas `pow2_mono`, `bytes_within`, `shl_is_pow2`, `pow2_pos`, `aligned_within`, `niche_ends_later`, `niche_sized` and `no_niche_ends_by` | verified, each goal on its own (`THRUST_SPLIT_GOALS`) |
| `weights.rs` | `tests/lib/index_weight.rs` (the library's weighted counting lemmas) and `thrust/weights.rs` (two items over an `IndexVec`'s entries): the weighted counting lemmas, ending in `weight_at_le` (the subset-sum bound: the entries of a non-negative weight sequence at the indices of two lists that hold no index twice, in each and between them, all below `n`, sum to at most the first `n` entries) and its one-list case `weight_at_le_distinct`, the bound that `BitIter`'s `produces` (its yielded indices are pairwise distinct) feeds, `weight_at_nonneg`, and `weight_at_common_prefix` (a list's weights at the entries it shares with a shorter list sum as the shorter list's do, which `promote_locals`' loop reads at each push) | its goals that differ from those of develop aafab39a (27) are `sat` with fptprove d733499b6 at 60 s (each on its own, `THRUST_SPLIT_GOALS`, 4 CPUs, 16 GB), the others as before; its fail twin is `weight_at_le_distinct` with the proof of `weight_at_le` and without its requirement that no index occurs twice (`--cfg thrust_weights_fail`), of whose goals part 81 is `unsat` (10 s) |
| `selection_weights.rs` | `thrust/selection_weights.rs`: the locals of a selection `vf[f[0]], ...` (as `counts::selection_of` holds the entries of a variant that are Assigned to it) as a list (`sel_list`, `sel_list_nth`), distinct and of the selection's class when `vf` holds no local of that class twice (`sel_list_distinct`): what `layout()`'s `selection_weight_bound` (layout.rs) takes at every selection, by a quantified use, to bound the selection's weight with `weights::weight_at_le` | its goals are `sat` with fptprove d733499b6 at 60 s (each on its own, `THRUST_SPLIT_GOALS`, 4 CPUs, 16 GB), and so are the changed goals of `layout.rs` that use them; its fail twin (`--cfg thrust_selection_weights_fail`) has two lemmas, each refuted (`unsat`): `sel_list_nth` with a length one too large and without its ensures on the entries (that ensures holds, and the solver gives it no answer, which the twin's test would report as an error it does not expect), and `sel_list_distinct` with the same local at two selected positions (`f = [0, 1]`), the pointwise facts of `sel_list_nth` as requires in place of its call, since the solver gives the refutation no answer through the call's quantified ensures |
| `place_fields.rs` | `LayoutCalculator::place_fields`, `univariant_biased`'s field loop (rewrites.md R19), with its invariant over the loop's history, block contracts on the unsized check and on the lemma steps of the loop body, and the lemmas it uses: `niche_sized` and `no_niche_ends_by`, which `place_field.rs` also checks, and `field_wf_of_fields_ok`, `weight_at_le_of_order_ok`, `field_weight_is`, `none_misplaced_of_placed`, `end_niche_of_placed` and `weights_nonneg`, which no other root checks; `BackendRepr::is_unsized` and `LayoutData::is_unsized`, whose contracts state their bodies and which `values.rs` checks, `place_field`, `pow2_pos` (checked by `place_field.rs`), the lemmas of `weights.rs` and `weight_seq_nth` (checked by `layout.rs`) trusted on their contracts | verified, each goal on its own (`THRUST_SPLIT_GOALS`): with fptprove fbbddb1db at 300 s a part, one at a time (4 CPUs, 16 GB), the ui test passes (12 min wall, machine load 15 to 40) in one of two runs; in the other, at load about 20, part 102 of 213 (the invariant's offset bound) exceeded 300 s, and it is `sat` in 50 s alone. Two proof steps: the unsized check under a block contract, followed by `?` (without it the join of the check's branches is one unknown over the loop body's live variables, and the loop's facts do not reach the call of `place_field` within 300 s), and the `proof_assert!` of the offset bound before the call of `place_field`, which the solver does not derive for the `SizeOverflow` conjunct at the call's error return. Its fail twin is not refuted: its target part gets no answer at 300 s with fptprove 4eb179d50 and fbbddb1db (fptprove thrust-benchmarks `unsolved/place_fields_fail_twin_2026-12-12/`) |
| `eligibility.rs` | `coroutine_saved_local_eligibility`, whose writes to `assignments` have block contracts | verified, each goal on its own (`THRUST_SPLIT_GOALS`) |
| `layout.rs` | `layout()`, its helpers and lemmas in `coroutine.rs`, the adapters of `thrust/iter.rs`, and the lemmas of `thrust/counts.rs` that take the per-variant `Map` and `Filter` (`filter_count`, `filter_yields_below`, `filter_selects`, `filter_selects_all`, `filter_covers_passed`, `filter_rejects_rest`, `map_count_exact`, `map_selected_entries`), `IterEnumerated::yields_last`, the lemmas of `thrust/selection_weights.rs`, and the weight lemmas of layout.rs (`selection_weight_bound`, `weight_seq_len`, `weight_seq_len_of`, `weight_seq_nth`, `weight_seq_nonneg`, `weight_seq_sum_nonneg`, `weight_total_push`, `weight_total_of_list`, `weight_seq_push_prefix`, `sum_first_push_prefix`, `sum_first_push_prefix_all`) and `weighs_always_sized_of`; the lemmas of `thrust/lemmas.rs`, the other lemmas of `thrust/counts.rs`, the lemmas of `thrust/weights.rs` (checked by `weights.rs`) and the count lemmas of `coroutine.rs` assumed | no `assume!`: `Map::new`'s precondition over the variants is a `proof_assert!` after `Map::preservation_inv_of_stable_closure`, whose new parts are `sat` with fptprove d441626f5e and cvc5 1.4.1 at 300 s; `selection_weight_bound` (`#[thrust::split_goals]`) is proved in `proof_assert!` steps (the verdicts of its parts are below); the per-variant closure's `requires` also covers the atom `variant_weights_ok`, which `layout()` proves by `proof_assert!` before the call; `promote_locals` returns `picked`, the promoted locals, a proof aid that only `layout()` reads (the case study's rewrite record R15); the prefix's `fits_in_any_order` is proved by `prefix_fits_in_any_order` from `promote_locals`' weight bound, and each variant's `variant_fits_wf` by the per-variant closure (`variant_fits_of_atoms` from the closure's atom `variant_weights_ok`, with `selection_weight_bound` of `thrust/selection_weights.rs` and `variant_fits_of_weights`), which rest on the loop of `promote_locals` (whose invariant carries the premises its exit goals read; two of its back-edge goals, `produces` and `distinct`, have proof steps before them, `proof_assert!`s and the lemma `distinct_after_push`) and the body of `variant_fits_of_weights` (steps by `weighs_always_sized_of` and two `proof_assert!`s). With fptprove e74f0750b, without cvc5, at 8910ce0e, with `Map::new`'s precondition assumed by a wrapper, its 401 parts are `sat` (`THRUST_UI_CASE_STUDY=1`, 16 GB a part); at f904d5bf, with it assumed at the call and before the pair proof, the ui test passes at the header's limit of that commit, 120 s a part (the header now sets 300 s) (44 min wall, one run). With fptprove 1614fc318 (no cvc5), at 300 s a part, eight parts at a time, 2 CPUs and 6 GB, at fork 71621af7 (this change before it met #425), the 34 parts of `layout.rs` whose goal comes from `promote_locals` and the 25 from `selection_weight_bound` are all `sat` (within 48 s and 43 s). This tree is not run end to end. The goals hold under assumptions not all shown to leave their paths reachable (above); its fail twin is refuted (four goals of `combine_offsets`' closure `unsat`). `layout_proofs_need_premises.rs` is the vacuity twin of the two proofs that replaced the prefix's and the variants' `assume!`s (`--cfg thrust_layout_proofs_fail`, `ignore-on-host`): it gives `repr` an alignment, which falsifies the premise `(*repr).align == None` of both calls, so a refutation shows their context is not contradictory. With fptprove 16064279f, 2 CPUs and 6 GB a part, `layout()`'s 13 parts at the two calls (parts 777 to 779 and 794 to 803 of the 1204 of its emission) give 11 `sat` within 60 s and no answer at 300 s for the calls' goals (parts 779 and 802); none is `unsat`, so the twin does not yet show the proofs non-vacuous. The per-variant closure's `requires` at every variant and closure state the map reaches (the variants' `Map`'s `inv`) is the `proof_assert!` at the call (the `collect` over the variants takes it from `Map::new`'s `ensures`) |
| `lemmas.rs` | the counting lemmas of `tests/lib/index_count.rs` (the library, over any `IndexSeq`) and `thrust/lemmas.rs` (`permutation_split_le`, `distinct_of_injective` and the `IndexSeq` impl of an `IndexVec<u32, I>`): the permutation split that `layout()` uses and its upper bound (`permutation_split_le`), and the pigeonhole principle (`every_index_occurs`) that `univariant_biased` uses | verified |
| `counts.rs` | the count of a variant's fields, `thrust/counts.rs`, which `layout()`'s per-variant closure uses (the count), and `coroutine.rs`'s `ones_assigned_disjoint`, `ones_step` and `card_ones` (the ineligible set and the locals Assigned to one variant are at most the locals) | verified, each goal on its own (`THRUST_SPLIT_GOALS`): all 416 parts are `sat` with fptprove e74f0750b at 300 s, one at a time, in 1096 s; the lemmas over the per-variant `Map` and `Filter` are in this root and `layout.rs` checks the `ensures` of `filter_count`, `map_count_exact` and `map_selected_entries` with a `proof_assert!`; its fail twin is refuted: `map_bound_unordered`, `acc_bound_repeated` and `acc_bound_strict` are `unsat`, `filter_yields_below_strict` times out |
| `filter.rs` | `thrust/iter.rs`'s `Filter`, which `layout()` calls: its `next` against the contract that the item it returns is the last the inner iterator produced, and its `IteratorSpec` laws | verified, each goal on its own (`THRUST_SPLIT_GOALS`) |

The roots that are not drafts answer over the module tree in the ui suite; the states of the
drafts are those of the single-file stage files.

The case study's iterators (`IdxRange`, `WordIter`, `BitIter`, `IterEnumerated`) and the adapters
of `thrust/iter.rs` implement std's `Iterator` and std.rs's `IteratorSpec`; `IndexSlice::iter`
returns std's `slice::Iter`, as rustc's does; `next` of
`IdxRange`, `WordIter` and `BitIter` carries a contract of its own, which refines the trait's.
The probes keep their own copy of Creusot's iterator trait, except `probes/field_closures.rs`,
which uses std.rs's `IteratorSpec` and copies of the adapters of `thrust/iter.rs`.

A field's weight (its size and twice its alignment's bytes) is `Weighted::weight_of` of the field
(layout.rs), a total logic function that the trait declares without a body, as Creusot's `View::view`
and a Verus trait `spec fn` are. `weight` of a field list is the sum of `weight_seq`, so it has no
existential over a sequence to give a witness for. Its meaning comes from `deref_functional` (`deref_unique` and the opaque `weight_graph`), which
`layout()`, `univariant` and the field loop require: `weight_of` of a value is the weight of every
layout `post!` of `deref` allows for it, and is non-negative; the proofs that read weights (`layout()`,
`promote_locals`, `variant_weights_ok_of`, `variant_fits_of_atoms`) reveal `weight_graph`, and the others see it as one symbol. No root instantiates `F`, so no root
discharges it; a real field type satisfies it (rustc's `Layout`, which dereferences to an interned
`&LayoutData`, with `weight_of` the weight of that referent). `probes/weight_sum_of_push.rs`
and its fail twin show the pattern on a small example: the weight of a pushed list follows by unfolding.

`probes/` holds one small pass/fail pair per language feature the stages rely on (a `forall` over a
`Vec`, nested `Vec`s, an enum payload equality, an `Option` existential, a generic predicate in a
free function, the layout a generic `Deref` gives through `post!` and the requirement that its
`deref` is a function (`deref_functional`), the local `u64::wrapping_add` spec on a wrapping and
a small sum, a nested field, a `forall` in an invariant, the enumerate position over a bit-set iterator staying below the domain size, the length that the local `extend_from` and `collect_wrapped` give from the items the iterator produced, through the local `Map` and `Filter` adapters of layout.rs (rewrites.md R8), the closure precondition `Map` requires on every yielded item, and `max` through a `PartialOrdSpec` that states a struct's derived order), `probes/field_closures.rs`, `univariant_biased`'s closures over the fields (the two `Map`s over the fields without the tail and the `Filter` of the non-ZST fields over `iter_enumerated`, whose items index the offsets and give the scalars paired), with `Filter::next` stating that the item it returns is the inner iterator's, as `thrust/iter.rs`'s `Filter` now does, `probes/layout_call_site.rs`, one instance of rustc's call site (two saved locals) satisfying the dimension, matrix well-formedness and index conjuncts of `layout()`'s precondition, and `probes/permutation_split.rs`, `layout()`'s split of univariant's memory order over a generic `FieldIdx` with the counting lemmas of `tests/lib/index_count.rs` over `Vec` (an `IndexSeq` impl), which the `lemmas.rs` root verifies in place, `probes/sort_permutation.rs`, `univariant_biased`'s two `sort_by_key` calls on the first `end` entries of the identity memory order, whose result is a permutation of the fields (`arbitrary_of`) that `invert_bijective_mapping` takes, with written contracts (`closure!`) on the key closures and `alignment_group_key`, and `probes/call_result_chain.rs`, the path of `univariant_biased` from `data_layout()` to `obj_size_bound()` that places the fields, whose requirements on the data layout pass through every call result's unknown (issue #163): it verifies with the loop's invariant written and its body in `place_field`, a function with a checked contract; and `probes/size_arithmetic.rs`, the size arithmetic of `univariant_biased` (`align_to`, `checked_add` against the object size bound, the niche's move by the field's offset) with its own copies of the contracts that the case study's `Align::bytes`, `Size::align_to`, `obj_size_bound` and `Size::checked_add` state, a draft in which 11 goals get no answer, among them `offer_niche`'s `requires` of `niche.offset += offset` and the step of the lemma `sum_first_mono`; its fail twin, which verifies only `field_niche_placed`, is refuted without the niche offset's bound. `probes/nested_vec.rs`'s fail twin is
not refuted under native sequences.
