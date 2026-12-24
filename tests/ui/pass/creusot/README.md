# Creusot benchmark cases

Cases from the Creusot artifact's iterator benchmark, each verified with a specification
equivalent to Creusot's, `empty.rs`, `once.rs`, `repeat.rs`, `zip.rs`, `cloned.rs`, `copied.rs`, `enumerate.rs`,
`collect_creusot.rs` and `filter_creusot.rs` (Creusot's `examples/iterators/` cases that had no port;
`zip.rs`, `collect_creusot.rs` and `filter_creusot.rs` drop Creusot's `resolve` of a generic value,
fork #156; each header lists its other differences), plus nine additions with no Creusot counterpart (`take_count.rs`,
`fold.rs`, `try_fold.rs`, `find.rs`, `filter.rs`, and the forms of the last four generic in the
iterator and the closure, in `generic/`). `<file>.rs` is the pass side;
`tests/ui/fail/creusot/<file>.rs` is its fail twin (two extra fail-only files:
`collect_for_contract.rs` and `extend_for_contract.rs` break the postcondition of `collect` and
`extend` themselves, where the twins of `collect_for.rs` and `extend_for.rs` break the client's
assertion).

`range.rs`, `take.rs`, `skip.rs`, `fuse_produces.rs`, `map.rs`, `map_ext.rs` and `iter_mut.rs` are
Creusot's code (3620de437) with only the rewrites Thrust needs (`skip.rs`'s `next` has the control
flow of the 2022 artifact), without `main`, and share one file,
`auxiliary/common.rs`, through `#[path = "auxiliary/common.rs"] mod common;`, as Creusot's cases
share `common.rs` (the ui harness does not run files under `auxiliary/`). As in Creusot's
`common.rs`, its `produces_refl` has no premise. Every other file in the `produces` form repeats
one trait block, whose `produces_refl` requires the impl's `invariant` (`counter_creusot.rs`'s
pass test is Unsat without it), Creusot's `common.rs` in Thrust syntax:
the predicates, the laws `produces_refl` and `produces_trans` in concatenation form (the latter
without Creusot's invariant premises, which a Thrust loop head cannot supply for its entry state),
`invariant` defaulting to `true`, and `next` with Creusot's contract. Each law has a default empty
body in the trait, and Thrust checks it at every impl that does not write it, where Creusot restates
it in each impl with an empty body; no impl writes a proof of its own, and no case calls a lemma,
except `counter_creusot_lemma.rs`, whose `Map` impl proves `produces_trans` by lemmas
(`fuse_produces_result.rs` declares its trait's laws without a default and restates them per impl
with empty bodies, as Creusot does). The step-form files repeat theirs in the same layout. A case that needs `collect` adds it to its copy after `next`.

| file | Creusot benchmark file | form |
| --- | --- | --- |
| `range.rs` | `examples/iterators/01_range.rs` (3620de437) | `produces` |
| `take.rs` | `examples/iterators/16_take.rs` (3620de437) | `produces` |
| `skip.rs` | `examples/iterators/04_skip.rs` (3620de437), `next` in the control flow of the 2022 artifact's `iterators/skip.rs` | `produces`, concatenated |
| `fuse_produces.rs` | the current Creusot's `examples/iterators/07_fuse.rs` (3620de437) | `produces` + `FusedIterator::is_fused` with its state `Option<I>` and its `completed` and `produces` |
| `fuse_produces_result.rs` | `iterators/fuse.rs` | `produces` + `FusedIterator::is_fused` with Creusot's state `Result<I, Ghost<I>>`; `next` keeps `iter` live past the ghost of the exhausted iterator, as Creusot's `ghost! { *iter }` reads it |
| `map.rs` | `examples/iterators/05_map.rs` (3620de437) | `produces` over an `FnMut` closure with the chain `fs` of closure states and `hist_inv!`, both laws inherited with no lemma, fully checked |
| `iter_mut.rs` | the current Creusot's `examples/iterators/02_iter_mut.rs` (3620de437) | `produces` over Creusot's `IterMut { inner: &mut [T] }`, whose `next` (`split_off_first_mut`) is checked, Creusot's constructor `iter_mut(v)` (`IterMut { inner: &mut v[..] }`, with its type invariant, which needs std.rs's length-keeping `IndexMut`); 02's `all_zero` client over this `IterMut` is not ported, and `all_zero.rs` states its property over std's `slice::IterMut` |
| `collect.rs` | `common.rs` (`collect` / `FromIterator`) | `produces` |
| `all_zero.rs` | `examples/all_zero.rs` | a `for` loop over std's `slice::IterMut` through its `IteratorSpec` in std.rs, with Creusot's invariant over `produced` (as in `all_zero` of `examples/iterators/03_std_iterators.rs`, 3620de437) and what `iter_old` is, which Creusot keeps as a snapshot; Creusot's own `IterMut` and constructor are in `iter_mut.rs` |
| `decuple_range.rs` | `examples/decuple_range.rs` of the 2022 artifact | `produces`, positional property, fully checked: the artifact's code over std's `Range<u32>`, with `counter_creusot.rs`'s `MapInv` built by `map_inv`, `collect` trusted as creusot-std's is, and the artifact's `proof_assert!` |
| `skip_take.rs` | `skip_take` of `examples/iterators/03_std_iterators.rs` (3620de437) | Creusot's client over std's `take` and `skip` through std.rs's `IteratorSpec`, generic in `I`, with Creusot's `proof_assert!` |
| `counter_creusot.rs` | the current Creusot's `counter` in `examples/iterators/03_std_iterators.rs` (3620de437) | `produces` with Creusot's property over `v.iter()` of a `Vec<u32>` (`x == v`, `cnt == x.len()`), the closure's contract (the step, and the history fact as precondition and as postcondition on the entry state) written where Creusot takes it from the body, since `collect` is trusted as creusot-std's is and Thrust infers a closure's precondition only from callers it analyzes; `MapInv` built by `map_inv`, std's `slice::Iter` through its std.rs model, `MapInv` over an `FnMut` closure whose states are related by `hist_inv!` (Creusot's `hist_inv`), as in creusot-std's `std/iter/map_inv.rs` |
| `counter_creusot_lemma.rs` | `examples/counter.rs` | the form of `counter_creusot.rs` before `map_inv` and the trusted `collect`: `Map` built by its fields and a checked `FromIterator` loop, with the witnesses of `produces_trans` written as source-level lemmas (Creusot's session gives them by hand) |
| `map_ext.rs` | `examples/iterators/06_map_precond.rs` (3620de437) | `produces` with an existential input sequence, `MapInv`'s ghost history, over an `FnMut` closure with the chain `fs` and `hist_inv!` as `counter_creusot.rs` |
| `extend.rs` | `examples/extend.rs` of the 2022 artifact | `produces` with a local `Extend` trait; a debugging example, the benchmark's forms are `concat_vec.rs` and `extend_for.rs` |
| `collect_for.rs` | the current Creusot's `examples/iterators/08_collect_extend.rs` (3620de437), `collect` and `collect_example` | std.rs's `IteratorSpec`, a `for` loop whose invariant states the vector is `produced` |
| `concat_vec.rs` | `examples/extend.rs` of the 2022 artifact, `extend_index` | std's `Vec::extend` over `v2.into_iter()` under std.rs's contract of `Vec::extend` (Creusot's) |
| `extend_for.rs` | the current Creusot's `examples/iterators/08_collect_extend.rs` (3620de437), `extend` and `extend_index` | std.rs's `IteratorSpec`, a `for` loop whose invariant states the vector is its entry value followed by `produced` |
| `empty.rs` | `examples/iterators/09_empty.rs` (3620de437) | `produces` |
| `once.rs` | `examples/iterators/10_once.rs` (3620de437) | `produces` |
| `repeat.rs` | `examples/iterators/11_repeat.rs` (3620de437) | `produces` |
| `zip.rs` | `examples/iterators/12_zip.rs` (3620de437) | `produces`, without Creusot's `resolve` of the inner iterators' states |
| `cloned.rs` | `examples/iterators/13_cloned.rs` (3620de437) | `produces` over an inner iterator's items by reference |
| `copied.rs` | `examples/iterators/14_copied.rs` (3620de437) | `produces` over an inner iterator's items by reference |
| `enumerate.rs` | `examples/iterators/15_enumerate.rs` (3620de437) | `produces` with the constructor `enumerate` and its invariant |
| `collect_creusot.rs` | `examples/iterators/08_collect_extend.rs` (3620de437) | `produces`, without Creusot's `resolve` of a generic value |
| `filter_creusot.rs` | `examples/iterators/17_filter.rs` (3620de437) | `produces` with Creusot's monotone index map; slow (300 s) |
| `take_count.rs` | no counterpart | `produces`; an extra call site of `take.rs`'s `Take` |
| `fold.rs` | no counterpart | `produces`; a hand-written `fold` with a closure contract over the accumulator |
| `try_fold.rs` | no counterpart | `produces`; a hand-written `try_fold` that returns `None` on an early bound crossing |
| `find.rs` | no counterpart | `produces`; linear search over a `Range` |
| `filter.rs` | no counterpart | `produces`; collects a `Range`'s items above a bound |

Generic forms (`generic/`): `fold`, `try_fold`, `find` and `filter` generic in the iterator and an
`FnMut` closure, called at `Range`, each closure's contract stated for every closure state. `fold`
and `try_fold` relate no closure states by `hist_inv!`, so each is verified at the instance its
client makes (`Range` and a `closure!` of kind `Fn`), not over its type parameters (D34); `find`
and `filter` are verified over theirs. `<name>.rs` writes the loop invariant; `<name>_noinv.rs` is the same with every `invariant!` removed, left to
inference. Every `_noinv` pair but `filter_noinv.rs` verifies from fptprove `082cd295c` on;
`filter_noinv.rs`, whose loop has to carry the ghost chain of the `produces` form, gets no answer
within 300 s at fptprove `b9f9c9c05` and is ignored on the host.

| file | what |
| --- | --- |
| `fold.rs`, `fold_noinv.rs` | `fold` generic in `I: Iterator` and `F: FnMut` |
| `try_fold.rs`, `try_fold_noinv.rs` | `try_fold` generic in `I` and `F: FnMut` with `Option` as the `Try` type |
| `find.rs`, `find_noinv.rs` | `find` generic in `I` and a `P: FnMut` predicate taking the item by value |
| `filter.rs`, `filter_noinv.rs` | `filter` into a `Vec`, generic in `I` and `P: FnMut`, in the `produces` form: `iter` produced `s` and completed, and the result is the items of `s` the predicate's calls along `s` accepted, in order (Creusot's `Filter::produces`, with its index map) |

`generic/std/find.rs` writes `find` as std does: a call of `try_fold` with a closure `check` that
breaks with the first item the predicate accepts, so `try_fold` holds the only loop. As in std,
`check` takes `try_fold`'s accumulator `()`, the predicate takes `&I::Item`, and the result is
`break_value()`; the file header lists what still differs. `find` states std.rs's specification of
`Iterator::find` with the accepting state reachable from the first: on `None`, `iter` produced some
items and completed; on `Some(v)`, it produced some items and then `v`, which the predicate
accepted in a state reachable from its first (that it rejected the items before `v` is not
stated). `try_fold` states the same of a `Break`. Both
specifications relate closure states by `hist_inv!`, and `check`, which owns the predicate, states
its own relation through the predicate's in a `hist_inv` clause; it verifies from fptprove
`7d11252b2` on; its fail twin weakens `find`'s `ensures` to a predicate result of `false`.
`generic/std/find_noinv.rs` drops `try_fold`'s loop invariant. `generic/std/find_pre.rs` is the same without `find`'s `ensures`;
its fail twin drops `find`'s precondition on the predicate.

`generic/std/fold_map.rs`, `fold_mapinv.rs`, `try_fold_map.rs` and `try_fold_mapinv.rs` are std's
`Iterator::fold` and `Iterator::try_fold` with std's bodies (`try_fold` with `?`, the `Try` type
fixed to `Option<B>`, needing `THRUST_TRY_SPECS=1`), specified in the forms of Creusot's `Map`
(`map.rs`) and `MapInv` (`map_ext.rs`, the closure also receiving the ghost history of the items
before the current one): the closure states and accumulators along the produced items form a chain
of call postconditions, held in ghost variables across the loop, and the closure may be called at
every state the chain reaches. Each client folds the running maximum over `0..10` and derives a
property of the result from the chain. In `fold_map.rs` and `try_fold_map.rs` the closure's
postcondition says the result is the larger of its arguments, and the client asserts the result is
9 (`Some(9)`); in `fold_mapinv.rs` and `try_fold_mapinv.rs` it says the result is non-negative, and
the client asserts that bound. The fail twins assert a value the result does not take (10). The pass side of `try_fold_mapinv.rs` is ignored while the solver gives no
answer at 300 s.

`generic/std/advance_by.rs`, `advance_by_ghost.rs`, `extend_desugared.rs` and `vec_extend.rs` are
std's loops over std.rs's `IteratorSpec`, specified with Creusot's `produces` and `completed`; each
file's header gives the std function and what differs. `advance_by.rs` is the default
`Iterator::advance_by` (`spec_advance_by`, core) with std's body; `advance_by_ghost.rs` writes the
`is_none` test as a `match` and records the dropped items in a ghost sequence; `extend_desugared.rs`
is `Vec::extend_desugared` (alloc) with `push` for the capacity handling and a ghost sequence of the
items taken; `vec_extend.rs` is `Vec::extend` calling it through `into_iter` and `SpecExtend`'s
general impl, without std's `TrustedLen` and `vec::IntoIter` specializations. std runs the
`advance_by` loop only for unsized iterators; a `Sized` iterator takes a `try_fold` specialisation,
so these two verify the fallback loop. `advance_by_ghost.rs` is kept to compare an explicit ghost
witness with the existential the invariant of `advance_by.rs` infers. The fail twins return an error
one too small (`advance_by*`) or discard each item (`extend_desugared`, `vec_extend`).

`generic/count_items.rs`, `generic/zero_all.rs` and `generic/inc_max_repeat.rs` are generic forms of
Creusot's iterator loops `slice_iter`, `vec_iter`, `sum_range`, `all_zero`
(`examples/iterators/03_std_iterators.rs`) and `inc_max_repeat` (`tests/should_succeed/rusthorn/`,
3620de437), derived from them and not Creusot's code: the loop is a function over
`I: IteratorSpec` whose contract is stated through `produces` and `completed`, and the concrete
loop is a client calling it at `slice::Iter`, `&Vec`'s iterator, `Range<isize>`, `slice::IterMut`
or `Range<u32>`, with Creusot's precondition and postcondition.

- `*_noinv.rs` drops the loop's `invariant!`; the invariant is inferred.
- The fail twins break a client's postcondition (`count_items.rs`), write 1 instead of 0
  (`zero_all.rs`) or assert one more than the property (`inc_max_repeat.rs`).
- Thrust's default mode treats integers as mathematical integers (an unsigned value is only
  assumed non-negative; the range of a Rust integer type is assumed only under `THRUST_CHECK_OVERFLOW`,
  see the top-level README). The contracts here are over those integers, so the overflow freedom
  that Creusot proves in `inc_max_repeat` with its `<= 1_000_000 + produced.len()` invariant is
  not proved.
- `sum_range` returns `usize` where Creusot returns `isize`: the cast makes the goal time out at
  60 s.

Every case's probe programs are drafts,
not yet verified or superseded by the files above: see [drafts/creusot/README.md](../../../../drafts/creusot/README.md).
