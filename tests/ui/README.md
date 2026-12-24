# The ui tests

`pass/` holds the programs Thrust accepts, `fail/` those it refutes or rejects. Both sides have
the same directories, one per feature, and a pair of tests has the same path under each. A test
belongs to the feature whose handling it checks, not to every feature it uses; when two fit, take
the more specific one. No test lies directly in `pass/` or `fail/`.

| directory | what its tests check |
| --- | --- |
| `basics` | programs verified without annotations: calls, recursion, branches |
| `contracts` | `requires`/`ensures` and refinement types (`param`, `ret`, `sig`): where they may be written, what a parameter and `result` denote, `impl Trait` arguments, the `context` attribute |
| `formulas` | the formula language: operators, `if` and `match`, equality, quantifiers, `witness!`, `choose!`, types without a model |
| `predicates` | `predicate` functions: calls, `inline`, `derived` (inferred by the solver, [notes](pass/predicates/derived.md)), `#[thrust::opaque]` and `reveal`, raw SMT-LIB2 bodies |
| `logic_fns` | `logic` functions and lemmas: recursion and `variant`, facts of the result type, induction, `use_lemma!` |
| `ghost` | `Ghost` values and `ghost!` |
| `assertions` | `proof_assert!`, `assume!`, and how their formulas find the variables in scope |
| `loop_invariants` | `invariant!`, `partial_invariant!`, `old!`, loops whose invariant is inferred |
| `block_contracts` | `block_contract!` and its attributes |
| `closures` | contracts of closures (written, inferred, as attributes), captures, `pre!` and `post!` of a closure |
| `closure_state` | the state of an `FnMut` closure between calls: `hist_inv!` ([inferring it](pass/closure_state/hist_inv_infer.md)), generic code over `FnMut` |
| `fn_items_and_pointers` | function items as closure arguments, function pointers |
| `generics` | generic functions (contract, inference, instances), const generics, associated consts |
| `traits` | contracts, predicates, logic functions and laws of traits, at impls and type parameters; specialization |
| `dyn_trait` | trait objects: calls, coercions, the invariant of the packed value |
| `extern_specs` | `extern_spec_fn`: the function and the instances a specification covers; functions without one |
| `trust` | which functions are checked and what is assumed of the others: `trusted`, `callable`, `unreachable`, `THRUST_VERIFY_ONLY`, `THRUST_CHECK_UNCALLED_FNS` |
| `type_invariant` | the `Invariant` trait: where it is assumed and where it is checked |
| `integers` | integer types and `char`: ranges, casts, overflow, division, bit operations |
| `adts` | structs, enums, `Box`, constants and statics, models of types, derived impls |
| `borrows` | `&mut` and prophecies: reborrows, two-phase borrows, moves out of places, destructors |
| `sequences` | arrays, slices, `Vec` and the `Seq` model: indexing, patterns, methods |
| `iterators` | `for` loops and std iterators: `IteratorSpec`, adapters, consumers |
| `std_specs` | the other functions `std.rs` specifies: `Option`, `Result`, `mem`, `?`, panics; bodies of std checked against their specifications |
| `spec_style` | the specification style lints |
| `creusot` | ports of Creusot's iterator benchmark ([README](pass/creusot/README.md)) |
| `paper` | the examples of the paper ([README](pass/paper/README.md)) |
| `rustc_coroutine` | the case study: roots, their twins and probes ([README](pass/rustc_coroutine/README.md)) |

## The representative tests

`representative.txt` lists the tests CI runs on a pull request; all but the case study run after
the merge. They were chosen by coverage: together they run every region of Thrust's code that any
test runs outside the case study and the tests marked `// slow:`. Each directory has at least one
pair in the list.

Add a pair when it runs code that no listed test runs, such as that of a new annotation. To run the listed tests with the solvers:

```console
$ cargo test --test ui -- $(cat tests/ui/representative.txt)
```
