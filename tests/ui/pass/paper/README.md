# The paper's program examples

Each test is a program printed in the Thrust paper (thrust-research, `fse2027/paper/sections/`),
named after its figure (the table below gives each label). The comment at the top of each test lists what differs from the
printed text: what the paper abbreviates (attribute paths, `#[thrust_macros::context]`, `Model`
impls and derives, imports, a `main`, definitions printed in another figure) and, where the
printed text is not valid Rust or Thrust, the closest change that makes it so. No test adds a
specification, a loop invariant or a closure contract to what is printed. Each has a fail twin of
the same name under `tests/ui/fail/paper/`; that of `concrete.rs` is the failing postcondition
Section 2 names.

| Test | Figure | Source file |
|---|---|---|
| `concrete.rs` | `fig:concrete` (`Range::next`, `count`) | `02-one-example.tex` |
| `simple_loop.rs` | `fig:simple-loop` (trait `A`, generic `target`) | `03-generics.tex` |
| `call_sites_full.rs` | `fig:call-sites`, `fig:call-sites-full` (`Pos`, `Neg`, `client`) | `03-generics.tex`, `generics-full.tex` |
| `option_map.rs` | `fig:option-map` (generic `all`, loop invariant inferred) | `04-beyond-chc.tex` |
| `closure_call_site.rs` | `fig:closure-call-site` (`client` of `all` on an unannotated closure) | `04-beyond-chc.tex` |
| `first_some.rs` | `fig:first-some` (`first_some`, `parse`) | `generics-full.tex` |
| `compose.rs` | `fig:compose` (`compose`, `client`) | `generics-full.tex` |
| `law.rs` | `fig:law` (trait `Le`, its law `le_trans`) | `iterator-full.tex` |
| `iterator_range_full.rs` | `fig:iterator-full` (abbreviated as `fig:iterator`), `fig:iterator:range-full` | `04-beyond-chc.tex`, `iterator-full.tex` |
| `map_full.rs` | `fig:map-full:auxiliary`, `fig:map-full:iterator` (abbreviated as `fig:map`) | `04-beyond-chc.tex`, `iterator-full.tex` |
