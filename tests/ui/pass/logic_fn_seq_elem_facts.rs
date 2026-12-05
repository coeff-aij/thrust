//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A logic function's value has the facts of its result type but for those of the elements of
// sequences, which its definition's quantifier-free domain cannot require of its argument: the
// identity `same` is accepted, and `get`'s result, a binding, still has them.
use thrust_models::forall;
use thrust_models::model::{Int, Seq};
use thrust_models::Model;

impl Model for Pair {
    type Ty = Self;
}

#[derive(PartialEq)]
struct Pair(u64, u64);

impl Model for Layout {
    type Ty = Self;
}

#[derive(PartialEq)]
struct Layout {
    sizes: Vec<Pair>,
}

#[thrust_macros::logic]
fn same(x: Layout) -> Layout {
    x
}

#[thrust_macros::ensures(*result == same(*l)
    && forall(|s: Seq<Pair>, i: Int|
        !(s == (*result).sizes && 0 <= i && i < s.len()) || s[i].0 >= 0))]
fn get(l: &Layout) -> &Layout {
    l
}

fn main() {}
