//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The twin of `pass/logic_fns/logic_fn_seq_elem_facts.rs`: only `0 <=` is known of an element's
// field.
use thrust_macros::{ensures, logic};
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

#[logic]
fn same(x: Layout) -> Layout {
    x
}

#[ensures(
    *result == same(*l)
    && forall(|s: Seq<Pair>, i: Int| s == (*result).sizes && 0 <= i && i < s.len() ==> s[i].0 >= 1)
)]
fn get(l: &Layout) -> &Layout {
    l
}

fn main() {}
