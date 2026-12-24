//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The twin of `pass/logic_fns/logic_fn_seq_elem_facts_from_args.rs`: the elements of `repeat(x, k)`
// have their facts only where those of `x` do, and a quantified `x` has none.
use layouts::repeat;
use thrust_macros::ensures;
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

mod layouts {
    use thrust_macros::{logic, variant};
    use super::Layout;

    #[variant(n)]
    #[logic]
    #[thrust::opaque]
    pub fn repeat(x: Layout, n: i64) -> Layout {
        if n <= 0 { x } else { repeat(x, n - 1) }
    }
}

#[ensures(forall(|x: Layout, s: Seq<Pair>, i: Int|
    s == repeat(x, k).sizes && 0 <= i && i < s.len() ==> s[i].0 >= 0))]
fn get(k: i64) {}

fn main() {}
