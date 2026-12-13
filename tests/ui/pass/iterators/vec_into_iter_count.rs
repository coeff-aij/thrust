//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `vec::IntoIter` at a type parameter element type: the consuming `into_iter`, which starts at
// position 0 over the sequence the vector held. The vector is gone by the loop header, so the
// invariant names its entry value through `FnParam` rather than the parameter itself.
use std::vec::IntoIter;
use thrust_macros::{ensures, requires};
use thrust_models::FnParam;
#[requires(v.len() >= 0)]
#[ensures(result == v.len())]
fn count<T>(v: Vec<T>) -> usize
{
    let mut it = v.into_iter();
    let mut n = 0;
    while let Some(_x) = it.next() {
        thrust_macros::invariant!(|it: IntoIter<T>, n: usize, v: FnParam<Vec<T>>|
            it.0 == v.at_entry() && n == it.1 && it.1 <= it.0.len());
        n = n + 1;
    }
    n
}

fn main() {}
