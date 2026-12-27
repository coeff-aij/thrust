//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/traits/ghost_int_beside_ghost_array.rs`: `k - 1` is no `usize` at `k == 0`. The ghost
// `g` has not the length of its type, which is asked where a ghost is made and not of what `convert`
// returns, so the check of the integer may not assume it.

use thrust_macros::{ensures, ghost, requires};
use thrust_models::{model::Seq, Ghost, Model};

#[requires(true)]
#[ensures(result == g)]
fn convert<T: Model, V: Model<Ty = <T as Model>::Ty>>(g: Ghost<T>) -> Ghost<V> {
    ghost!(|g: Ghost<T>| -> V { g })
}

fn main() {
    let v: Ghost<Vec<i64>> = ghost!(|| -> Vec<i64> { Seq::empty() });
    let g = convert::<Vec<i64>, [i64; 2]>(v);
    let k = 0usize;
    let _pair: Ghost<(usize, [i64; 2])> =
        ghost!(|g: Ghost<[i64; 2]>, k: usize| -> (usize, [i64; 2]) { (k - 1, g) });
    assert!(k == 1);
}
