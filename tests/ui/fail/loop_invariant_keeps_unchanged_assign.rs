//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A loop with a written invariant keeps what held on entry only of the variables it does not
// change. Fail twin of `loop_invariant_keeps_unchanged.rs`: the loop assigns `k`, so `k == 2 * n`
// from before the loop does not hold after it.

#[thrust_macros::requires(n >= 1)]
#[thrust_macros::ensures(result == 2 * n)]
fn f(n: i64) -> i64 {
    let mut k = 2 * n;
    let mut i = 0_i64;
    while i < n {
        thrust_macros::invariant!(|i: i64| 0 <= i);
        k = k + 1;
        i += 1;
    }
    k
}

fn main() {}
