//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A loop with a written invariant keeps what held on entry of the variables it does not change:
// `k`, set before the loops and only read in them, keeps `k == 2 * n` without either invariant
// naming it, and the inner loop keeps the outer invariant's `0 <= i`, as it does not change `i`.

#[thrust_macros::requires(n >= 1)]
#[thrust_macros::ensures(result == 2 * n)]
fn f(n: i64) -> i64 {
    let k = 2 * n;
    let mut i = 0_i64;
    while i < n {
        thrust_macros::invariant!(|i: i64| 0 <= i);
        let mut j = 0_i64;
        while j < k {
            thrust_macros::invariant!(|j: i64| 0 <= j);
            j += 1;
        }
        i += 1;
    }
    k
}

fn main() {}
