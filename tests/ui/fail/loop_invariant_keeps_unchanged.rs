//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A loop with a written invariant keeps what held on entry only of the variables it does not
// change. Fail twin: the inner loop changes `k` through a mutable borrow, so `k == 2 * n` from
// before the loops does not hold after them.

#[thrust_macros::ensures(!x == *x + 1)]
fn bump(x: &mut i64) {
    *x += 1;
}

#[thrust_macros::requires(n >= 1)]
#[thrust_macros::ensures(result == 2 * n)]
fn f(n: i64) -> i64 {
    let mut k = 2 * n;
    let mut i = 0_i64;
    while i < n {
        thrust_macros::invariant!(|i: i64| 0 <= i);
        let mut j = 0_i64;
        while j < 1 {
            thrust_macros::invariant!(|j: i64| 0 <= j);
            bump(&mut k);
            j += 1;
        }
        i += 1;
    }
    k
}

fn main() {}
