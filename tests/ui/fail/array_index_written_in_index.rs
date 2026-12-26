//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The inner index writes the array after the check of the outer one.

#[thrust_macros::requires(i == 1)]
#[thrust_macros::ensures(result == 3)]
fn f(i: usize) -> i64 {
    let mut x = [[1i64, 2], [3, 4]];
    x[i][{
        x = [[5, 6], [7, 8]];
        0
    }]
}

fn main() {}
