//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_OPTIMIZED_MIR=1
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The guard writes the element between its bounds check and the arm that reads it.

#[thrust_macros::requires(i < (*v).len() && i == j)]
#[thrust_macros::ensures(result == (*v)[i])]
fn f(v: &mut [i64], i: usize, j: usize) -> i64 {
    match v[i] {
        _ if {
            v[j] = 7;
            false
        } =>
        {
            0
        }
        x => x,
    }
}

fn main() {}
