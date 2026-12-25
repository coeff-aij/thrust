//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_OPTIMIZED_MIR=1
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Both rows are loaded from `v[i]`, before and after `i` changes, and are read at one index `k`:
// the first element is the old row's, not the new one's.

#[thrust_macros::requires(
    i < (*v).len() && j < (*v).len() && k < (*(*v)[i]).len() && k < (*(*v)[j]).len()
)]
#[thrust_macros::ensures(result == 0)]
fn difference(v: &[&[i64]], mut i: usize, j: usize, k: usize) -> i64 {
    let a = v[i];
    i = j;
    let b = v[i];
    a[k] - b[k]
}

fn main() {}
