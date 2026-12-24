//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `rows[i][i]` before and after `rows` is assigned: the second read is paired with the checks
// against the new rows.

#[thrust_macros::requires(
    i < (*a).len() && i < (*b).len() && i < (*(*a)[i]).len() && i < (*(*b)[i]).len()
)]
#[thrust_macros::ensures(result == (*(*b)[i])[i])]
fn second_diagonal(a: &[&[i64]], b: &[&[i64]], i: usize) -> i64 {
    let mut rows = a;
    let _first = rows[i][i];
    rows = b;
    rows[i][i]
}

fn main() {}
