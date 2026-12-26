//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The element is read in the row whose length its bounds check compares with.

#[thrust_macros::requires(i < (*s).len() && k < (*(*s)[i]).len())]
#[thrust_macros::ensures(result == (*(*s)[i])[k])]
fn element(s: &[&[i64]], i: usize, k: usize) -> i64 {
    s[i][k]
}

fn main() {}
