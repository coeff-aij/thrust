//@check-pass
//@compile-flags: -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_OPTIMIZED_MIR=1
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `s[i][i]` in optimized MIR: the row that the inner check reads is a copy of `s[i]`, so that check
// does not end the region of the outer one.

#[thrust_macros::requires(i < (*s).len() && i < (*(*s)[i]).len())]
#[thrust_macros::ensures(result == (*(*s)[i])[i])]
fn diagonal(s: &[&[i64]], i: usize) -> i64 {
    s[i][i]
}

fn main() {}
