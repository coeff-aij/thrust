//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The check in each branch asks for the array that is read there, not for the one of the other branch.

#[thrust_macros::requires(c && i < (*t).0.len() || !c && i <= (*u).0.len())]
#[thrust_macros::ensures(c && result == (*t).0[i] || !c && result == (*u).0[i])]
fn f(t: &([i64; 2], i64), u: &([i64; 2], i64), i: usize, c: bool) -> i64 {
    if c {
        t.0[i]
    } else {
        u.0[i]
    }
}

fn main() {}
