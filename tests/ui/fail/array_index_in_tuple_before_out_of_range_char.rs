//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `x * 220` is modelled without wrapping, and the conversion assumes that it is a `char`. Where it is
// not, nothing after it has to hold, so the check of `i` has to stay before it.

#[thrust_macros::requires(i < (*t).0.len() && x == 0 || i == 2 && x == 255)]
#[thrust_macros::ensures(true)]
fn f(t: &([[i64; 3]; 2], i64), i: usize, x: u8) -> i64 {
    t.0[i][(x * 220) as char as usize]
}

fn main() {}
