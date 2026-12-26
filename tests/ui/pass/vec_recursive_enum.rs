//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `std.rs`'s specs quantify over the elements of a `Vec`, here values of an enum that recurs in its own
// payload and holds integers. No finite formula states the values of such an enum: the elements of the
// vector are known to be some.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

enum Expr {
    Lit(u64),
    Neg(Box<Expr>),
}

impl Model for Expr {
    type Ty = Expr;
}

#[requires(true)]
#[ensures(result == v.len())]
fn count(v: &Vec<Expr>) -> usize {
    let mut n = 0;
    for _ in v.iter() {
        n += 1;
    }
    v.len()
}

#[requires(true)]
#[ensures(result == None ==> v.len() == 0)]
fn first(v: &Vec<Expr>) -> Option<&Expr> {
    v.iter().next()
}

fn main() {}
