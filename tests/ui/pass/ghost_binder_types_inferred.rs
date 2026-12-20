//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `ghost!` binders without a written type: rustc gives each the type of the variable it names, as
// it gives a closure contract's untyped parameters theirs, so a variable declared without a type
// (`let d = v.len()`, a pattern) needs no annotation either.

use thrust_macros::{ghost, requires};
use thrust_models::model::{Int, Seq};
use thrust_models::Ghost;

#[requires(g.len() == n)]
fn expect_len(g: Ghost<Seq<Int>>, n: usize) {
    let _ = g;
}

fn concrete(v: &Vec<i64>) {
    expect_len(ghost!(|v| *v), v.len());
}

#[requires(g == v)]
fn expect_same<T>(g: Ghost<T>, v: T) {
    let _ = g;
}

fn generic<T: Copy + thrust_models::Model>(a: T) {
    expect_same(ghost!(|a| a), a);
}

// A variable whose declaration writes no type.
#[requires(g == 3)]
fn expect_three(g: Ghost<Int>) {
    let _ = g;
}

fn untyped_local() {
    let n = 3_i64;
    let m = n;
    expect_three(ghost!(|m| m));
}

// A variable moved before the term still names its value; rustc types it in dead code.
fn moved(v: Vec<i64>) {
    let w = v;
    expect_len(ghost!(|v| v), w.len());
}

fn main() {
    concrete(&Vec::new());
    generic(3_i64);
    untyped_local();
    moved(Vec::new());
}
