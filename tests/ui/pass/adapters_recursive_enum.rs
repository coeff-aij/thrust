//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The specs of these adapters quantify over the elements through predicates. No finite formula states
// the values of an enum that recurs in its own payload and holds a `u64`: the elements of `v` are known
// to be some.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[derive(Clone, Copy)]
enum List<'a> {
    Nil,
    Cons(u64, &'a List<'a>),
}

impl<'a> Model for List<'a> {
    type Ty = Self;
}

#[requires(true)]
#[ensures(true)]
fn filtered<'a>(v: &Vec<List<'a>>) {
    let _ = v.iter().filter(|e| matches!(e, List::Nil)).next();
}

#[requires(true)]
#[ensures(true)]
fn mapped<'a>(v: &Vec<List<'a>>) {
    let _ = v.iter().map(|e| matches!(e, List::Nil)).next();
}

#[requires(true)]
#[ensures(true)]
fn skipped<'a>(v: &Vec<List<'a>>) {
    let _ = v.iter().skip(1).next();
}

#[requires(true)]
#[ensures(result.len() == v.len())]
fn copied<'a>(v: &Vec<List<'a>>) -> Vec<List<'a>> {
    v.iter().copied().collect()
}

fn main() {}
