//@check-pass
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An element of a sequence of recursive enums has the lengths of its arrays, at an index in bounds.

use thrust_macros::{ensures, ghost, requires};
use thrust_models::{Ghost, Model};

enum Rows<A> {
    Nil,
    Cons(A, Box<Rows<A>>),
}

impl<A: Model> Model for Rows<A> {
    type Ty = Rows<A::Ty>;
}

#[requires(0 <= i && i < 2)]
#[ensures(true)]
fn of_array(lists: [Rows<[i64; 2]>; 2], i: i64) {
    let rows: Ghost<Rows<[i64; 2]>> =
        ghost!(|lists: [Rows<[i64; 2]>; 2], i: i64| -> Rows<[i64; 2]> { lists[i] });
}

#[requires(lists.len() > 1)]
#[ensures(true)]
fn of_vec(lists: Vec<Rows<[i64; 2]>>) {
    let rows: Ghost<Rows<[i64; 2]>> =
        ghost!(|lists: Vec<Rows<[i64; 2]>>| -> Rows<[i64; 2]> { lists[1] });
}

fn main() {}
