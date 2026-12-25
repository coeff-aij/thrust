//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/ghost_recursive_enum_at_index.rs`: the index may be negative, where the value is any.

use thrust_macros::{ensures, ghost, requires};
use thrust_models::{Ghost, Model};

enum Rows<A> {
    Nil,
    Cons(A, Box<Rows<A>>),
}

impl<A: Model> Model for Rows<A> {
    type Ty = Rows<A::Ty>;
}

#[requires(i >= -1 && i < 2)]
#[ensures(true)]
fn of_array(lists: [Rows<[i64; 2]>; 2], i: i64) {
    let rows: Ghost<Rows<[i64; 2]>> =
        ghost!(|lists: [Rows<[i64; 2]>; 2], i: i64| -> Rows<[i64; 2]> { lists[i] });
}

fn main() {}
