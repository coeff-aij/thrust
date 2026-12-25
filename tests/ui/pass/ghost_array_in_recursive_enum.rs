//@check-pass
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// No finite formula states the lengths of all the arrays in a list, so those in the parts that the
// ghost term computes are checked; the rest is taken from a variable.

use thrust_macros::{ensures, ghost, requires};
use thrust_models::{model::Seq, Ghost, Model};

enum Rows<A> {
    Nil,
    Cons(A, Box<Rows<A>>),
}

impl<A: Model> Model for Rows<A> {
    type Ty = Rows<A::Ty>;
}

#[requires(true)]
#[ensures(true)]
fn replace_first(rows: Rows<[i64; 1]>, z: i64) {
    let replaced: Ghost<Rows<[i64; 1]>> = ghost!(|rows: Rows<[i64; 1]>, z: i64| -> Rows<[i64; 1]> {
        match rows {
            Rows::Cons(_, rest) => Rows::Cons(Seq::singleton(z), rest),
            Rows::Nil => Rows::Nil,
        }
    });
}

#[requires(true)]
#[ensures(true)]
fn from_field(pair: (i64, Rows<[i64; 1]>)) {
    let rows: Ghost<Rows<[i64; 1]>> =
        ghost!(|pair: (i64, Rows<[i64; 1]>)| -> Rows<[i64; 1]> { pair.1 });
}

fn main() {}
