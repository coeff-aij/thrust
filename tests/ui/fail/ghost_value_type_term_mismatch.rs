//@compile-flags: -C debug-assertions=off
// The value type is inferred from the lemma's parameter, `Ghost<Seq<Int>>`, but the term is an
// integer: Thrust reports it where a written `-> Seq<Int>` is rustc's type error.

use thrust_macros::ghost;
use thrust_models::model::{Int, Seq};
use thrust_models::Ghost;

fn expect_seq(g: Ghost<Seq<Int>>) {
    let _ = g;
}

fn main() {
    expect_seq(ghost!(|x: i64| x)); //~ ERROR: this `ghost!` has no written value type
}
