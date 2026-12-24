//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, ghost, requires};
use thrust_models::Model;
use thrust_models::model::{Int, Seq};
use thrust_models::Ghost;

struct Counter {
    count: i64,
    seen: Ghost<Seq<Int>>,
}

impl Model for Counter {
    type Ty = (Int, Seq<Int>);
}

#[requires((*c).1.len() == (*c).0)]
#[ensures((!c).1.len() == (!c).0)]
fn record(c: &mut Counter, x: i64) {
    c.count += 1;
    c.seen = ghost!(|c: &mut Counter, x: i64| -> Seq<Int> { (*c).1 });
}

fn main() {}
