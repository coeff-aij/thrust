//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// Twin of the `Counter::record` of `pass/ghost_value_type_inferred.rs`: the pushed value is wrong.

use thrust_models::model::{Int, Seq};
use thrust_models::Ghost;

struct Counter {
    count: i64,
    seen: Ghost<Seq<Int>>,
}

impl thrust_models::Model for Counter {
    type Ty = (Int, Seq<Int>);
}

#[thrust_macros::context]
impl Counter {
    #[thrust_macros::requires((*self).1.len() == (*self).0)]
    #[thrust_macros::ensures((!self).1.len() == (!self).0)]
    fn record(&mut self, x: i64) {
        self.count += 1;
        let pushed: Ghost<Seq<Int>> = thrust_macros::ghost!(|self: &mut Self| (*self).1);
        self.seen = pushed;
    }
}

fn main() {}
