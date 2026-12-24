//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, requires};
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

impl Counter {
    #[requires((*self).1.len() == (*self).0)]
    #[ensures((!self).1.len() == (!self).0)]
    fn record(&mut self, x: i64) {
        self.count += 1;
        self.seen =
            thrust_macros::ghost!(|self: &mut Self, x: i64| -> Seq<Int> { (*self).1.push(x) });
    }
}

fn main() {}
