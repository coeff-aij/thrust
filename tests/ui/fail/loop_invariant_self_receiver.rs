//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, requires};
use thrust_models::Model;
#[requires(true)]
#[ensures(true)]
#[thrust::trusted]
fn rand() -> bool { unimplemented!() }

#[derive(PartialEq, Clone, Copy)]
struct Counter {
    value: i64,
}

impl Model for Counter {
    type Ty = Counter;
}

impl Counter {
    fn run(&mut self) -> i64 {
        let init = *self;
        while rand() {
            thrust_macros::invariant!(|init: Self, self: &mut Self| init.value <= (*self).value);
            self.value -= 1;
        }
        init.value
    }
}

fn main() {
    let mut c = Counter { value: 3 };
    c.run();
}
