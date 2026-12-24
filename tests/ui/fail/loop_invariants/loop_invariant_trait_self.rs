//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;
#[requires(true)]
#[ensures(true)]
#[thrust::trusted]
fn rand() -> i64 {
    unimplemented!()
}

trait Gauge {
    #[predicate]
    fn invariant(x: i32) -> bool;

    #[ensures(Self::invariant(result))]
    fn update(&mut self) -> i32;

    fn run(&mut self) -> i32 {
        let mut state = 0;
        while rand() == 0 {
            state = self.update();
            thrust_macros::invariant!(|state: i32| Self::invariant(state));
        }
        state
    }
}

#[derive(PartialEq)]
struct Counter {
    value: i32,
}

impl Model for Counter {
    type Ty = Counter;
}

impl Gauge for Counter {
    #[predicate]
    fn invariant(x: i32) -> bool {
        x >= 0
    }

    fn update(&mut self) -> i32 {
        if self.value < 0 {
            self.value *= -1;
        } else {
            self.value -= 1;
        }
        self.value
    }
}

fn main() {
    let mut c = Counter { value: 0 };
    assert!(c.run() >= 0);
}
