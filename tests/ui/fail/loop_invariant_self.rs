//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
use thrust_macros::{ensures, requires};
use thrust_models::{Model, model::Int};
#[requires(true)]
#[ensures(true)]
#[thrust::trusted]
fn rand() -> i64 { unimplemented!() }

struct Counter(i64);
impl Model for Counter {
    type Ty = (Int,);
}

impl Counter {
    fn run(self) {
        let mut c = self;
        let mut x = 1_i64;
        while rand() == 0 {
            thrust_macros::invariant!(|x: i64, c: Self| x >= 2 && c == c);
            x = x + 1;
            c = Counter(0);
        }
        let _last = c;
        assert!(x >= 1);
    }
}

fn main() { Counter(0).run(); }
