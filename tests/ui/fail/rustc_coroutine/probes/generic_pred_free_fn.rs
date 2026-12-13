//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;
struct P {
    v: i64,
}

impl Model for P {
    type Ty = P;
}

trait Tr {
    #[predicate]
    fn ok(self) -> bool;

    #[requires(Self::ok(*self))]
    #[ensures(true)]
    fn use_it(&mut self) -> i64;
}

impl Tr for P {
    #[predicate]
    fn ok(self) -> bool {
        true
    }

    fn use_it(&mut self) -> i64 {
        assert!(self.v >= 0);
        self.v
    }
}

#[requires(T::ok(*x))]
#[ensures(true)]
fn f<T>(x: &mut T) -> i64
where
    T: Tr + Model,
{
    x.use_it()
}

fn main() {
    let mut p = P { v: 5 };
    let _ = f(&mut p);
}
