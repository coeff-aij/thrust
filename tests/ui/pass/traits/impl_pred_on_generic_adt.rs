//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

trait Foo {
    #[predicate]
    fn valid(self, x: i64) -> bool;
}

#[derive(PartialEq)]
struct Bar<T>(T);

impl<T> Model for Bar<T> {
    type Ty = Bar<T>;
}

impl<T> Foo for Bar<T>
where
    T: Foo + Model,
{
    #[predicate]
    fn valid(self, x: i64) -> bool {
        x > 0
    }
}

#[requires(<Bar<T> as Foo>::valid(b, v))]
#[ensures(<Bar<T> as Foo>::valid(result, v))]
fn keep<T>(b: Bar<T>, v: i64) -> Bar<T>
where
    T: Foo + Model,
{
    b
}

fn main() {}
