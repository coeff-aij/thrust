//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{context, ensures, requires};
use thrust_models::Model;
#[requires(true)]
#[ensures(true)]
#[thrust::trusted]
fn rand() -> i64 { unimplemented!() }

#[context]
trait Foo {
    fn run(&mut self) {
        let mut x: i64 = 0;
        while rand() == 0 {
            thrust_macros::invariant!(|x: i64| x >= 1);
            x += 1;
        }
        assert!(x >= 0);
    }
}

struct Bar;
impl Model for Bar {
    type Ty = ();
}
impl Foo for Bar {}

fn main() {
    Bar.run();
}
