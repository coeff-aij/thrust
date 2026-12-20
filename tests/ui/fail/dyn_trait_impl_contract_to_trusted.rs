//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The trait writes `call`'s contract, which a call through the trait object takes, so a `requires`
// of `S::call`'s own is a second contract: an error.
use thrust_models::Model;
trait Call {
    #[thrust::callable]
    fn call(&self, x: &i64) -> bool;
}

struct S;

impl Model for S {
    type Ty = ();
}

impl Call for S {
    #[thrust_macros::requires(*x < 10)]
    #[thrust_macros::ensures(true)]
    fn call(&self, x: &i64) -> bool { //~ ERROR: has a contract of its own
        assert!(*x < 10);
        *x > 0
    }
}

#[thrust::trusted]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn run(c: &dyn Call) -> bool {
    c.call(&100)
}

fn main() {
    run(&S);
}
