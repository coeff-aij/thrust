//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `g`, which `h`'s default body calls, has no contract on the trait: packing into `dyn Tr` is
// an error.
use thrust_macros::ensures;
use thrust_models::Model;
trait Tr {
    fn g(&self) -> u32 {
        5
    }

    #[ensures(result >= 1)]
    fn h(&self) -> u32 {
        self.g()
    }
}

struct C;

impl Model for C {
    type Ty = ();
}

impl Tr for C {}

fn main() { //~ ERROR: has no written contract
    let c = C;
    let d: &dyn Tr = &c;
    assert!(d.h() >= 1);
}
