//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The extern spec states a value the derived body does not build: `align` is `None`.
use thrust_macros::{ensures, requires};
use thrust_models::Model;
#[derive(Clone, Copy, PartialEq, Default)]
struct Repr {
    align: Option<u32>,
    pack: Option<u32>,
}

impl Model for Repr {
    type Ty = Self;
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result.align != None && result.pack == None)]
fn _extern_spec_repr_default() -> Repr {
    <Repr as Default>::default()
}

fn main() {
    let r = Repr::default();
    assert!(r.align.is_some());
}
