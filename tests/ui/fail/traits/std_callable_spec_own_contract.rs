//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/traits/std_callable_spec_own_contract.rs`: std.rs's spec of
// `Hasher::write_u8` leaves the contract to the impls, so at `H` it does not give `post!`, which at
// `Count` is the impl's contract.

use std::hash::Hasher;
use thrust_macros::{ensures, post, requires};
use thrust_models::Model;

#[derive(PartialEq)]
struct Count {
    bytes: i64,
}

impl Model for Count {
    type Ty = Count;
}

impl Hasher for Count {
    fn finish(&self) -> u64 {
        0
    }

    fn write(&mut self, bytes: &[u8]) {}

    #[requires(true)]
    #[ensures((!self).bytes == (*self).bytes + 1)]
    fn write_u8(&mut self, i: u8) {
        self.bytes += 1;
    }
}

#[requires(true)]
#[ensures(post!(H::write_u8(h, 0), ()))]
fn nothing<H: Hasher + Model>(h: &mut H) {}

fn main() {
    let mut c = Count { bytes: 0 };
    nothing(&mut c);
    assert!(c.bytes == 1);
}
