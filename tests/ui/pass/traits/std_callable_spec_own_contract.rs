//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// std.rs's spec of `Hasher::write_u8` is `#[thrust::callable]`: it says that a call does not panic
// and leaves the contract to the impls, so `Count` writes one, which a call at `Count` uses.

use std::hash::Hasher;
use thrust_macros::{ensures, requires};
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

fn main() {
    let mut c = Count { bytes: 0 };
    c.write_u8(7);
    assert!(c.bytes == 1);
}
