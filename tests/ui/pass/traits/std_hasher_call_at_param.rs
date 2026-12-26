//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// std.rs's spec of `Hasher::write_u8` leaves its postcondition to the impls. The call in `put_zero`
// gives what `post!` names there, so a caller learns what its own hasher does.

use std::hash::Hasher;
use thrust_macros::{ensures, post, requires};
use thrust_models::Model;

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
#[ensures(post!(<H as Hasher>::write_u8(state, 0), ()))]
fn put_zero<H: Hasher + Model>(state: &mut H) {
    state.write_u8(0)
}

fn main() {
    let mut count = Count { bytes: 0 };
    put_zero(&mut count);
    assert!(count.bytes == 1);
}
