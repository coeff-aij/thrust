//@check-pass
//@compile-flags: -Adead_code -Aunused -C debug-assertions=off
// `thrust::qualified_path` leaves the `#[thrust_macros::context]` the driver puts on the `impl`
// below, which the user did not write.
#![deny(thrust::qualified_path)]

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct S;
impl Model for S {
    type Ty = ();
}

impl S {
    #[requires(x >= 0)]
    #[ensures(result == x)]
    fn id(&self, x: i64) -> i64 {
        x
    }
}

fn main() {
    assert!(S.id(1) == 1);
}
