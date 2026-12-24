//@check-pass

use thrust_macros::{ensures, requires};
#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == *dest && !dest == false)]
fn _extern_spec_take(dest: &mut bool) -> bool {
    std::mem::take(dest)
}

fn main() {
    let mut x = true;
    let old = std::mem::take(&mut x);
    assert!(old);
    assert!(!x);
}
