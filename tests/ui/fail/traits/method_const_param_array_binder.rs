//@compile-flags: -Adead_code -C debug-assertions=off

// The body of a trait's method knows nothing of its `N`, and proves the `ensures` of an array of any
// length. A caller would read it at `N = 2`, where there is no array of length 3.

use thrust_macros::{ensures, requires};
use thrust_models::exists;

trait Holds {
    #[requires(true)]
    #[ensures(exists(|x: [i64; N]| x.len() == 3))]
    fn holds<const N: usize>(self);
}

impl Holds for i64 {
    fn holds<const N: usize>(self) {}
    //~^ ERROR: at types where it cannot be stated: the length `N` of an array
}

fn main() {
    let z = 0i64;
    z.holds::<2>();
    assert!(z == 1);
}
