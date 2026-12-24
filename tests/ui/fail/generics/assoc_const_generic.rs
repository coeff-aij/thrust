//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

use thrust_macros::{ensures, requires};
trait Sides {
    const N: u32;
}

struct Tri;

impl Sides for Tri {
    const N: u32 = 3;
}

// Checked once over `S`, at which `S::N` is any `u32`; a caller at `Tri` uses the contract.
#[requires(true)]
#[ensures(result == 3)]
fn sides<S: Sides>() -> u32 {
    S::N
}

fn main() {
    assert!(sides::<Tri>() == 3);
}
