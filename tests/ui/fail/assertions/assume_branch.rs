//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// An `assume!` holds on its own path only.
use thrust_macros::{assume, ensures, requires};
#[requires(true)]
#[ensures(true)]
#[thrust::trusted]
fn rand() -> i64 { unimplemented!() }

fn main() {
    let x = rand();
    if x > 0 {
        assume!(|x: i64| x == 1);
        assert!(x == 1);
    } else {
        assert!(x == 1);
    }
}
