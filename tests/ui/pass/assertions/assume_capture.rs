//@check-pass
//@compile-flags: -C debug-assertions=off
// An `assume!` in a closure's body names a variable the closure captures, as it names its own
// parameters and locals.
use thrust_macros::{assume, ensures, requires};
#[requires(true)]
#[ensures(true)]
#[thrust::trusted]
fn rand() -> i64 { unimplemented!() }

fn main() {
    let n = rand();
    let add = |y: i64| -> i64 {
        assume!(|n: i64| 0 <= n && n <= 10);
        y + n
    };
    let v = add(1);
    assert!(v <= 11 + 0 && v >= 1);
}
