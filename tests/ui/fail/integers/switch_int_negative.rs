//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

use thrust_macros::{ensures, requires};
#[requires(true)]
#[ensures(true)]
#[thrust::trusted]
fn rand() -> i32 { unimplemented!() }

fn main() {
    let x = rand();
    match x {
        -1 => assert!(x > 0),
        _ => {}
    }
}
