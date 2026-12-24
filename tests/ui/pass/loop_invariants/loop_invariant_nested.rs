//@check-pass
//@compile-flags: -C debug-assertions=off

use thrust_macros::{ensures, invariant, requires};
#[requires(true)]
#[ensures(true)]
#[thrust::trusted]
fn rand() -> i64 { unimplemented!() }

fn main() {
  let mut x = 1_i64;
  while rand() == 0 {
    let mut y = 1_i64;
    while rand() == 0 {
      invariant!(|x: i64, y: i64| x >= 1 && y >= 1);
      y = x + y;
    }
    x = x + y;
  }
  assert!(x >= 1);
}
