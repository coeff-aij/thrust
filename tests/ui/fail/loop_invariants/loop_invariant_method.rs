//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

use thrust_macros::{ensures, invariant, requires};
#[requires(true)]
#[ensures(true)]
#[thrust::trusted]
fn rand() -> i64 { unimplemented!() }

struct Counter;

impl Counter {
  fn run(&self) {
    let mut x = 5_i64;
    while rand() == 0 {
      invariant!(|x: i64| x >= 1);
      x = x - 1;
    }
    assert!(x >= 1);
  }
}

fn main() {
  Counter.run();
}
