//@check-pass
//@compile-flags: -C debug-assertions=off

// The pointer in an array is known by its type, which has no precondition; `show` has none.
use thrust_macros::{ensures, requires};

#[requires(true)]
#[ensures(true)]
fn show(x: i64) {
    assert!(true);
}

fn main() {
    let [f] = [show as fn(i64)];
    f(-1);
}
