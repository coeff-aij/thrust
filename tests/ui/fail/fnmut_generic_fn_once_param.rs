//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{closure, ensures, requires};

// An `FnMut` closure given to an `FnOnce`-bounded parameter: the call uses the contract as
// instantiated, where `post!` of the closure held as a value ends its call in a final state that
// is dropped and resolved, as a call through `FnOnce` does.
#[requires(thrust_macros::pre!(f()))]
#[ensures(thrust_macros::post!(f(), result))]
fn call_once<F: FnOnce() -> i64>(f: F) -> i64 {
    f()
}

fn main() {
    let mut n: i64 = 0;
    let c = closure!(
        captures(n: &mut &mut i64),
        requires(true),
        ensures(*(!n) == *(*n) + 1 && result == *(*n) + 1),
        ensures(!(!n) == !(*n)),
        || -> i64 {
            n += 1;
            n
        },
    );
    let r = call_once(c);
    assert!(r == 1);
    assert!(n == 2);
}
