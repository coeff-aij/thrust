//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};

// the blanket impl's `ap` is `FnMut`-bounded and its trait contract cannot state `F`'s precondition or result, so the generic body is verified once over `F`
// without them, and Thrust refutes it: `ap` asserts on the result of `F`. A specification that needs those facts must state them
// in the contract of a generic function (`pre!`, `post!`, `hist_inv!`); a trait contract cannot, and
// an instance is not analyzed again at the closure.
trait Ap {
    #[requires(true)]
    #[ensures(true)]
    fn ap(&mut self) -> i64;
}

impl<F: FnMut() -> i64> Ap for F {
    fn ap(&mut self) -> i64 {
        let r = self();
        assert!(r != 0);
        r
    }
}

#[requires(true)]
#[ensures(true)]
fn gen<T: Ap>(mut t: T) -> i64 {
    t.ap()
}

fn main() {
    let mut n: i64 = 0;
    let c =
        #[thrust_macros::captures(n: &mut &mut i64)]
        #[requires(true)]
        #[ensures(*(!n) == *(*n) + 1 && result == 1)]
        #[ensures(!(!n) == !(*n))]
        || -> i64 {
            n += 1;
            1
        };
    gen(c);
}
