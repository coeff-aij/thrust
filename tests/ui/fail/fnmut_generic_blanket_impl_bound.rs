//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{closure, ensures, requires};

// `gen`'s parameter reaches the blanket impl's `ap`, which is `FnMut`-bounded without `hist_inv!`
// and so verified at each concrete closure (D34). The call in `main` is analyzed at the closure,
// which finds that instance of `ap`; its analysis over `F` would fail the assertion.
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
    let c = closure!(
        captures(n: &mut &mut i64),
        requires(true),
        ensures(*(!n) == *(*n) + 1 && result == 0),
        ensures(!(!n) == !(*n)),
        || -> i64 {
            n += 1;
            0
        },
    );
    gen(c);
}
