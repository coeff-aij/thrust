//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `S::apply` is `FnMut`-bounded and verified once over `F`; `conc`'s closure and `gen`, which
// reaches `apply` at its own type parameter `G`, use its contract as instantiated: there the assertion
// fails, as an arbitrary closure may return 0 at 1.
use thrust_macros::{ensures, requires};
use thrust_models::Model;
trait Ap {
    #[requires(thrust_macros::pre!(f(1)))]
    #[ensures(true)]
    fn apply<F: FnMut(i32) -> i32>(&self, f: F) -> i32;
}

#[derive(PartialEq)]
struct S;

impl Model for S {
    type Ty = S;
}

impl Ap for S {
    fn apply<F: FnMut(i32) -> i32>(&self, mut f: F) -> i32 {
        let r = f(1);
        assert!(r != 0);
        r
    }
}

#[requires(thrust_macros::pre!(g(1)))]
#[ensures(true)]
fn gen<G: FnMut(i32) -> i32>(s: &S, g: G) -> i32 {
    s.apply(g)
}

#[thrust::callable]
fn conc() {
    let mut n = 0;
    S.apply(|x| {
        n += 1;
        x + 1
    });
}

fn main() {}
