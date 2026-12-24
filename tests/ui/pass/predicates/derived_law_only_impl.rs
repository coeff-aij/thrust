//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An impl with no function leaves the derived `r` out: its rule is the inherited law `r_refl`,
// analyzed under the impl itself.
use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::Model;
trait Rel {
    #[predicate(derived)]
    fn r(self, o: Self) -> bool;

    #[law]
    #[ensures(Self::r(*a, *a))]
    fn r_refl(a: &Self) {}
}

#[derive(PartialEq, Clone, Copy)]
struct S {
    a: isize,
}

impl Model for S {
    type Ty = S;
}

#[context]
impl Rel for S {}

#[requires(S::r(x, y))]
#[ensures(true)]
fn use_r(x: S, y: S) {}

fn main() {}
