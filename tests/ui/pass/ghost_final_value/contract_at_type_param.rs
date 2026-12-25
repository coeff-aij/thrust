//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `post!` of a trait's method at a type parameter: the bounds leave `&u64` and `W`, which hold no
// `&mut`, so a witness may be chosen by it.
use core::ops::Deref;
use thrust_macros::{choose, context, ensures, ghost, predicate, requires};
use thrust_models::model::{Int, UInt};
use thrust_models::{exists, forall, implies, Ghost, Model};

#[derive(Clone, Copy)]
struct W(u64, Ghost<i64>);

impl Model for W {
    type Ty = (UInt, Int);
}

#[context]
impl Deref for W {
    type Target = u64;

    #[requires(true)]
    #[ensures(*result == self.0)]
    fn deref(&self) -> &u64 {
        &self.0
    }
}

#[context]
#[predicate]
fn derefs_to_one<F: Deref<Target = u64> + Copy + Model>(f: F) -> bool {
    exists(|n: Int|
        forall(|d: &u64| implies(thrust_macros::post!(<F as Deref>::deref(&f), d), *d == n)))
}

#[context]
#[requires(derefs_to_one::<F>(*f))]
#[ensures(forall(|d: &u64| thrust_macros::post!(<F as Deref>::deref(f), d) ==> *d == result))]
fn target<F: Deref<Target = u64> + Copy + Model>(f: &F) -> Ghost<Int> {
    choose!(|f: &F| -> Int { derefs_to_one::<F>(*f) })
}

fn main() {
    let w = W(5, ghost!(0));
    target(&w);
}
