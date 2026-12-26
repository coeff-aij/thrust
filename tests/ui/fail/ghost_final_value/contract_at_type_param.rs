//@no-rustfix
//@compile-flags: -C debug-assertions=off
// As in the pass test, but `W` keeps a ghost of a `&mut`, so `post!` at `F = W` may depend on the
// final value of that borrow.
use core::ops::Deref;
use thrust_macros::{choose, context, ensures, ghost, predicate, requires};
use thrust_models::model::{Int, Mut, UInt};
use thrust_models::{exists, forall, implies, Ghost, Model};

#[derive(Clone, Copy)]
struct W<'a>(u64, Ghost<&'a mut i64>);

impl<'a> Model for W<'a> {
    type Ty = (UInt, Mut<Int>);
}

#[context]
impl<'a> Deref for W<'a> {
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
    choose!(|f: &F| -> Int { derefs_to_one::<F>(*f) }) //~ ERROR: this `choose!` reads the final value of a `&mut`
}

fn main() {
    let mut a = 0i64;
    let r = &mut a;
    let w = W(5, ghost!(|r: &mut i64| -> &mut i64 { r }));
    target(&w);
}
