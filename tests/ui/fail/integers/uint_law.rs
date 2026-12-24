//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Without `THRUST_CHECK_OVERFLOW`, a law variable of an unsigned type is non-negative, as its proof
// assumes. The twin of `pass/integers/uint_law.rs`: only a law over negative values would give the
// result.
use thrust_macros::{context, ensures, law, logic, requires};
use thrust_models::model::Int;
use thrust_models::Model;

trait Ix: Copy + Model
where
    <Self as Model>::Ty: Model<Ty = <Self as Model>::Ty>,
{
    #[logic]
    fn ix(self) -> Int;

    #[law]
    #[ensures(Self::ix(*x) == Self::ix(*x) && *n >= 0)]
    fn nonneg(x: &Self, n: &usize);
}

#[derive(Clone, Copy)]
struct A(i64);

impl Model for A {
    type Ty = (Int,);
}

impl Ix for A {
    #[logic]
    fn ix(self) -> Int {
        self.0
    }

    fn nonneg(x: &A, n: &usize) {}
}

#[context]
#[requires(T::ix(*x) == 0)]
#[ensures(T::ix(*x) == 1)]
fn at_zero<T: Ix>(x: &T)
where
    <T as Model>::Ty: Model<Ty = <T as Model>::Ty>,
{
}

fn main() {}
