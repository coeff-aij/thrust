//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A generic impl's method whose precondition and result depend on the impl: the trait's contract names
// predicates that the impl defines. A call through the trait checks the trait's predicates.
// The impl's `accepts` admits 0, which the body's assertion does not.
use thrust_macros::predicate;
use thrust_models::Model;
trait Get: Model {
    #[predicate]
    fn accepts(self, x: i64) -> bool;

    #[thrust_macros::requires(Self::accepts(*self, x))]
    #[thrust_macros::ensures(result == x)]
    fn get(&self, x: i64) -> i64;
}

struct W<T>(T);

impl<T> Model for W<T>
where
    T: Model,
{
    type Ty = (<T as Model>::Ty,);
}

impl<T> Get for W<T>
where
    T: Model,
{
    #[predicate]
    fn accepts(self, x: i64) -> bool {
        x >= 0
    }

    fn get(&self, x: i64) -> i64 {
        assert!(x > 0);
        x
    }
}

#[thrust_macros::requires(T::accepts(*t, x))]
#[thrust_macros::ensures(result == x)]
fn via<T: Get>(t: &T, x: i64) -> i64 {
    t.get(x)
}

fn main() {
    via(&W(1i64), 1);
}
