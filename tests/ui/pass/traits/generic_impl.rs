//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@check-pass

use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

trait Foo {
    type Item;

    #[predicate]
    fn valid(self, x: Self::Item) -> bool;
}

struct Bar<T>(T);

impl<T> Foo for Bar<T>
where
    T: Foo + Model,
    <T as Foo>::Item: Model,
{
    type Item = T::Item;

    #[predicate]
    fn valid(self, x: Self::Item) -> bool {
        true
    }
}

impl<T> Model for Bar<T> {
    type Ty = Bar<T>;
}

#[requires(T::valid(x, v))]
#[ensures(T::valid(result, v))]
fn identity<T>(x: T, v: T::Item) -> T
where
    T: Foo + Model,
    <T as Foo>::Item: Model,
{
    x
}

fn main() {}