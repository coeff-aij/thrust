//@compile-flags: -Adead_code -C debug-assertions=off

// The value of `same` at an enum that recurs in its own payload: no finite formula states that all its
// integers are `>= 0`, which a proof over the type parameter takes from the type.

use thrust_macros::logic;
use thrust_models::Model;

trait Same: Model + Sized {
    #[logic]
    fn same(x: Self) -> Self;
}

pub enum List {
    Nil,
    Cons(usize, Box<List>),
}

impl Model for List {
    type Ty = Self;
}

impl Same for List {
    #[logic] //~ ERROR: a trait's logic function: the facts of a value
    fn same(x: Self) -> Self {
        x
    }
}

#[thrust_macros::context]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(T::same(x) == T::same(x))]
fn use_same<T: Same>(x: T) {}

fn main() {
    use_same(List::Nil);
}
