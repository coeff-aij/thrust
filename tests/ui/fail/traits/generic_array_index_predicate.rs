//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions

// As `generic_array_index.rs`, with no `==` of arrays written: over `T` a predicate says the same of two
// arrays that agree at every `T`, and that of `usize` reads them at `-1`.

use thrust_macros::{context, ensures, ghost, predicate, requires};
use thrust_models::{forall, model::Array, Ghost, Model};

type Int = <i64 as Model>::Ty;
type UInt = <usize as Model>::Ty;

trait Peek: Model + Sized {
    #[predicate]
    fn peek(a: Array<<Self as Model>::Ty, Int>) -> bool;
}

impl Peek for usize {
    #[predicate]
    fn peek(a: Array<<Self as Model>::Ty, Int>) -> bool {
        forall(|i: UInt| a[i - 1] == 0)
    }
}

#[context]
#[requires(forall(|i: T| a[i] == b[i]) && T::peek(a))]
#[ensures(T::peek(b))]
fn same<T: Peek>(a: Ghost<Array<T::Ty, Int>>, b: Ghost<Array<T::Ty, Int>>, _t: T) {}
//~^ ERROR: a model `Array` indexed by a type parameter is not supported

fn main() {
    let z = 0usize;
    let w = 0i64;
    let a: Ghost<Array<UInt, Int>> = ghost!(|w: i64| -> Array<UInt, Int> {
        Array::from_fn(|_i: UInt| w)
    });
    let b: Ghost<Array<UInt, Int>> =
        ghost!(|a: Ghost<Array<UInt, Int>>, z: usize, w: i64| -> Array<UInt, Int> {
            a.store(z - 1, w + 1)
        });
    same::<usize>(a, b, z);
    assert!(z == 1);
}
