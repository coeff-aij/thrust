//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions

// Arrays that agree at every `T` would be equal in the proof of `extensional`; `a` and `b` agree at
// every `usize` and differ at `-1`, an index of their model.

use thrust_macros::{context, ensures, ghost, requires};
use thrust_models::{forall, model::Array, Ghost, Model};

type Int = <i64 as Model>::Ty;
type UInt = <usize as Model>::Ty;

#[context]
#[requires(true)]
#[ensures(forall(|i: T| a[i] == b[i]) ==> a == b)]
fn extensional<T: Model>(a: Ghost<Array<T::Ty, Int>>, b: Ghost<Array<T::Ty, Int>>, _t: T) {}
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
    extensional::<usize>(a, b, z);
    assert!(z == 1);
}
