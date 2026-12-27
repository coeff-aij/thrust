//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/ghost_recursive_enum.rs`: `z - 1` is no `u64` at `z == 0`.

use thrust_macros::ghost;
use thrust_models::{Ghost, Model};

#[derive(Clone, Copy)]
enum List<'a, T> {
    Nil,
    Cons(T, &'a List<'a, T>),
}

impl<'a, T: Model> Model for List<'a, T>
where
    T::Ty: 'a,
{
    type Ty = List<'a, T::Ty>;
}

fn main() {
    let z = 0u64;
    let l: List<u64> = List::Nil;
    let _made: Ghost<List<u64>> = ghost!(|z: u64, l: List<u64>| -> List<u64> {
        List::Cons(z - 1, &l)
    });
}
