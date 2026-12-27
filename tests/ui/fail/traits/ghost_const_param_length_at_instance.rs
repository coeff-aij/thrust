//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An argument that stands for a `T` in the contract is checked to have the length of `[i64; M]` also
// where `M` is a const parameter: a sequence of length 1 has it at one `M` only.

use thrust_macros::{context, ensures, ghost, requires};
use thrust_models::{
    model::{Int, Seq},
    Ghost, Model,
};

#[thrust::trusted]
#[context]
#[requires(s.len() == 1)]
#[ensures(true)]
fn first<T: Model>(s: Ghost<Seq<T::Ty>>) {}

#[requires(true)]
#[ensures(true)]
fn of_values<const M: usize>(a: [i64; M], z: i64) {
    let g: Ghost<Seq<Seq<Int>>> =
        ghost!(|z: i64| -> Seq<Seq<Int>> { Seq::singleton(Seq::singleton(z)) });
    first::<[i64; M]>(g);
}

fn main() {}
