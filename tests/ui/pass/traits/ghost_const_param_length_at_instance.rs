//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `fail/traits/ghost_const_param_length_at_instance.rs`: the sequence is one of values of
// `[i64; M]`, and the length of `g` is that of its type by the `requires`.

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
fn of_values<const M: usize>(a: [i64; M]) {
    let g: Ghost<Seq<Seq<Int>>> = ghost!(|a: [i64; M]| -> Seq<Seq<Int>> { Seq::singleton(a) });
    first::<[i64; M]>(g);
}

#[thrust::trusted]
#[context]
#[requires(true)]
#[ensures(true)]
fn at<T: Model>(x: Ghost<T>) {}

#[requires(g.len() == N)]
#[ensures(true)]
fn by_requires<const N: usize>(g: Ghost<[i64; N]>) {
    at::<[i64; N]>(g);
}

fn main() {}
