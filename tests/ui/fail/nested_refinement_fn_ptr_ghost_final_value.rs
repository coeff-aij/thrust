//@compile-flags: -C debug-assertions=off

// In a `fn` pointer type a refinement names the parameters of that type: `kept` of
// `one_or_ends_at_one` is the first parameter of `make`, not `n`.

use thrust_macros::sig;
use thrust_models::model::{Int, Mut};
use thrust_models::{Ghost, Model};

enum Wrap<T> {
    Of(T),
}

impl<T: Model> Model for Wrap<T> {
    type Ty = Wrap<<T as Model>::Ty>;
}

#[thrust::formula_fn]
fn is_one(p: Mut<Int>) -> bool {
    *p == 1
}

#[thrust::formula_fn]
fn both_one(p: Mut<Int>, kept: Mut<Int>) -> bool {
    *p == 1 && *kept == 1
}

#[thrust::formula_fn]
fn one_or_ends_at_one(p: Mut<Int>, kept: Mut<Int>) -> bool {
    *p == 1 || !kept == 1
}

#[allow(path_statements)]
//~v ERROR: names the final value of a `&mut`
fn run<'a>(
    n: i64,
    kept: Ghost<&'a mut i64>,
    borrow: &'a mut i64,
    make: fn(Ghost<&'a mut i64>, &'a mut i64) -> Wrap<&'a mut i64>,
) {
    #[thrust::refinement_path($1)]
    is_one;
    #[thrust::refinement_path($2)]
    is_one;
    #[thrust::refinement_path($3, $1)]
    both_one;
    #[thrust::refinement_path($3, result, 0)]
    one_or_ends_at_one;

    let Wrap::Of(p) = make(kept, borrow);
    *p = n;
    assert!(n == 1);
}

#[sig(fn(kept: Ghost<&'a mut i64>, borrow: { p: &'a mut i64 | *p == 1 && *kept == 1 }) -> Wrap<{ p: &'a mut i64 | *p == 1 && *kept == 1 }>)]
fn wrap<'a>(kept: Ghost<&'a mut i64>, borrow: &'a mut i64) -> Wrap<&'a mut i64> {
    Wrap::Of(borrow)
}

fn main() {
    let mut a = 1_i64;
    let borrow = &mut a;
    let kept: Ghost<&mut i64> = ghost!(borrow);
    run(5, kept, borrow, wrap);
}
