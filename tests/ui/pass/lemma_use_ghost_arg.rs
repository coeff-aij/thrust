//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A `ghost!` as an argument of `use_lemma!`, plain and quantified, in a generic function, in a method
// of a generic `impl` (`Holder::check` binds a local first, as a method of `Self` may) and in a method
// that names `Self`: the context rule gives it the enclosing generics, so it needs no `let` rebind
// and no written `#[thrust_macros::context]`.

use thrust_models::forall;
use thrust_models::model::UInt;
use thrust_models::Ghost;
use thrust_models::Model;

#[thrust_macros::lemma]
#[thrust_macros::requires(g == v)]
#[thrust_macros::ensures(g == v)]
fn same_value<T: Copy + Model>(g: Ghost<T>, v: T) {}

fn generic<T: Copy + Model>(a: T) {
    thrust_macros::use_lemma!(same_value(thrust_macros::ghost!(|a: T| a), a));
}

#[thrust_macros::lemma]
#[thrust_macros::requires(m > 0)]
#[thrust_macros::ensures(g == g && m >= 1)]
fn positive<T: Copy + Model>(g: Ghost<T>, m: usize) {}

fn quantified<T: Copy + Model>(a: T) {
    thrust_macros::use_lemma!(forall(|m: usize| positive::<T>(thrust_macros::ghost!(|a: T| a), m)));
    thrust_macros::proof_assert!(|a: T| forall(|k: UInt| 0 < k ==> 1 <= k));
}

#[derive(Clone, Copy)]
struct Pair {
    a: i64,
    b: i64,
}

impl Model for Pair {
    type Ty = (thrust_models::model::Int, thrust_models::model::Int);
}

impl Pair {
    fn check(&self) {
        let me = *self;
        thrust_macros::use_lemma!(same_value(thrust_macros::ghost!(|self: &Self| *self), me));
    }
}

struct Holder<T> {
    value: T,
}

impl<T: Copy + Model> Holder<T> {
    fn check(&self) {
        let value = self.value;
        thrust_macros::use_lemma!(same_value(thrust_macros::ghost!(|value: T| value), value));
    }
}

fn main() {
    generic(3_i64);
    quantified(3_i64);
    Pair { a: 1, b: 2 }.check();
    Holder { value: 3_i64 }.check();
}
