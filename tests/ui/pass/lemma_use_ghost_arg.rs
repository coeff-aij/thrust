//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A `ghost!` as an argument of `use_lemma!`, in a generic function and in a method of a generic
// `impl`: the context rule gives it the enclosing generics, so it names `T` with no `let` rebind
// and no written `#[thrust_macros::context]`.

use thrust_models::Ghost;
use thrust_models::Model;

#[thrust_macros::lemma]
#[thrust_macros::requires(g == v)]
#[thrust_macros::ensures(g == v)]
fn same_value<T: Copy + Model>(g: Ghost<T>, v: T) {}

fn generic<T: Copy + Model>(a: T) {
    thrust_macros::use_lemma!(same_value(thrust_macros::ghost!(|a: T| a), a));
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
}
