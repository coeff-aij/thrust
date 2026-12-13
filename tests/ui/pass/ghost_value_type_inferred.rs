//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `ghost!` without `-> T`: the value type is the one the `Ghost<_>` is used at. The value sort is the
// model of that type, as the written `-> T` gives it.

use thrust_models::model::{Int, Seq};
use thrust_models::Ghost;

#[thrust_macros::requires(g.len() == n)]
fn expect_len(g: Ghost<Seq<Int>>, n: usize) {
    let _ = g;
}

#[thrust_macros::requires(g == v)]
fn expect_same<T>(g: Ghost<T>, v: T) {
    let _ = g;
}

fn concrete(v: &Vec<i64>) {
    expect_len(thrust_macros::ghost!(|v: &Vec<i64>| *v), v.len());
}

#[thrust_macros::context]
fn generic<T: Copy>(a: T) {
    expect_same(thrust_macros::ghost!(|a: T| a), a);
}

// The value's type is a type parameter whose model the bound fixes: it normalizes to `Int`, as for a
// written `-> T`.
fn expect_int<T: thrust_models::Model<Ty = Int>>(g: Ghost<T>) {
    let _ = g;
}

fn bounded<T: thrust_models::Model<Ty = Int>>(k: i64) {
    expect_int::<T>(thrust_macros::ghost!(|k: i64| k));
}

struct Counter {
    count: i64,
    seen: Ghost<Seq<Int>>,
}

impl thrust_models::Model for Counter {
    type Ty = (Int, Seq<Int>);
}

#[thrust_macros::context]
impl Counter {
    #[thrust_macros::requires((*self).1.len() == (*self).0)]
    #[thrust_macros::ensures((!self).1.len() == (!self).0)]
    fn record(&mut self, x: i64) {
        self.count += 1;
        let pushed: Ghost<Seq<Int>> =
            thrust_macros::ghost!(|self: &mut Self, x: i64| (*self).1.push(x));
        self.seen = pushed;
    }
}

fn main() {
    concrete(&Vec::new());
    generic(3_i64);
}
