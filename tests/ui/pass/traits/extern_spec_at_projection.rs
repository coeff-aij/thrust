//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// One spec of `Vec`'s `hash` over every element type covers `Vec<C::Item>` and `Vec<i64>`.

use std::hash::{Hash, Hasher};
use thrust_macros::{ensures, post, requires};
use thrust_models::Model;

struct Used {
    writes: i64,
}

impl Model for Used {
    type Ty = Used;
}

impl Hasher for Used {
    fn finish(&self) -> u64 {
        0
    }

    fn write(&mut self, bytes: &[u8]) {
        self.writes = 1;
    }
}

trait Container {
    type Item: Hash + Model;
}

struct Ints;

impl Model for Ints {
    type Ty = Ints;
}

impl Container for Ints {
    type Item = i64;
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures((!state).writes == 1)]
fn _extern_spec_vec_hash<A: Hash + Model>(v: &Vec<A>, state: &mut Used) {
    <Vec<A> as Hash>::hash(v, state)
}

#[requires(true)]
#[ensures(post!(<Vec<<C as Container>::Item> as Hash>::hash::<Used>(v, state), ()))]
fn hash_items<C: Container>(v: &Vec<<C as Container>::Item>, state: &mut Used) {
    v.hash(state)
}

fn main() {
    let v = Vec::<i64>::new();
    let mut state = Used { writes: 0 };
    hash_items::<Ints>(&v, &mut state);
    assert!(state.writes == 1);
}
