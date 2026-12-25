//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `Hash::hash` leaves its postcondition to the impls, and the spec here gives `Vec`'s at every element
// type: `post!` over any `A` reads it, as `main` does at `i64`.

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

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures((!state).writes == 1)]
fn _extern_spec_vec_hash<A: Hash + Model>(v: &Vec<A>, state: &mut Used) {
    <Vec<A> as Hash>::hash(v, state)
}

#[requires(true)]
#[ensures(post!(<Vec<A> as Hash>::hash::<Used>(v, state), ()))]
fn hash_vec<A: Hash + Model>(v: &Vec<A>, state: &mut Used) {
    v.hash(state)
}

fn main() {
    let v = Vec::<i64>::new();
    let mut state = Used { writes: 0 };
    hash_vec(&v, &mut state);
    assert!(state.writes == 1);
}
