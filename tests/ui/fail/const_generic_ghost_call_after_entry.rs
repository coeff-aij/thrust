//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off

// The second call is in a block after the entry one, which has to carry the const parameter
// that the call passes on.
use thrust_macros::ensures;

#[thrust::trusted]
#[ensures(result == N)]
fn size<const N: usize>() -> usize {
    N
}

#[thrust::callable]
fn check<const N: usize, const M: usize>() {
    assert!(size::<N>() == size::<M>());
}

fn main() {}
