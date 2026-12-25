//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The struct is unsized to one with the same array of two
// elements, which its own model states.
use thrust_models::Model;

struct Parts {
    first: [i64; 2],
    rest: [i64; 1],
}

struct Items<X: ?Sized> {
    first: [i64; 2],
    rest: X,
}

impl Model for Items<[i64; 1]> {
    type Ty = Parts;
}

fn main() {
    let mut array = Items {
        first: [1, 2],
        rest: [3],
    };
    let slice: &mut Items<[i64]> = &mut array;
    slice.first = [4, 5];
}
