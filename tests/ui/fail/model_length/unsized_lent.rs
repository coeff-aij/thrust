//@error-in-other-file: states what that of the second does not
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The struct is unsized to one whose vector may grow, and
// its own model states two elements of the vector.
use thrust_models::Model;

struct Parts {
    first: [i64; 2],
    rest: [i64; 1],
}

struct Items<X: ?Sized> {
    first: Vec<i64>,
    rest: X,
}

impl Model for Items<[i64; 1]> {
    type Ty = Parts;
}

fn main() {
    let mut array = Items {
        first: vec![1, 2],
        rest: [3],
    };
    let slice: &mut Items<[i64]> = &mut array;
    slice.first.push(4);
}
