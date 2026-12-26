//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The model of `Counter<u8>` has another form than the fields. A function whose contract states nothing
// of the value is used there as checked over `X`: the model states no range, so the value may be any.

use thrust_models::{model::Int, Model};

struct Counter<X> {
    x: X,
    cache: Vec<i64>,
}

impl Model for Counter<u8> {
    type Ty = Int;
}

#[thrust::callable]
fn counter<X>(x: X) -> Counter<X> {
    Counter {
        x,
        cache: Vec::new(),
    }
}

#[thrust::callable]
fn same<X>(c: Counter<X>, n: u32) -> Counter<X> {
    if n == 0 {
        c
    } else {
        same(c, n - 1)
    }
}

fn main() {
    same(counter(1u8), 3);
}
