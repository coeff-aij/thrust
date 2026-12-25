//@compile-flags: -C debug-assertions=off

// The model of the wrapper may be that of its ghost field, not that of the one it is laid out as.
use thrust_models::{Ghost, Model};

#[repr(transparent)]
struct Tagged {
    n: i64,
    tag: Ghost<i64>,
}

impl Model for Tagged {
    type Ty = <i64 as Model>::Ty;
}

#[thrust::callable]
fn cast(n: &i64) -> &Tagged {
    unsafe { &*(n as *const i64 as *const Tagged) } //~ ERROR: taking a raw pointer is not supported: its model carries no information
}

fn main() {}
