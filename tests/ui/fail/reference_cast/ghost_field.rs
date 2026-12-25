//@compile-flags: -C debug-assertions=off

// The wrapper has the layout of one field, a pointer, and the model of the other, a ghost.
use thrust_models::{Ghost, Model};

#[repr(transparent)]
struct Tagged {
    pointer: *const u8,
    tag: Ghost<i64>,
}

impl Model for Tagged {
    type Ty = <i64 as Model>::Ty;
}

#[thrust::callable]
fn cast(tag: &Ghost<i64>) -> &Tagged {
    unsafe { &*(tag as *const Ghost<i64> as *const Tagged) } //~ ERROR: taking a raw pointer is not supported: its model carries no information
}

fn main() {}
