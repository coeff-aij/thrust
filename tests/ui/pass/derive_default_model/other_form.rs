//@check-pass
//@compile-flags: -C debug-assertions=off

// The models have another form than the fields: a part of the fields, or an abstraction of them. No
// verified code reads a field through such a model, so what it states is not asked of the fields.
// The type of a field may be one the logic does not have (`f64`).

use std::collections::HashMap;
use thrust_models::{
    model::{Int, Seq},
    Model,
};

#[derive(Default)]
struct Counter {
    n: usize,
    cache: Vec<i64>,
}

impl Model for Counter {
    type Ty = <usize as Model>::Ty;
}

#[derive(Default)]
struct Ring {
    buf: Vec<i64>,
    head: usize,
}

impl Model for Ring {
    type Ty = Seq<Int>;
}

// `default` is not called.
#[derive(Default)]
struct Queue {
    front: Vec<i64>,
    back: Vec<i64>,
}

impl Model for Queue {
    type Ty = Seq<Int>;
}

#[derive(Default)]
struct Table {
    map: HashMap<i64, i64>,
    n: u32,
}

impl Model for Table {
    type Ty = <u32 as Model>::Ty;
}

#[derive(Default)]
enum Mode {
    #[default]
    Off,
    On(u32),
}

impl Model for Mode {
    type Ty = Option<<u32 as Model>::Ty>;
}

#[derive(Default)]
struct Scaled {
    by: f64,
    n: u32,
}

impl Model for Scaled {
    type Ty = <u32 as Model>::Ty;
}

#[thrust::callable]
fn take(_: &Counter, _: &Ring, _: &Mode) {}

fn main() {
    take(&Counter::default(), &Ring::default(), &Mode::default());
    Table::default();
    Scaled::default();
}
