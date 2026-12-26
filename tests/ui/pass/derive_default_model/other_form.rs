//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The models have another form than the fields and state no range, `char` or length: a value of
// the model may be any. What a trusted function returns of it has the range of its own type. The
// type of a field may be one the logic does not have (`f64`).

use std::collections::HashMap;
use thrust_macros::{ensures, requires};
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
    type Ty = Int;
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
    type Ty = Int;
}

#[derive(Default)]
enum Mode {
    #[default]
    Off,
    On(u32),
}

impl Model for Mode {
    type Ty = Option<Int>;
}

#[derive(Default)]
struct Scaled {
    by: f64,
    n: u32,
}

impl Model for Scaled {
    type Ty = Int;
}

#[thrust::trusted]
#[requires(true)]
#[ensures(result == *counter)]
fn count(counter: &Counter) -> usize {
    counter.n
}

#[thrust::callable]
fn take(_: &Counter, _: &Ring, _: &Mode) {}

fn main() {
    take(&Counter::default(), &Ring::default(), &Mode::default());
    assert!(count(&Counter::default()) >= 0);
    Table::default();
    Scaled::default();
}
