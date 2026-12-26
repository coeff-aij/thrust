//@compile-flags: -C debug-assertions=off

// The place of the first field has the form of the fields of `Ring`, not of the model of `Ring`:
// verified code reads `v.0.start` there.

use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = <i64 as Model>::Ty;
}

impl Default for Number {
    #[thrust::callable]
    fn default() -> Self {
        Number(-1)
    }
}

#[derive(Default)]
struct Ring {
    items: Vec<i64>,
    start: Number,
}

impl Model for Ring {
    type Ty = <Vec<i64> as Model>::Ty;
}

#[derive(Default)] //~ ERROR: states more of a field than the field's type gives
struct V(Ring, bool);

impl Model for V {
    type Ty = (
        (<Vec<i64> as Model>::Ty, <u64 as Model>::Ty),
        <bool as Model>::Ty,
    );
}

fn main() {
    let v = V::default();
    let start = v.0.start;
    assert!(start.0 >= 0);
}
