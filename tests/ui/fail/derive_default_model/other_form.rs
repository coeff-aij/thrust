//@compile-flags: -C debug-assertions=off

// The model has a component more than the fields, and its first states of `v.0` that it holds no negative
// number, which verified code would read of it.

use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = (<i64 as Model>::Ty,);
}

impl Default for Number {
    #[thrust::callable]
    fn default() -> Self {
        Number(-1)
    }
}

#[derive(Default)] //~ ERROR: states more of a field than the field's type gives
struct V(Number, i64);

impl Model for V {
    type Ty = (
        (<u64 as Model>::Ty,),
        <i64 as Model>::Ty,
        <i64 as Model>::Ty,
    );
}

fn main() {
    let v = V::default();
    assert!(v.0 .0 >= 0);
}
