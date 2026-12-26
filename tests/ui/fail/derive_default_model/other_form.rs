//@compile-flags: -C debug-assertions=off

// The model has a component more than the fields, and its first states that `v.0` holds no negative
// number.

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

#[derive(Default)] //~ ERROR: has another form than the fields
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
