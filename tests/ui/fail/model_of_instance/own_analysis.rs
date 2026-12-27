//@compile-flags: -C debug-assertions=off

// The call of `again` in its own body gives an `Id<Number>`, which has a `Model`, so the body would have to be checked
// at `Y = Number` while it is being checked over `X` and `Y`: an error, not an assumption.

use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = (<i64 as Model>::Ty,);
}

struct Id<X>(X);

impl Model for Id<Number> {
    type Ty = ((<u64 as Model>::Ty,),);
}

#[thrust::callable]
fn again<X, Y>(x: X, id: Id<Y>, n: u32) -> Id<Y> {
    if n > 0 {
        again::<X, Number>(x, Id(Number(1)), n - 1);
        //~^ ERROR: its body cannot be checked at that model inside its own analysis
    }
    id
}

fn main() {
    again(1, Id(true), 3);
}
