//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// As `range.rs`, with a model for the instances with a bound, which the derive does not ask of its
// parameter.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

trait Small {}

struct Number(i64);

impl Model for Number {
    type Ty = <i64 as Model>::Ty;
}

impl Default for Number {
    #[requires(true)]
    #[ensures(result == -1)]
    fn default() -> Self {
        Number(-1)
    }
}

impl Small for Number {}

#[derive(Default)]
struct Id<X>(X);

impl<X: Small> Model for Id<X> {
    type Ty = (<u64 as Model>::Ty,);
}

#[requires((*id).0 >= 0)]
#[ensures(true)]
fn needs(id: &Id<Number>) {}

fn main() {
    let id: Id<Number> = Id::default();
    needs(&id);
}
