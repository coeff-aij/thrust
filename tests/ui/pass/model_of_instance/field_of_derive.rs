//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `fail/model_of_instance/field_of_derive.rs`, with a default that is in the range.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = (<i64 as Model>::Ty,);
}

impl Default for Number {
    #[requires(true)]
    #[ensures(result.0 == 1)]
    fn default() -> Self {
        Number(1)
    }
}

#[derive(Default)]
struct Id<X>(X);

impl Model for Id<Number> {
    type Ty = ((<u64 as Model>::Ty,),);
}

#[requires((*id).0.0 >= 0)]
#[ensures(true)]
fn needs(id: &Id<Number>) {}

#[derive(Default)]
struct Entry {
    id: Id<Number>,
    size: i64,
}

impl Model for Entry {
    type Ty = Self;
}

#[requires((*entry).id.0.0 >= 0)]
#[ensures(true)]
fn needs_entry(entry: &Entry) {}

fn main() {
    let entry = Entry::default();
    needs_entry(&entry);
}
