//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `std_bound.rs`, where the derived `Default` of another struct, which is not analyzed itself, runs it.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = (<i64 as Model>::Ty,);
}

impl Default for Number {
    fn default() -> Self {
        Number(-1)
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
