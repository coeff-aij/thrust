//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// The payload is related to a local of the caller, as the refinement of the parameter asks.

enum Wrap<T> {
    Of(T),
}

impl<T: thrust_models::Model> thrust_models::Model for Wrap<T> {
    type Ty = Wrap<<T as thrust_models::Model>::Ty>;
}

#[thrust_macros::sig(fn(n: i64, wrap: Wrap<{ v: i64 | v == n }>) -> { r: i64 | r == n })]
fn unwrap(n: i64, wrap: Wrap<i64>) -> i64 {
    let Wrap::Of(v) = wrap;
    v
}

#[thrust_macros::requires(n < 100)]
#[thrust_macros::ensures(result == n + 1)]
fn wrap_next(n: i64) -> i64 {
    let next = n + 1;
    unwrap(next, Wrap::Of(n))
}

fn main() {
    wrap_next(1);
}
