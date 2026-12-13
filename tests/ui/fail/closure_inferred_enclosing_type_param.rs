//@compile-flags: -C debug-assertions=off
//@no-rustfix
// A parameter type left out that mentions a type parameter of the enclosing function: the
// clause is checked in that function, which does not bound `T: Model`; the injected
// `#[thrust_macros::context]` bounds only the items it lifts.

fn first<T: Copy>(t: T) -> T {
    let f = thrust_macros::closure!(ensures(result == x), |x| x); //~ ERROR: the trait bound `T: thrust_models::Model` is not satisfied
    f(t)
}

fn main() {
    let _ = first(1);
}
