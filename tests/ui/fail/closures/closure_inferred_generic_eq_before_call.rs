//@compile-flags: -C debug-assertions=off
//@no-rustfix
// A closure bound to a `let` before its call, whose parameter type, left out, is a type parameter
// of the host: the clause is typed before the call fixes that type, so its `==` is resolved
// for any operand type and then asks `LogEq` of the type parameter's model, which has none.
// Writing the type, or passing the closure where it is called
// (`tests/ui/pass/closures/closure_inferred_generic_host.rs`), avoids it. rustc reports the error
// at the `#[thrust_macros::context]` the driver puts on the host, on the line before it.

fn first<T: Copy>(t: T) -> T { //~^ ERROR: the trait bound `<T as thrust_models::Model>::Ty: thrust_models::LogEq<<T as thrust_models::Model>::Ty>` is not satisfied
    let f =
        #[thrust_macros::ensures(result == x)]
        |x| x;
    f(t)
}

fn main() {
    let _ = first(1);
}
