//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// `#[thrust::unreachable]` is a trusted method with `requires(false)`. The trait gives `m` no
// contract, so code Thrust does not analyze may call it through the trait object, and
// `requires(false)` does not refine the omitted `requires(true)`: packing `S` is refused, as
// handing an unreachable function to a trusted body as a function pointer is
// (`fail/trust/unreachable_fn_pointer.rs`).
use thrust_models::Model;
trait Tr {
    fn m(&self, x: i32) -> i32;
}
struct S;
impl Model for S {
    type Ty = ();
}
impl Tr for S {
    #[thrust::unreachable]
    fn m(&self, x: i32) -> i32 {
        unimplemented!()
    }
}
#[thrust::trusted]
#[thrust::callable]
fn t(x: &dyn Tr) -> i32 {
    x.m(0)
}
fn main() {
    let s = S;
    t(&s);
}
