//@compile-flags: -C debug-assertions=off

// `#[thrust::unreachable]` is a contract of the impl's own, so with the trait's contract of `m` it
// is a second one: an error.
use thrust_models::Model;
trait Tr {
    #[thrust::callable]
    fn m(&self, x: i32) -> i32;
}
struct S;
impl Model for S {
    type Ty = ();
}
impl Tr for S {
    #[thrust::unreachable]
    fn m(&self, x: i32) -> i32 { //~ ERROR: has a contract of its own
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
