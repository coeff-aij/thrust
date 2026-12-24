//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A method contract on a trait impl of a local type with a lifetime parameter, violated by a caller.
use thrust_models::Model;
trait Tr {
    fn m(&self, x: i32) -> i32;
}
struct L<'a>(&'a i32);
impl<'a> Model for L<'a> {
    type Ty = (&'a i32,);
}
impl<'a> Tr for L<'a> {
    #[thrust_macros::requires(x > 0)]
    #[thrust_macros::ensures(result == x)]
    fn m(&self, x: i32) -> i32 {
        x
    }
}

fn main() {
    let _ = L(&1).m(0);
}
