//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A caller violates the `requires` of a method on a trait impl whose self type is a tuple.
trait Tr {
    fn m(&self, x: i32) -> i32;
}
impl Tr for (i32, bool) {
    #[thrust_macros::requires(x > 0)]
    #[thrust_macros::ensures(result == x)]
    fn m(&self, x: i32) -> i32 {
        x
    }
}

fn main() {
    let _ = (1i32, true).m(0);
}
