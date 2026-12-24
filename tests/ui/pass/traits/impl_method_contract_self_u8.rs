//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A method contract on a trait impl whose self type is a primitive, which takes no inherent impl.
trait Tr {
    fn m(&self, x: i32) -> i32;
}
impl Tr for u8 {
    #[thrust_macros::requires(x > 0)]
    #[thrust_macros::ensures(result == x)]
    fn m(&self, x: i32) -> i32 {
        x
    }
}

fn main() {
    let r = 1u8.m(5);
    assert!(r == 5);
}
