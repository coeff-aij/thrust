//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Two impls of one trait for different primitives: a caller satisfies the first impl's `requires`
// and violates only the second's.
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
impl Tr for u16 {
    #[thrust_macros::requires(x > 10)]
    #[thrust_macros::ensures(result == x)]
    fn m(&self, x: i32) -> i32 {
        x
    }
}

fn main() {
    let _ = 1u8.m(1);
    let _ = 1u16.m(1);
}
