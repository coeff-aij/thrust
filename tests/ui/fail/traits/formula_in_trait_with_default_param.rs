//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A formula in a trait whose parameters have defaults: the function it is lifted to declares the
// parameters without them.

#[thrust_macros::context]
trait Scale<T = i64, const N: usize = 3>: Sized {
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result == 3 * x)]
    fn scaled(x: i64) -> i64 {
        let y: i64 = x + x + 1;
        thrust_macros::proof_assert!(y == 3 * x);
        y
    }
}

impl Scale for i64 {}

fn main() {
    assert!(<i64 as Scale>::scaled(5) == 15);
}
