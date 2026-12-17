//@compile-flags: -C debug-assertions=off
// A contract whose closure leaves its types to inference names a capture through
// `captures(..)` only.

fn apply<F: FnOnce(i32) -> i32>(x: i32, f: F) -> i32 {
    f(x)
}

fn main() {
    let n = 5;
    let _ = apply(7,
        #[thrust_macros::requires(x > n)] //~ ERROR: the closure's contract names `n`, which the closure captures
        |x| x + n);
}
