//@compile-flags: -C debug-assertions=off
// A parameter whose type is left out cannot be destructured in a contract.

fn main() {
    let f =
        #[thrust_macros::requires(a > 0)]
        |(a, b)| a + b; //~ ERROR: a closure parameter whose type is left out must be a plain variable name
    let _ = f((1, 2));
}
