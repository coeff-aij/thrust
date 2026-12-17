//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// The contract of `ready()` does not fix its result, so the code under `else` may run and its
// `assert!(false)` fails.
#[thrust::trusted]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result || !result)]
fn ready() -> bool {
    false
}

fn main() {
    if ready() {
    } else {
        assert!(false);
    }
}
