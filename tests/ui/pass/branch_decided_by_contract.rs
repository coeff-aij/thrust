//@check-pass
//@compile-flags: -C debug-assertions=off
// A branch a callee's contract rules out: `ready()` returns `true` by its contract, so the code
// under `else` is never run, and Thrust does not analyze it.
#[thrust::trusted]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result)]
fn ready() -> bool {
    false
}

fn main() {
    if ready() {
    } else {
        assert!(false);
    }
}
