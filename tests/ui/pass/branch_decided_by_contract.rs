//@check-pass
//@compile-flags: -C debug-assertions=off
// A branch a callee's contract rules out: `ready()` returns `true` and `level()` returns `3` by
// their contracts, so the code under `else` and under the arm for `4` is never run, and its goals
// are left out of the query.
#[thrust::trusted]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result)]
fn ready() -> bool {
    false
}

#[thrust::trusted]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == 3)]
fn level() -> i64 {
    0
}

fn main() {
    if ready() {
    } else {
        assert!(false);
    }
    match level() {
        4 => assert!(false),
        _ => {}
    }
}
