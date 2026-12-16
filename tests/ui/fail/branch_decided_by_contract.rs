//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// The contracts of `ready()` and `level()` do not fix their results, so the code under `else` and
// under the arm for `4` may run and its `assert!(false)` fails.
#[thrust::trusted]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result || !result)]
fn ready() -> bool {
    false
}

#[thrust::trusted]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result >= 3)]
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
