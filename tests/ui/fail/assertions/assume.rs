//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// `assume!` is trusted: a false one makes the wrong assertion after it verify. Thrust warns at
// it, and `THRUST_REPORT=functions` lists it.
use thrust_macros::assume;
fn main() {
    let x = 1_i64;
    assume!(|x: i64| x >= 1);
    assert!(x == 2);
}
