//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The pass twin with an assertion the contract does not give.
#[thrust_macros::requires(thrust_macros::pre!(f(x)))]
#[thrust_macros::ensures(thrust_macros::post!(f(x), result))]
fn apply<F: FnOnce(&mut i32)>(x: &mut i32, f: F) {
    f(x)
}

fn main() {
    let mut a = 1;
    apply(
        &mut a,
        #[thrust_macros::requires(*x >= 0)]
        #[thrust_macros::ensures(!x == *x + 1)]
        |x| *x += 1,
    );
    assert!(a == 3);
}
