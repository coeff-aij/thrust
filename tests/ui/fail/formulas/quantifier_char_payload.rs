//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A variable a quantifier binds at an enum holding a `char` ranges over the values whose payload
// is a Unicode scalar value, also without `THRUST_CHECK_OVERFLOW`, as every value of the enum is.
// Z3 answers `unknown` on the fail twin, so both twins run PCSat.
use thrust_macros::assume;
use thrust_models::forall;

fn main() {
    let x = 0i64;
    assume!(|x: i64| x == 0
        && forall(|o: Option<char>| match o {
            Some(c) => c <= char::MAX,
            None => true,
        }));
    assert!(x == 1);
}
