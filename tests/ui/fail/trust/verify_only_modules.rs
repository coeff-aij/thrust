//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_VERIFY_ONLY=b

mod a {
    use thrust_macros::{ensures, requires};
    #[requires(x >= 0)]
    #[ensures(result > x)]
    pub fn g(x: i64) -> i64 {
        crate::b::f(x) + 1
    }
}

mod b {
    use thrust_macros::{ensures, requires};
    #[requires(x >= 0)]
    #[ensures(result >= x)]
    pub fn f(x: i64) -> i64 {
        x - 1
    }
}

fn main() {
    assert!(a::g(1) > 1);
}
