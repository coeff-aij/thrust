//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_VERIFY_ONLY=a::g

mod a {
    use thrust_macros::{ensures, requires};
    #[requires(x >= 0)]
    #[ensures(result > x)]
    pub fn g(x: i64) -> i64 {
        crate::b::h(x)
    }
}

mod b {
    pub fn h(x: i64) -> i64 {
        x
    }
}

fn main() {
    assert!(a::g(1) > 1);
}
