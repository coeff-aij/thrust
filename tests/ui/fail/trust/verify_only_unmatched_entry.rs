//@error-in-other-file: `THRUST_VERIFY_ONLY` entry `aa` selects no function
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_VERIFY_ONLY=aa

mod a {
    use thrust_macros::{ensures, requires};
    #[requires(x >= 0)]
    #[ensures(result > x)]
    pub fn g(x: i64) -> i64 {
        x
    }
}

fn main() {}
