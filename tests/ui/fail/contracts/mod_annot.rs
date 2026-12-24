//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

mod math {
    use thrust_macros::{ensures, requires};
    #[requires(true)]
    #[ensures(result >= a)]
    pub fn max(a: i64, b: i64) -> i64 {
        if a >= b {
            a
        } else {
            b
        }
    }
}

fn main() {
    assert!(math::max(1, 2) >= 2);
}
