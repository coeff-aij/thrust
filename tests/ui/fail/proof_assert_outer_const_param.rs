//@error-in-other-file: Unsat
//@no-rustfix
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A formula in a method binds a value whose type names the const parameter of the trait or the
// impl, which the formula function numbers differently from the method.
use thrust_macros::{context, ensures, proof_assert, requires};

#[context]
trait Get<const N: usize>: Sized {
    #[requires(i > 0)]
    #[ensures(true)]
    fn get(&self, xs: &[i64; N], i: i64) {
        proof_assert!(|xs: &[i64; N], i: i64| i > 1);
    }
}

struct Row<const N: usize>;

#[context]
impl<const N: usize> Row<N> {
    #[requires(i > 0)]
    #[ensures(true)]
    fn get<T>(t: T, xs: &[i64; N], i: i64) {
        proof_assert!(|xs: &[i64; N], i: i64| i > 0);
    }
}

fn main() {}
