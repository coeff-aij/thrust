//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A crate that enables `stmt_expr_attributes` and `proc_macro_hygiene` itself, as it must to use
// a contract attribute on a closure without the driver, compiles: the driver does not enable
// them a second time, which rustc rejects.
#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[thrust_macros::requires(thrust_macros::pre!(f(x)))]
#[thrust_macros::ensures(thrust_macros::post!(f(x), result))]
fn apply<F: Fn(i64) -> i64>(f: F, x: i64) -> i64 {
    f(x)
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == n)]
fn id(n: i64) -> i64 {
    apply(#[thrust_macros::ensures(result == x)] |x: i64| -> i64 { x }, n)
}

fn main() {}
