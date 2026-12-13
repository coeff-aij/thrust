//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A contract attribute written where it does not belong, or on a closure that cannot carry it,
// is an error that says so.
fn main() {
    let _ = #[thrust_macros::requires(true)] 1 + 2; //~ ERROR: applies to a function or a closure expression
    let _ = #[thrust_macros::ensures(true)] 1 + 2; //~ ERROR: applies to a function or a closure expression
    let _ = #[thrust_macros::captures(x: i32)] 1 + 2; //~ ERROR: applies to a closure expression
    let _ = #[thrust_macros::closure_hist_inv(true)] 1 + 2; //~ ERROR: applies to a closure expression
    let _ = #[inline] #[thrust_macros::requires(true)] |x: i32| x; //~ ERROR: cannot carry other attributes
}

#[thrust_macros::captures(x: i32)] //~ ERROR: applies to a closure expression
fn on_fn() {}

#[thrust_macros::closure_hist_inv(true)] //~ ERROR: applies to a closure expression
fn on_fn_too() {}

fn syntax_error() {
    let _ = #[thrust_macros::requires(true)] |x: i32| -> i32 { x + }; //~ ERROR: expected expression
    //~^ ERROR: unexpected end of input
}
