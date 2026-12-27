//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    thrust_models::exists(|x| res == Ok(x) && result == x)
    || thrust_models::exists(|code| res == Err(code) && result == code)
)]
fn value_or_code(res: Result<i64, i64>) -> i64 {
    res.unwrap_or_else(|code| -code)
}

// The closure is called only for an `Err`.
#[thrust_macros::requires(thrust_models::forall(|code| res == Err(code) ==> code != 0))]
#[thrust_macros::ensures(true)]
fn check(res: Result<i64, i64>) {
    let _ = res.unwrap_or_else(|code| {
        assert!(code != 0);
        code
    });
}

fn main() {
    let mut calls: i64 = 0;
    let count = move |code: i64| -> i64 {
        calls += 1;
        calls + code
    };
    let res: Result<i64, i64> = Err(2);
    assert!(res.unwrap_or_else(count) == 3);
}
