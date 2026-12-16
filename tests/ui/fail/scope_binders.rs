//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// Formulas that name the variables in scope without a binder for them: `#[thrust_macros::context]`
// fills the binder list from each variable's declaration, and a binder is written only for a
// variable whose declaration does not write its type.
use thrust_macros::ensures;
use thrust_models::model::Int;

#[ensures(result == x + 1)]
fn declared(x: i64) -> i64 {
    let y: i64 = x + 1;
    let z = y;
    let g = thrust_macros::ghost!(|| -> Int { y });
    thrust_macros::proof_assert!(z == x + 1 && g == y);
    z
}

#[ensures(!x == *x + 1)]
fn entry_value(x: &mut i64) {
    *x += 1;
    thrust_macros::proof_assert!(*x == *old!(x) + 1);
}

#[ensures(result == 3)]
fn shadowed() -> i64 {
    let x: i64 = 1;
    let y: i64 = {
        let x: i64 = 2;
        thrust_macros::proof_assert!(x == 1);
        x
    };
    thrust_macros::proof_assert!(x == 1 && y == 2);
    x + y
}

#[ensures(result == n)]
fn untyped_binder(n: i64) -> i64 {
    let i = n;
    thrust_macros::proof_assert!(|i: i64| i == n);
    i
}


const ZERO: i64 = 0;

// `ZERO` in the arm's pattern is the constant, which the formula reads as such.
#[ensures(result == n)]
fn constant_pattern(n: i64) -> i64 {
    match n {
        ZERO => {
            thrust_macros::proof_assert!(|n: i64| n == ZERO);
            0
        }
        _ => n,
    }
}

// A function declared in the body reads its own parameters.
#[ensures(result == n + 1)]
fn nested(n: i64) -> i64 {
    #[ensures(result == m + 1)]
    fn inner(m: i64) -> i64 {
        let k: i64 = m + 1;
        thrust_macros::proof_assert!(k == m + 1);
        k
    }
    inner(n)
}

fn main() {}
