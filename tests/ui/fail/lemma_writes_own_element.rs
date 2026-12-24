//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A write to an element of a lemma's own array gives the element the value written, no other.
#[thrust_macros::lemma]
#[thrust_macros::requires(i < 3)]
#[thrust_macros::ensures(result == x)]
fn written(x: i64, i: usize) -> i64 {
    let mut a = [x, x, x];
    a[i] += 1;
    a[i]
}

fn main() {}
