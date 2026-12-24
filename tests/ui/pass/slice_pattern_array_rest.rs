//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// What a slice pattern leaves of an array is an array of the length that is left, whether it is
// bound by value or by reference, at the end or in the middle.
fn sum_of_rest(s: [i64; 3]) -> i64 {
    let [_, rest @ ..] = s;
    rest[0] + rest[1]
}

fn main() {
    let s = [1i64, 2, 3, 4];
    let [_, rest @ ..] = &s;
    assert!(rest.len() == 3 && rest[0] == 2 && rest[2] == 4);
    let [_, middle @ .., _] = &s;
    assert!(middle.len() == 2 && middle[1] == 3);
    let [_, inner @ ..] = rest;
    assert!(inner.len() == 2 && inner[0] == 3);
    assert!(sum_of_rest([1, 2, 3]) == 5);
}
