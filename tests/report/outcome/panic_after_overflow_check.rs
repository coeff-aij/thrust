// The run panics at the addition in `next` and does not reach the assertion.
fn next(x: i32) -> i32 {
    x + 1
}

fn main() {
    let y = next(2147483647);
    assert!(y > 0);
}
