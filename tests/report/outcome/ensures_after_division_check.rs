// `f(i32::MIN)` panics at the division, whose check rustc keeps without overflow checks.
#[thrust_macros::ensures(x != -2147483648)]
fn f(x: i32) -> i32 {
    x / -1
}

fn main() {
    f(2);
}
