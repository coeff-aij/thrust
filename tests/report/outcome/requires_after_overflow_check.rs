// `f(i32::MAX)` panics at the addition and does not call `g`.
#[thrust_macros::requires(n > 0)]
#[thrust_macros::ensures(true)]
fn g(n: i32) {
    let _ = n;
}

#[thrust_macros::requires(a > 0)]
#[thrust_macros::ensures(true)]
fn f(a: i32) {
    g(a + 1);
}

fn main() {
    f(1);
}
