// `f(i32::MAX)` panics at the addition and returns nothing, so it keeps its `ensures`.
#[thrust_macros::requires(x > 0)]
#[thrust_macros::ensures(result > 0)]
fn f(x: i32) -> i32 {
    let y = x + 1;
    y
}

fn main() {
    f(1);
}
