#[thrust_macros::requires(x > 0)]
#[thrust_macros::ensures(result == x)]
fn positive(x: i64) -> i64 {
    x
}

fn main() {
    positive(0);
}
