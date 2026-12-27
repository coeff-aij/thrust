#[thrust_macros::ensures(result == x)]
fn small(x: i64) -> i64 {
    assert!(x != 100);
    x
}

fn main() {
    small(1);
}
