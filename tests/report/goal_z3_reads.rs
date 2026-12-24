#[thrust_macros::ensures(result < 70707)]
fn twice(x: i64) -> i64 {
    2 * x
}

fn main() {
    let mut v = Vec::new();
    v.push(twice(1));
    assert!(v.len() == 1);
}
