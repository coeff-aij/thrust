#[thrust_macros::requires(x > 0)]
#[thrust_macros::ensures(true)]
fn show(x: i64) {
    assert!(x > 0);
}

fn main() {
    let [f] = [show as fn(i64)];
    f(1);
}
