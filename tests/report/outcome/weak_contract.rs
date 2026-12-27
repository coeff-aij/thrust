// The assertion holds in the only run, but the contract does not say so.
#[thrust_macros::ensures(true)]
fn five() -> i64 {
    5
}

fn main() {
    assert!(five() == 5);
}
