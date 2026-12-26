#[thrust_macros::ensures(result >= 0)]
fn five() -> i32 {
    5
}

fn main() {
    let mut n = five();
    while n < 9 {
        thrust_macros::invariant!(|n: i32| n >= 5);
        n += 1;
    }
}
