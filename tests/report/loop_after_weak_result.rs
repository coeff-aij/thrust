#[thrust_macros::requires(x >= 0)]
#[thrust_macros::ensures(true)]
fn id(x: i32) -> i32 {
    x
}

fn main() {
    let mut n = id(1);
    while n < 3 {
        thrust_macros::invariant!(|n: i32| n >= 0);
        n += 1;
    }
}
