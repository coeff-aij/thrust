use thrust_models::model::Int;

#[thrust_macros::context]
#[thrust_macros::requires(n >= 0)]
#[thrust_macros::ensures(result == n)]
fn count_up(n: i64) -> i64 {
    let mut i: i64 = 0;
    while i < n {
        thrust_macros::invariant!(i <= n);
        i += 1;
    }
    let _last = thrust_macros::ghost!(|| -> Int { i - 1 });
    thrust_macros::proof_assert!(_last == n - 1);
    i
}

#[thrust::trusted]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn print(n: i64) {
    println!("{n}");
}

fn main() {
    let n = count_up(3);
    assert!(n == 3);
    print(n);
}
