#[thrust_macros::logic]
fn one_less(n: usize) -> usize {
    n - 1
}

#[thrust_macros::ensures(result == one_less(n) || n == 0)]
fn previous(n: usize) -> usize {
    if n == 0 { 0 } else { n - 1 }
}

fn main() {}
