fn next(x: i64) -> i64 {
    if x == 0 { 1 } else { 2 }
}

fn main() {
    let mut x = 0;
    while x != 2 {
        x = next(x);
        assert!(x == 1);
    }
}
