fn mul(x: i64, y: i64) -> i64 {
    let mut r = 0;
    let mut i = 0;
    while i < y {
        r += x;
        i += 1;
    }
    r
}

fn main() {
    let a = mul(700, 900);
    let b = mul(900, 700);
    assert!(a == b);
}
