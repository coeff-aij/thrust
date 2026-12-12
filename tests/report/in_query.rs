fn uncalled(x: i64) -> i64 {
    x + 1
}

fn called(x: i64) -> i64 {
    x + 1
}

fn main() {
    assert!(called(1) == 2);
}
