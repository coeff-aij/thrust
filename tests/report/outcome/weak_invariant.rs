// The assertion holds in the only run, but the invariant does not say so.
fn main() {
    let mut x: i64 = 0;
    while x != 10 {
        thrust_macros::invariant!(|x: i64| true);
        x += 1;
        assert!(x <= 10);
    }
}
