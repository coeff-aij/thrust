fn main() {
    let d = 5;
    let mut i = 0;
    let _ = 10 / d;
    while i < 3 {
        thrust_macros::invariant!(|i: i32| i >= 1);
        i += 1;
    }
}
