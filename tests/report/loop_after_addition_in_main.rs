fn main() {
    let d = 5;
    let mut i = 0;
    let _ = d + 1;
    while i < 3 {
        thrust_macros::invariant!(|i: i32| i >= 1);
        i += 1;
    }
}
