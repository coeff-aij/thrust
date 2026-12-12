fn main() {
    let a = 2_i64;
    thrust_macros::proof_assert!(|a: i64| a == 2);
    thrust_macros::proof_assert!(|a: i64| a + 1 == 3);
}
