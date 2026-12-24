#[thrust_macros::requires(true)]
fn included<T>(t: T) -> T {
    thrust_macros::proof_assert!(|t: T| true);
    t
}
