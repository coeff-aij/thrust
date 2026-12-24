//@compile-flags: -Adead_code -C debug-assertions=off -Aunused
use thrust_macros::predicate;
use thrust_models::model::Int;
// A type of the injected `std.rs` is not defined in the crate either.
impl Invariant for Int { //~ ERROR: `Invariant` can be implemented only for a type defined in this crate
    #[predicate]
    fn invariant(self) -> bool {
        true
    }
}
fn main() {}
