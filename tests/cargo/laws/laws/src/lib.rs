use thrust_macros::{ensures, law, predicate};

// Each crate has a `Model` of its own; a type of another crate needs this one for `L`.
pub use thrust_models::Model;

pub trait L<A> {
    #[predicate]
    fn r() -> bool;

    #[law]
    #[ensures(<Self as L<A>>::r())]
    fn always();
}
