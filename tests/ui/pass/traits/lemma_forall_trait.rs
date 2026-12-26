//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `fail/traits/lemma_forall_trait.rs`: a trait's lemma used at every value. At the
// impl's type `X` the use of `id_is_n`, which the trait leaves without a contract, is the impl's
// lemma, whose contract is what gives `id(k) == k` (`id` is opaque); at a type parameter the use
// of `id_is_n_given` is the trait's lemma, whose contract is its premise.

use thrust_macros::{lemma, logic};
use thrust_models::forall;
use thrust_models::model::UInt;
use thrust_models::Model;

trait Ident: Model
where
    <Self as Model>::Ty: Model<Ty = <Self as Model>::Ty>,
{
    #[logic]
    fn id(n: usize) -> usize;

    // Each impl writes what it proves.
    #[lemma]
    fn id_is_n(n: usize) {}

    // What the trait's own body proves, at a type parameter: its premise.
    #[lemma]
    #[thrust_macros::requires(Self::id(n) == n)]
    #[thrust_macros::ensures(Self::id(n) == n)]
    fn id_is_n_given(n: usize) {}
}

struct X;
impl Model for X { type Ty = Self; }

impl Ident for X {
    #[logic]
    #[thrust::opaque]
    fn id(n: usize) -> usize {
        n
    }

    #[thrust::reveal]
    #[lemma]
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(X::id(n) == n)]
    fn id_is_n(n: usize) {}
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(forall(|k: UInt| 0 <= k ==> X::id(k) == k))]
fn at_concrete() {
    thrust_macros::use_lemma!(forall(|m: usize| <X as Ident>::id_is_n(m)));
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(forall(|k: UInt| 0 <= k && T::id(k) == k ==> T::id(k) == k))]
fn at_param<T: Ident>()
where
    <T as Model>::Ty: Model<Ty = <T as Model>::Ty>,
{
    thrust_macros::use_lemma!(forall(|m: usize| <T as Ident>::id_is_n_given(m)));
}
fn main() {
    at_concrete();
    at_param::<X>();
}
