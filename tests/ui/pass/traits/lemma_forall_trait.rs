//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `fail/traits/lemma_forall_trait.rs`: a trait's lemma used at every value. The
// trait's lemma has no contract: at the impl's type `X` the use is the impl's lemma, whose
// contract is what gives `id(k) == k` (`id` is opaque).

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

    // Each impl states and proves what it is at its type.
    #[lemma]
    fn id_is_n(n: usize) {}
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
    thrust_macros::use_lemma!(forall(|m: usize| <T as Ident>::id_is_n(m)));
}
fn main() {
    at_concrete();
    at_param::<X>();
}
