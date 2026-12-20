//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A law's proof that uses a law through `use_lemma!(forall(..))` uses it at a type parameter
// only: here it uses the law it proves at the impl's own type `X`, which would prove the law from
// itself. The twin is `pass/traits/lemma_forall_trait.rs`, which uses the law at `X` outside a
// law's proof.

use thrust_macros::{law, logic};
use thrust_models::Model;

trait Ident: Model
where
    <Self as Model>::Ty: Model<Ty = <Self as Model>::Ty>,
{
    #[logic]
    fn id(n: usize) -> usize;

    #[law]
    #[thrust_macros::ensures(Self::id(n) == n)]
    fn id_is_n(n: usize);
}

struct X;
impl Model for X {
    type Ty = Self;
}

impl Ident for X {
    #[logic]
    #[thrust::opaque]
    fn id(n: usize) -> usize {
        n + 1
    }

    #[law]
    fn id_is_n(n: usize) {
        thrust_macros::use_lemma!(forall(|m: usize| <X as Ident>::id_is_n(m))); //~ ERROR: calls only
    }
}

fn main() {}
