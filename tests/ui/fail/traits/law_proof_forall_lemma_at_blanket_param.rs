//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A blanket impl's proof of a law that uses the law through `use_lemma!(forall(..))` at the
// impl's own type parameter uses the law being proved: it is rejected as a direct call is
// (`fail/traits/law_proof_self_call.rs`), only a type parameter strictly inside the self type is
// allowed.

use thrust_macros::{context, law, logic};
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

trait Base {}

impl Base for i64 {}

#[context]
impl<T: Base + Model> Ident for T
where
    <T as Model>::Ty: Model<Ty = <T as Model>::Ty>,
{
    #[logic]
    #[thrust::opaque]
    fn id(n: usize) -> usize {
        n + 1
    }

    #[law]
    fn id_is_n(n: usize) {
        thrust_macros::use_lemma!(forall(|m: usize| <T as Ident>::id_is_n(m))); //~ ERROR: a law's proof uses a law only at a type parameter strictly inside the impl's self type
    }
}

fn main() {}
