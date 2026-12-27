//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/traits/ghost_of_run_value_at_instance.rs`: the list holds an empty sequence, which is
// no `[i64; 2]`.

use thrust_macros::{context, ensures, ghost, law, predicate, requires};
use thrust_models::{model::Seq, Ghost, Model};

#[derive(Clone, Copy)]
enum List<'a, T> {
    Nil,
    Cons(T, &'a List<'a, T>),
}

impl<'a, T: Model> Model for List<'a, T>
where
    T::Ty: 'a,
{
    type Ty = List<'a, T::Ty>;
}

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Good for [i64; 2] {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == 2
    }

    fn all_good(x: Self) {}
}

#[context]
#[requires(true)]
#[ensures(match l { List::Cons(x, _) => T::good(x), List::Nil => true })]
fn first<T: Good>(l: Ghost<List<'static, T>>) {}

fn main() {
    let nil: List<'static, [i64; 2]> = List::Nil;
    let g: Ghost<List<'static, [i64; 2]>> =
        ghost!(|nil: List<'static, [i64; 2]>| -> List<'static, [i64; 2]> {
            List::Cons(Seq::empty(), &nil)
        });
    first::<[i64; 2]>(g);
}
