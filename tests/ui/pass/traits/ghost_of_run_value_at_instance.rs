//@check-pass
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A ghost made of a value that the program computed has what the type of the value states, also of the
// arrays inside it, where it is passed to a function or a lemma over a type parameter.

use thrust_macros::{context, ensures, ghost, law, lemma, predicate, requires, use_lemma};
use thrust_models::{
    model::{Int, Seq},
    Ghost, Model,
};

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
#[requires(0 <= i && i < v.len())]
#[ensures(T::good(v[i]))]
fn at<T: Good>(v: Ghost<Vec<T>>, i: Ghost<Int>) {}

#[context]
#[requires(true)]
#[ensures(match o { Some(x) => T::good(x), None => true })]
fn in_option<T: Good>(o: Ghost<Option<T>>) {}

#[context]
#[requires(true)]
#[ensures(match l { List::Cons(x, _) => T::good(x), List::Nil => true })]
fn first<T: Good>(l: Ghost<List<'static, T>>) {}

#[context]
#[lemma]
#[requires(0 <= i && i < v.len())]
#[ensures(T::good(v[i]))]
fn good_at<T: Good>(v: Ghost<Vec<T>>, i: Ghost<Int>) {}

#[requires(v.len() > 0)]
#[ensures(v[0].len() == 2)]
fn of_vec(v: Vec<[i64; 2]>) {
    let g: Ghost<Vec<[i64; 2]>> = ghost!(|v: Vec<[i64; 2]>| -> Vec<[i64; 2]> { v });
    at::<[i64; 2]>(g, ghost!(|| -> Int { 0 }));
}

#[requires(v.len() > 0)]
#[ensures(v[0].len() == 2)]
fn by_lemma(v: Vec<[i64; 2]>) {
    use_lemma!(
        good_at::<[i64; 2]>(
            ghost!(|v: Vec<[i64; 2]>| -> Vec<[i64; 2]> { v }),
            ghost!(|| -> Int { 0 })
        )
    );
}

#[requires(true)]
#[ensures(match o { Some(x) => x.len() == 2, None => true })]
fn of_option(o: Option<[i64; 2]>) {
    let g: Ghost<Option<[i64; 2]>> = ghost!(|o: Option<[i64; 2]>| -> Option<[i64; 2]> { o });
    in_option::<[i64; 2]>(g);
}

#[requires(true)]
#[ensures(match l { List::Cons(x, _) => x.len() == 2, List::Nil => true })]
fn of_list(l: List<'static, [i64; 2]>) {
    let g: Ghost<List<'static, [i64; 2]>> =
        ghost!(|l: List<'static, [i64; 2]>| -> List<'static, [i64; 2]> { l });
    first::<[i64; 2]>(g);
}

fn main() {}
