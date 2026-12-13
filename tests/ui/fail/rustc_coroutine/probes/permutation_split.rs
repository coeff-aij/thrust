//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables -A unused_parens
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300 THRUST_TRY_SPECS=1 THRUST_EMIT_ALL_CLAUSES=1

// THRUST_EMIT_ALL_CLAUSES: PCSat exceeds the wrapper's memory on the query without the clauses
// pruning leaves out and answers the whole one; remove it once the solver answers the pruned query.

use thrust_models::model::{Int, Seq};
use thrust_models::{forall, Ghost, Model};


// `layout()`'s split of univariant's memory order at `b_start`, over a generic `FieldIdx`: the
// order is a permutation of `0..n` (`arbitrary_of`, stated by `index_is`), the loop is rustc's,
// and the counting lemmas of thrust/lemmas.rs give that the second part has at least
// `n - b_start` entries, each below `n - b_start`, which `invert_bijective_mapping` and the
// variants need. `Idx` is the case study's, with `index_logic` and its law.
#[thrust_macros::context]
trait Idx: Copy + Model
where
    <Self as Model>::Ty: Model<Ty = <Self as Model>::Ty>,
{
    #[thrust_macros::predicate]
    fn can_new(idx: USize) -> bool;

    #[thrust_macros::predicate]
    fn index_is(self, i: USize) -> bool;

    #[thrust_macros::logic]
    fn index_logic(self) -> USize;

    #[thrust_macros::requires(Self::can_new(idx))]
    #[thrust_macros::ensures(Self::index_is(result, idx))]
    fn new(idx: usize) -> Self;

    #[thrust_macros::ensures(Self::index_is(self, result))]
    fn index(self) -> usize;

    #[thrust_macros::law]
    #[thrust_macros::ensures(
        Self::index_logic(*a) >= 0
            && Self::index_is(*a, Self::index_logic(*a))
            && forall(|i: USize| Self::index_is(*a, i) ==> i == Self::index_logic(*a))
    )]
    fn index_logic_is(a: &Self);
}

#[thrust_macros::context]
impl Idx for u32 {
    #[thrust_macros::predicate]
    fn can_new(idx: USize) -> bool {
        idx <= 4294967295usize
    }

    #[thrust_macros::predicate]
    fn index_is(self, i: USize) -> bool {
        i == self
    }

    #[thrust_macros::logic]
    fn index_logic(self) -> USize {
        self
    }

    fn new(idx: usize) -> Self {
        assert!(idx <= u32::MAX as usize);
        idx as u32
    }

    fn index(self) -> usize {
        self as usize
    }

    fn index_logic_is(a: &u32) {}
}

// The counting library of tests/lib, over the model of a vector of indices.
#[path = "../../../../lib/mod.rs"]
mod index_lib;
use index_lib::index_count::{cnt_ge, distinct, permutation_split};
use index_lib::{IndexSeq, USize};

#[thrust_macros::context]
impl<I: Idx> IndexSeq for Vec<I>
where
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
{
    #[thrust_macros::logic]
    fn at(self, i: USize) -> USize {
        I::index_logic(self[i])
    }

    #[thrust_macros::law]
    fn at_nonneg(s: &Vec<I>, i: USize) {
        thrust_macros::use_lemma!(forall(|x: I| index_logic_nonneg(x)));
    }
}

#[thrust_macros::lemma]
#[thrust_macros::ensures(I::index_logic(x) >= 0)]
fn index_logic_nonneg<I: Idx>(x: I)
where
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
{
    I::index_logic_is(&x);
}

// `distinct` from the memory order's injectivity as `arbitrary_of` states it.
#[thrust_macros::lemma]
#[thrust_macros::requires(
    forall(|k: USize, k2: USize, i: USize|
        !(0 <= k && k < n && 0 <= k2 && k2 < n && !(k == k2) && I::index_is(s[k], i))
            || !I::index_is(s[k2], i))
)]
#[thrust_macros::ensures(distinct::<Vec<I>>(s, n))]
fn distinct_of_injective<I: Idx>(s: Ghost<Vec<I>>, n: usize)
where
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
{
}

// The arm of `layout()` that splits the order, with `Vec` for `IndexVec` and the second part
// returned with its length.
#[thrust_macros::context]
#[thrust_macros::requires(
    in_memory_order.len() == n
        && b_start <= n
        && forall(|k: USize| !(0 <= k && k <= n) || FieldIdx::can_new(k))
        && forall(|k: USize, i: USize|
            !(0 <= k && k < n && FieldIdx::index_is(in_memory_order[k], i)) || i < n)
        && forall(|k: USize, k2: USize, i: USize|
            !(0 <= k && k < n && 0 <= k2 && k2 < n && !(k == k2)
                && FieldIdx::index_is(in_memory_order[k], i))
                || !FieldIdx::index_is(in_memory_order[k2], i))
)]
#[thrust_macros::ensures(
    result.len() >= n - b_start + 1
        && forall(|k: USize, i: USize|
            !(0 <= k && k < result.len() && FieldIdx::index_is(result[k], i)) || i < result.len())
)]
fn split<FieldIdx: Idx>(in_memory_order: Vec<FieldIdx>, n: usize, b_start: usize) -> Vec<FieldIdx>
where
    <FieldIdx as Model>::Ty: Model<Ty = <FieldIdx as Model>::Ty>,
{
    let order = thrust_macros::ghost!(|in_memory_order: Vec<FieldIdx>| -> Vec<FieldIdx> {
        in_memory_order
    });
    thrust_macros::use_lemma!(distinct_of_injective(order, n));
    let mut in_memory_order_a = Vec::<FieldIdx>::new();
    let mut in_memory_order_b = Vec::<FieldIdx>::new();
    for i in in_memory_order {
        thrust_macros::invariant!(
            |iter: std::vec::IntoIter<FieldIdx>,
             iter_old: Ghost<std::vec::IntoIter<FieldIdx>>,
             produced: Ghost<Seq<<FieldIdx as Model>::Ty>>,
             order: Ghost<Vec<FieldIdx>>,
             in_memory_order_a: Vec<FieldIdx>,
             in_memory_order_b: Vec<FieldIdx>,
             n: usize,
             b_start: usize| {
                iter_old.0 == order
                    && iter_old.1 == 0
                    && order.len() == n
                    && b_start <= n
                    && forall(|k: USize| !(0 <= k && k <= n) || FieldIdx::can_new(k))
                    && forall(|k: USize, i: USize|
                        !(0 <= k && k < n && FieldIdx::index_is(order[k], i)) || i < n)
                    && distinct::<Vec<FieldIdx>>(order, n)
                    && in_memory_order_a.len() + in_memory_order_b.len() == produced.len()
                    && in_memory_order_b.len() == cnt_ge::<Vec<FieldIdx>>(order, produced.len(), b_start)
                    && forall(|k: USize|
                        !(0 <= k && k < in_memory_order_b.len())
                            || FieldIdx::index_logic(in_memory_order_b[k]) < n - b_start)
            }
        );
        if let Some(j) = i.index().checked_sub(b_start) {
            in_memory_order_b.push(FieldIdx::new(j));
        } else {
            in_memory_order_a.push(i);
        }
    }
    thrust_macros::use_lemma!(permutation_split(order, n, b_start));
    in_memory_order_b
}

fn main() {}
