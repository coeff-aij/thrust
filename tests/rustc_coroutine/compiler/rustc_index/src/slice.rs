use slice::IterMut;
use thrust_macros::{context, ensures, lemma, predicate, requires};
use thrust_models::Model;
use thrust_models::implies;
use crate::thrust_models;
use std::marker::PhantomData;
use std::ops::{Index, IndexMut};
use std::slice::{self, SliceIndex};

use thrust_models::{forall, Ghost};
use thrust_models::model::Seq;

use crate::rustc_index::{Idx, IdxRange, IndexVec, IntoSliceIdx};
use crate::case_study::USize;
use crate::case_study::index_lib::index_sum::permutation_sum;
use crate::case_study::lemmas::inverse_permutation;
use crate::{IteratorSpec, SliceIndexSpec};

#[derive(PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct IndexSlice<I: Idx, T> {
    _marker: PhantomData<fn(&I)>,
    pub raw: [T],
}

/// Own iterator standing in for
/// `raw.iter().enumerate().map(|(n, t)| (I::new(n), t))`: yields
/// `(I::new(0), &raw[0])`, ..., `(I::new(len - 1), &raw[len - 1])`.
pub struct IterEnumerated<'a, I: Idx, T> {
    raw: &'a [T],
    pos: usize,
    marker: PhantomData<I>,
}

#[context]
impl<'a, I: Idx + Model, T: Model> Iterator for IterEnumerated<'a, I, T>
{
    type Item = (I, &'a T);

    fn next(&mut self) -> Option<(I, &'a T)> {
        if self.pos < self.raw.len() {
            let n = self.pos;
            self.pos += 1;
            Some((I::new(n), &self.raw[n]))
        } else {
            None
        }
    }
}

impl<'a, I: Idx + Model, T: Model> IteratorSpec for IterEnumerated<'a, I, T>
{
    // `next` builds `I::new(pos)`, so the invariant carries `can_new` of the positions left.
    #[predicate]
    fn inv(self) -> bool {
        0 <= self.1 && self.1 <= self.0.len()
        && forall(|k: USize| implies(self.1 <= k && k < self.0.len(), <I as Idx>::can_new(k)))
    }

    #[predicate]
    fn produces(self, visited: Vec<Self::Item>, o: Self) -> bool {
        self.0 == o.0
        && self.1 <= o.1 && o.1 <= self.0.len()
        && visited.len() == o.1 - self.1
        && forall(|i: USize|
            implies(
                0 <= i && i < visited.len(),
                <I as Idx>::index_is(visited[i].0, self.1 + i)
                && visited[i].1 == &self.0[self.1 + i]
            ))
    }

    #[predicate]
    fn completed(&mut self) -> bool {
        (*self).1 >= (*self).0.len() && *self == !self
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: Seq<<Self::Item as Model>::Ty>,
        b: &Self,
        bc: Seq<<Self::Item as Model>::Ty>,
        c: &Self,
    ) {
    }
}

// The last item of a sequence the iterator produces is the entry right after the items before it,
// with its index: a `Map` over the iterator reads its closure's `requires` at that item in
// `preservation_inv`, where the sequence is `s.push(e1).push(e2)`.
impl<'a, I: Idx + Model, T: Model> IterEnumerated<'a, I, T> {
    #[ensures(forall(|
        s: Seq<<(I, &'a T) as Model>::Ty>,
        e: <(I, &'a T) as Model>::Ty,
        o: <Self as Model>::Ty
    |
        <Self as IteratorSpec>::produces(*it, s.push(e), o)
        ==> ((*it).1 + s.len() < (*it).0.len()
            && <I as Idx>::index_is(e.0, (*it).1 + s.len())
            && e.1 == &(*it).0[(*it).1 + s.len()])))]
    #[lemma]
    pub fn yields_last(it: &Self) {}
}

impl<I: Idx, T> IndexSlice<I, T> {
    // Trusted: the body is an unsafe cast through a raw pointer, which Thrust does not model.
    // `IndexSlice` is `repr(transparent)` over `[T]`, so the cast is the identity on the
    // sequence, which is what the contract says.
    #[inline]
    #[thrust::trusted]
    #[requires(true)]
    #[ensures(*result == *raw)]
    pub const fn from_raw(raw: &[T]) -> &Self {
        let ptr: *const [T] = raw;

        unsafe { &*(ptr as *const Self) }
    }

    // Trusted, as `from_raw`: an unsafe cast of the `&mut` through a raw pointer, the identity
    // on the sequence before and after the borrow.
    #[inline]
    #[thrust::trusted]
    #[requires(true)]
    #[ensures(*result == *raw && !result == !raw)]
    pub fn from_raw_mut(raw: &mut [T]) -> &mut Self {
        let ptr: *mut [T] = raw;

        unsafe { &mut *(ptr as *mut Self) }
    }

    #[inline]
    #[requires(true)]
    #[ensures(result == (*self).len())]
    pub const fn len(&self) -> usize {
        self.raw.len()
    }

    #[inline]
    #[requires(<I as Idx>::can_new((*self).len()))]
    #[ensures(<I as Idx>::index_is(result, (*self).len()))]
    pub fn next_index(&self) -> I {
        I::new(self.len())
    }

    #[inline]
    pub fn iter(&self) -> slice::Iter<'_, T> {
        self.raw.iter()
    }

    #[inline]
    pub fn iter_enumerated(&self) -> IterEnumerated<'_, I, T> {
        let _ = I::new(self.len());
        IterEnumerated {
            raw: &self.raw,
            pos: 0,
            marker: PhantomData,
        }
    }

    #[inline]
    #[requires(<I as Idx>::can_new((*self).len()))]
    #[ensures(result.start == 0 && result.end == (*self).len())]
    pub fn indices(&self) -> IdxRange<I> {
        let _ = I::new(self.len());
        IdxRange::new(0, self.len())
    }
}

impl<I: Idx, T: Model> IndexSlice<I, T>
{
    #[inline]
    #[requires(true)]
    #[ensures(
        result.0 == *self && result.1 == !self && result.2 == 0 && (!self).len() == (*self).len()
    )]
    pub fn iter_mut(&mut self) -> IterMut<'_, T> {
        self.raw.iter_mut()
    }
}

#[context]
impl<I: Idx + Model, J: Idx + Model> IndexSlice<I, J> {
    // rustc's two `debug_assert_eq!`s are `assert_eq!`s without their messages: the indices of
    // `self` and of the inverse each sum to `0 + 1 + ... + (len - 1)`. The body also panics when an
    // element is not below the length (`inverse[i2]`) or an index up to the length cannot be built
    // (`iter_enumerated`). The first assertion holds when `self` is a permutation of `0..len`:
    // indices below the length and distinct.
    #[requires(forall(|k: USize| 0 <= k && k <= (*self).len() ==> <I as Idx>::can_new(k)))]
    #[requires(forall(|k: USize, i: USize|
        0 <= k && k < (*self).len() && <J as Idx>::index_is((*self)[k], i) ==> i < (*self).len()))]
    #[requires(forall(|k: USize, k2: USize|
        0 <= k && k < k2 && k2 < (*self).len()
        ==> <J as Idx>::index_logic((*self)[k]) != <J as Idx>::index_logic((*self)[k2])))]
    // The inverse has the same length, and each entry is a position of `self` (or the `new(0)` it
    // starts from), so below the length.
    #[ensures(result.len() == (*self).len())]
    #[ensures(forall(|k: USize, i: USize|
        0 <= k && k < result.len() && <I as Idx>::index_is(result[k], i) ==> i < result.len()))]
    pub fn invert_bijective_mapping(&self) -> IndexVec<J, I> {
        // The sums are those of `permutation_sum`'s two sequences: the items the `Map` yields, the
        // indices of `self` in order, and those the range yields, `0..len`.
        #[cfg(not(thrust_invert_assert_fail))]
        thrust_macros::use_lemma!(forall(
            |m: Ghost<Seq<USize>>, r: Ghost<Seq<USize>>| permutation_sum(
                thrust_macros::ghost!(|self: &Self| -> IndexVec<I, J> { *self }),
                self.len(),
                m,
                r,
            )
        ));
        #[cfg(not(thrust_invert_assert_fail))]
        assert_eq!(
            self.iter()
                .map(#[ensures(result == <J as Idx>::index_logic(*x))] |x: &J| -> u128 {
                    x.index() as u128
                })
                .sum::<u128>(),
            (0..self.len() as u128).sum::<u128>(),
        );
        // The fail twin (tests/ui/fail/rustc_coroutine/invert_assert.rs): one more in the range,
        // false for a non-empty `self`.
        #[cfg(thrust_invert_assert_fail)]
        assert_eq!(
            self.iter()
                .map(#[ensures(result == <J as Idx>::index_logic(*x))] |x: &J| -> u128 {
                    x.index() as u128
                })
                .sum::<u128>(),
            (0..self.len() as u128 + 1).sum::<u128>(),
        );

        let mut inverse = IndexVec::from_elem_n(Idx::new(0), self.len());
        for (i1, &i2) in self.iter_enumerated() {
            // `self` is a permutation (the `requires`), and entry `index(self[p])` of the inverse
            // is `p` for the positions `p` produced so far.
            thrust_macros::invariant!(|
                iter: IterEnumerated<'_, I, J>,
                iter_old: Ghost<IterEnumerated<'_, I, J>>,
                produced: Ghost<Seq<<(I, &J) as Model>::Ty>>,
                inverse: IndexVec<J, I>,
                self: &Self
            |
                *iter_old.0 == *self
                && iter_old.1 == 0
                && forall(|k: USize, i: USize|
                    0 <= k && k < (*self).len() && <J as Idx>::index_is((*self)[k], i)
                    ==> i < (*self).len())
                && forall(|k: USize, k2: USize|
                    0 <= k && k < k2 && k2 < (*self).len()
                    ==> <J as Idx>::index_logic((*self)[k]) != <J as Idx>::index_logic((*self)[k2]))
                && inverse.len() == (*self).len()
                && forall(|k: USize, i: USize|
                    0 <= k && k < inverse.len() && <I as Idx>::index_is(inverse[k], i)
                    ==> i < inverse.len())
                && forall(|p: USize|
                    0 <= p && p < produced.len()
                    ==> (<I as Idx>::index_logic(inverse[<J as Idx>::index_logic((*self)[p])])
                        == p)));
            inverse[i2] = i1;
        }

        // The fail twin tests/ui/fail/rustc_coroutine/invert_after_loop.rs: false for a non-empty
        // `self`, which reaches this point only through the loop.
        #[cfg(thrust_invert_after_loop_fail)]
        assert!(inverse.len() == 0);

        // The inverse of a permutation is one, and its indices sum as those of `self`.
        thrust_macros::use_lemma!(inverse_permutation(
            thrust_macros::ghost!(|self: &Self| -> IndexVec<I, J> { *self }),
            thrust_macros::ghost!(|inverse: IndexVec<J, I>| -> IndexVec<J, I> { inverse }),
            self.len(),
        ));
        #[cfg(not(thrust_invert_assert_fail))]
        thrust_macros::use_lemma!(forall(
            |m: Ghost<Seq<USize>>, r: Ghost<Seq<USize>>| permutation_sum(
                thrust_macros::ghost!(|inverse: IndexVec<J, I>| -> IndexVec<J, I> { inverse }),
                inverse.len(),
                m,
                r,
            )
        ));
        let index_of = #[ensures(result == <I as Idx>::index_logic(*x))] |x: &I| -> u128 {
            x.index() as u128
        };
        #[cfg(not(thrust_invert_assert_fail))]
        assert_eq!(
            inverse.iter().map(index_of).sum::<u128>(),
            (0..inverse.len() as u128).sum::<u128>(),
        );
        // The fail twin: one more than the range's sum, false for every length.
        #[cfg(thrust_invert_assert_fail)]
        assert_eq!(
            inverse.iter().map(index_of).sum::<u128>(),
            (0..inverse.len() as u128).sum::<u128>() + 1,
        );

        inverse
    }
}

impl<I: Idx, T: Model, R: IntoSliceIdx<I, [T]>> Index<R> for IndexSlice<I, T>
where
    <R as IntoSliceIdx<I, [T]>>::Output: SliceIndexSpec<T>,
    <<R as IntoSliceIdx<I, [T]>>::Output as SliceIndex<[T]>>::Output: Model,
{
    type Output = <R::Output as SliceIndex<[T]>>::Output;

    #[inline]
    fn index(&self, index: R) -> &Self::Output {
        #[cfg(thrust_index_body_fail)]
        panic!();
        #[cfg(not(thrust_index_body_fail))]
        &self.raw[index.into_slice_idx()]
    }
}

impl<I: Idx, T: Model, R: IntoSliceIdx<I, [T]>> IndexMut<R> for IndexSlice<I, T>
where
    <R as IntoSliceIdx<I, [T]>>::Output: SliceIndexSpec<T>,
    <<R as IntoSliceIdx<I, [T]>>::Output as SliceIndex<[T]>>::Output: Model,
{
    #[inline]
    fn index_mut(&mut self, index: R) -> &mut Self::Output {
        &mut self.raw[index.into_slice_idx()]
    }
}

// `Index`/`IndexMut` are foreign traits, so the contract is an extern spec. It covers every `R`:
// the position `into_logic` names is indexed as std.rs's contract of `<[T] as Index<_>>::index`
// indexes by a `SliceIndexSpec` (creusot-std's `SliceIndexSpec`), so the bodies are checked once,
// over `I`, `T` and `R`. `IntoSliceIdx` has one impl, `I: Idx` into `usize`, through
// `Idx::index_logic`; the contracts name the position by `into_logic`, so no quantifier over
// positions needs an instance of `Idx`'s totality law.
#[thrust::extern_spec_fn]
#[requires(
    <<R as IntoSliceIdx<I, [T]>>::Output as SliceIndexSpec<T>>::in_bounds(
        <R as IntoSliceIdx<I, [T]>>::into_logic(index),
        *slf
    )
)]
#[ensures(
    <<R as IntoSliceIdx<I, [T]>>::Output as SliceIndexSpec<T>>::has_value(
        <R as IntoSliceIdx<I, [T]>>::into_logic(index),
        *slf,
        *result
    )
)]
fn _extern_spec_index_slice_index<I: Idx + Model, T: Model, R: IntoSliceIdx<I, [T]> + Model>(
    slf: &IndexSlice<I, T>,
    index: R,
) -> &<<R as IntoSliceIdx<I, [T]>>::Output as SliceIndex<[T]>>::Output
where
    <R as IntoSliceIdx<I, [T]>>::Output: SliceIndexSpec<T>,
    <<R as IntoSliceIdx<I, [T]>>::Output as SliceIndex<[T]>>::Output: Model,
{
    <IndexSlice<I, T> as std::ops::Index<R>>::index(slf, index)
}

#[thrust::extern_spec_fn]
#[requires(
    <<R as IntoSliceIdx<I, [T]>>::Output as SliceIndexSpec<T>>::in_bounds(
        <R as IntoSliceIdx<I, [T]>>::into_logic(index),
        *slf
    )
)]
#[ensures(
    <<R as IntoSliceIdx<I, [T]>>::Output as SliceIndexSpec<T>>::has_value(
        <R as IntoSliceIdx<I, [T]>>::into_logic(index),
        *slf,
        *result
    )
    && <<R as IntoSliceIdx<I, [T]>>::Output as SliceIndexSpec<T>>::store_value(
        <R as IntoSliceIdx<I, [T]>>::into_logic(index),
        *slf,
        !result,
        !slf
    )
    && (!slf).len() == (*slf).len()
)]
fn _extern_spec_index_slice_index_mut<I: Idx + Model, T: Model, R: IntoSliceIdx<I, [T]> + Model>(
    slf: &mut IndexSlice<I, T>,
    index: R,
) -> &mut <<R as IntoSliceIdx<I, [T]>>::Output as SliceIndex<[T]>>::Output
where
    <R as IntoSliceIdx<I, [T]>>::Output: SliceIndexSpec<T>,
    <<R as IntoSliceIdx<I, [T]>>::Output as SliceIndex<[T]>>::Output: Model,
{
    <IndexSlice<I, T> as std::ops::IndexMut<R>>::index_mut(slf, index)
}
