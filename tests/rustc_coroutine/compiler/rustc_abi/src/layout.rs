// `thrust_place_field_fail` and `thrust_place_fields_fail` are set only by the fail twins of the
// place_field and place_fields roots.
#![allow(unexpected_cfgs)]
#![allow(thrust::repeated_formula, reason = "the repeated formulas are not named by predicates yet: a predicate changes the emitted clauses, so naming them is left to a change checked with the solver")]
use core::slice::Iter;
use counts::selects;
use crate::case_study::counts::selection_of;
use crate::case_study::lemmas::distinct;
use crate::case_study::weights::weight_at;
use crate::rustc_index::IterEnumerated;
use lemmas::occ;
use selection_weights::sel_list;
use thrust_macros::{context, ensures, lemma, logic, predicate, requires};
use thrust_models::{FnParam, Model};
use thrust_models::model::Closure;
use weights::weight_first;
use thrust_models::implies;
use crate::thrust_models;
use std::cmp;
use std::fmt::Debug;
use std::ops::Deref;

use thrust_models::model::{Array, BitVec, Int, Seq, UInt};
use thrust_models::{exists, forall, Ghost};

use crate::rustc_abi::{
    align_mask, align_mask_mono, align_up, align_up_add, align_up_of_aligned, align_up_twice, aligned,
    aligned_of_align_up, aligned_weaken, AbiAlign, Align, AddressSpace, BackendRepr, FieldsShape, HasDataLayout,
    LayoutData, Niche,
    PointerSpec, Primitive, ReprOptions, Scalar, Size, StructKind, TargetDataLayout, Variants,
};
use crate::rustc_hashes::Hash64;
use crate::rustc_index::{Idx, IndexSlice, IndexVec};
use crate::case_study::USize;
use crate::case_study::index_lib::IndexSeq;
use crate::case_study::lemmas;
use crate::case_study::{counts, selection_weights, weights};
use crate::case_study::tracing::{debug, trace};
use crate::case_study::iter::{Filter, Map, collect_index_vec};
#[cfg(feature = "randomize")]
use rand::SeedableRng;
#[cfg(feature = "randomize")]
use rand::seq::SliceRandom;

mod coroutine;
mod simple;

enum NicheBias {
    Start,
    End,
}

impl Model for NicheBias {
    type Ty = Self;
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum LayoutCalculatorError<F> {
    UnexpectedUnsized(F),

    SizeOverflow,

    EmptyUnion,

    ReprConflict,

    ZeroLengthSimdType,

    OversizedSimdType { max_lanes: u64 },

    NonPrimitiveSimdType(F),
}

type LayoutCalculatorResult<FieldIdx, VariantIdx, F> =
    Result<LayoutData<FieldIdx, VariantIdx>, LayoutCalculatorError<F>>;

#[derive(Clone, Copy, Debug)]
pub struct LayoutCalculator<Cx> {
    pub cx: Cx,
}

/// `2^q`, the bytes of `Align { pow2: q }` below 64, where `Align::bytes` gives `1 << (q & 63)`;
/// above, `2^q` overcounts it, so a weight stays an upper bound. Unsigned and unbounded: every
/// value is `>= 0`, which a weight needs, and none is checked below `2^64`, also where
/// `THRUST_CHECK_OVERFLOW` gives `USize` its width.
#[logic]
#[thrust_macros::variant(q)]
pub(crate) fn pow2(q: u64) -> UInt {
    if q <= 0 { 1 } else { pow2(q - 1) * 2 }
}

/// `1 << q` on 64-bit words, which `Align::bytes` and `Size::align_to` state, is `2^q` below 64,
/// by induction over `q`.
#[lemma]
#[thrust_macros::variant(q)]
#[ensures(
    q < 64
    ==> (pow2(q)
        == (BitVec::<64, false>::from_int(1)
            << (BitVec::from_int(q) & BitVec::from_int(63))).to_int())
)]
pub(crate) fn shl_is_pow2(q: u64) {
    if q > 0 {
        shl_is_pow2(q - 1);
    }
}

/// A field's weight: its size and twice its alignment's bytes, as a total function of the field's
/// model value. `LayoutCalculator::deref_functional` ties it to the layout `Deref::deref` returns,
/// so a real field type (rustc's `Layout`, which dereferences to the interned `&LayoutData`) is
/// given it as the weight of that referent. It stands for every implementation in a signature, as
/// Creusot's `View::view` and a Verus trait `spec fn` do, so no existential over the weights'
/// sequence is needed.
pub trait Weighted: Copy + Model {
    #[logic]
    fn weight_of(x: Self) -> Int;

    /// The size in bytes of the layout the field dereferences to.
    #[logic]
    fn size_of(x: Self) -> Int;

    /// The ABI alignment of the layout the field dereferences to.
    #[logic]
    fn align_of(x: Self) -> Align;
}

/// The alignment `a` once `pack` lowers it, as `min` with the pack gives. A logic body reads no
/// range fact of an `Option`'s payload, so the pack is taken where its `pow2` is that of a `u8`.
#[logic]
pub(crate) fn packed(a: Align, pack: Option<Align>) -> Align {
    match pack {
        Some(p) => if 0 <= p.pow2 && p.pow2 < a.pow2 { p } else { a },
        None => a,
    }
}

/// The greater of two alignments, as `Align::max` gives.
#[logic]
pub(crate) fn align_max(a: Align, b: Align) -> Align {
    if a.pow2 < b.pow2 { b } else { a }
}

/// The sizes of the first `k` fields of `s`: entry `i` is `F::size_of(s[i])`.
#[context]
#[logic]
#[thrust_macros::variant(k)]
fn size_seq<F: Weighted>(s: Seq<<F as Model>::Ty>, k: USize) -> Seq<Int> {
    if k <= 0 { Seq::empty() } else { size_seq::<F>(s, k - 1).push(F::size_of(s[k - 1])) }
}

/// The greatest of `a` and the alignments, lowered by `pack`, of the first `k` fields of `s`.
#[context]
#[logic]
#[thrust_macros::variant(k)]
fn align_max_first<F: Weighted>(s: Seq<<F as Model>::Ty>, k: USize, pack: Option<Align>, a: Align) -> Align {
    if k <= 0 {
        a
    } else {
        align_max(align_max_first::<F>(s, k - 1, pack, a), packed(F::align_of(s[k - 1]), pack))
    }
}

/// The end of the first `k` fields of `s` placed in their order from `start`: each at the offset
/// rounded up to its alignment (lowered by `pack`), the next after it.
#[context]
#[logic]
#[thrust_macros::variant(k)]
fn placed_first<F: Weighted>(
    s: Seq<<F as Model>::Ty>,
    k: USize,
    start: BitVec<64, false>,
    pack: Option<Align>,
) -> Int {
    if k <= 0 {
        start.to_int()
    } else {
        align_up(
            BitVec::<64, false>::from_int(placed_first::<F>(s, k - 1, start, pack)),
            packed(F::align_of(s[k - 1]), pack)
        )
            + F::size_of(s[k - 1])
    }
}

/// As `align_max_first`, over the fields at the indices the first `k` entries of `order` hold.
/// Opaque, so that a goal that reads no alignments sees one symbol: `align_max_at_unfold` states
/// its definition.
#[context]
#[logic]
#[thrust::opaque]
#[thrust_macros::variant(k)]
fn align_max_at<F: Weighted, S: IndexSeq>(
    s: Seq<<F as Model>::Ty>,
    order: S,
    k: USize,
    pack: Option<Align>,
    a: Align,
) -> Align {
    if k <= 0 {
        a
    } else {
        align_max(
            align_max_at::<F, S>(s, order, k - 1, pack, a),
            packed(F::align_of(s[S::at(order, k - 1)]), pack)
        )
    }
}

/// As `placed_first`, placing the fields at the indices the first `k` entries of `order` hold.
/// Opaque, so that a goal that reads no offsets sees one symbol: `placed_at_unfold` states its
/// definition.
#[context]
#[logic]
#[thrust::opaque]
#[thrust_macros::variant(k)]
fn placed_at<F: Weighted, S: IndexSeq>(
    s: Seq<<F as Model>::Ty>,
    order: S,
    k: USize,
    start: BitVec<64, false>,
    pack: Option<Align>,
) -> Int {
    if k <= 0 {
        start.to_int()
    } else {
        align_up(
            BitVec::<64, false>::from_int(placed_at::<F, S>(s, order, k - 1, start, pack)),
            packed(F::align_of(s[S::at(order, k - 1)]), pack)
        )
            + F::size_of(s[S::at(order, k - 1)])
    }
}

/// `align_max_at`'s definition: `a` for no field, and one field further the greater of it and the
/// alignment of the field at entry `k` of `order`.
#[lemma]
#[ensures(forall(|z: USize, a: Align|
    (z == 0usize && a.pow2 >= 0) ==> align_max_at::<F, S>(s, order, z, pack, a) == a))]
#[ensures(forall(|k: USize, a: Align|
    (k >= 0 && a.pow2 >= 0)
    ==> (align_max_at::<F, S>(s, order, k + 1, pack, a)
        == align_max(
            align_max_at::<F, S>(s, order, k, pack, a),
            packed(F::align_of(s[S::at(order, k)]), pack)
        ))))]
#[thrust::reveal(align_max_at)]
fn align_max_at_unfold<F: Weighted, S: IndexSeq>(
    s: Ghost<Seq<<F as Model>::Ty>>,
    order: Ghost<S>,
    pack: Option<Align>,
) {
}

/// `placed_at`'s definition: `start` for no field, and one field further the end of the field at
/// entry `k` of `order` placed after the first `k`.
#[lemma]
#[ensures(forall(|z: USize, start: BitVec<64, false>|
    z == 0usize ==> placed_at::<F, S>(s, order, z, start, pack) == start.to_int()))]
#[ensures(forall(|k: USize, start: BitVec<64, false>|
    k >= 0
    ==> (placed_at::<F, S>(s, order, k + 1, start, pack)
        == (align_up(
                BitVec::<64, false>::from_int(placed_at::<F, S>(s, order, k, start, pack)),
                packed(F::align_of(s[S::at(order, k)]), pack)
            )
            + F::size_of(s[S::at(order, k)])))))]
#[thrust::reveal(placed_at)]
fn placed_at_unfold<F: Weighted, S: IndexSeq>(
    s: Ghost<Seq<<F as Model>::Ty>>,
    order: Ghost<S>,
    pack: Option<Align>,
) {
}

/// `align_max_at` is at least `a` and each alignment it takes the greatest of.
#[lemma]
#[thrust_macros::variant(k)]
#[requires(a.pow2 >= 0)]
#[ensures(
    a.pow2 <= align_max_at::<F, S>(s, order, k, pack, a).pow2
    && forall(|j: USize|
        (0 <= j && j < k)
        ==> (packed(F::align_of(s[S::at(order, j)]), pack).pow2
            <= align_max_at::<F, S>(s, order, k, pack, a).pow2))
)]
#[thrust::reveal(align_max_at)]
fn align_max_at_ub<F: Weighted, S: IndexSeq>(
    s: Ghost<Seq<<F as Model>::Ty>>,
    order: Ghost<S>,
    k: usize,
    pack: Option<Align>,
    a: Ghost<Align>,
) {
    if k > 0 {
        align_max_at_ub::<F, S>(s, order, k - 1, pack, a);
    }
}

/// `align_max_at` is at most a bound that `a` and each alignment it takes are at most.
#[lemma]
#[thrust_macros::variant(k)]
#[requires(0 <= a.pow2 && a.pow2 <= b)]
#[requires(forall(|j: USize|
    (0 <= j && j < k) ==> packed(F::align_of(s[S::at(order, j)]), pack).pow2 <= b))]
#[ensures(align_max_at::<F, S>(s, order, k, pack, a).pow2 <= b)]
#[thrust::reveal(align_max_at)]
fn align_max_at_lub<F: Weighted, S: IndexSeq>(
    s: Ghost<Seq<<F as Model>::Ty>>,
    order: Ghost<S>,
    k: usize,
    pack: Option<Align>,
    a: Ghost<Align>,
    b: Ghost<USize>,
) {
    if k > 0 {
        align_max_at_lub::<F, S>(s, order, k - 1, pack, a, b);
    }
}

/// `align_max_first` is at least `a` and each alignment it takes the greatest of.
#[lemma]
#[thrust_macros::variant(k)]
#[requires(a.pow2 >= 0)]
#[ensures(
    a.pow2 <= align_max_first::<F>(s, k, pack, a).pow2
    && forall(|j: USize|
        (0 <= j && j < k)
        ==> packed(F::align_of(s[j]), pack).pow2 <= align_max_first::<F>(s, k, pack, a).pow2)
)]
fn align_max_first_ub<F: Weighted>(s: Ghost<Seq<<F as Model>::Ty>>, k: usize, pack: Option<Align>, a: Ghost<Align>) {
    if k > 0 {
        align_max_first_ub::<F>(s, k - 1, pack, a);
    }
}

/// `align_max_first` is at most a bound that `a` and each alignment it takes are at most.
#[lemma]
#[thrust_macros::variant(k)]
#[requires(0 <= a.pow2 && a.pow2 <= b)]
#[requires(forall(|j: USize| (0 <= j && j < k) ==> packed(F::align_of(s[j]), pack).pow2 <= b))]
#[ensures(align_max_first::<F>(s, k, pack, a).pow2 <= b)]
fn align_max_first_lub<F: Weighted>(
    s: Ghost<Seq<<F as Model>::Ty>>,
    k: usize,
    pack: Option<Align>,
    a: Ghost<Align>,
    b: Ghost<USize>,
) {
    if k > 0 {
        align_max_first_lub::<F>(s, k - 1, pack, a, b);
    }
}

/// Over `n` distinct indices below `n`, `align_max_at` is `align_max_first`: the greatest
/// alignment does not depend on the order the fields are taken in.
#[lemma]
#[requires(a.pow2 >= 0)]
#[requires(distinct::<S>(order, n))]
#[requires(forall(|j: USize| 0 <= j && j < n ==> S::at(order, j) < n))]
#[ensures(align_max_at::<F, S>(s, order, n, pack, a) == align_max_first::<F>(s, n, pack, a))]
fn align_max_at_permutation<F: Weighted, S: IndexSeq>(
    s: Ghost<Seq<<F as Model>::Ty>>,
    order: Ghost<S>,
    n: usize,
    pack: Option<Align>,
    a: Ghost<Align>,
) {
    lemmas::every_index_occurs(order, n, n);
    align_max_at_ub::<F, S>(s, order, n, pack, a);
    align_max_first_ub::<F>(s, n, pack, a);
    let first = thrust_macros::ghost!(|
        s: Ghost<Seq<<F as Model>::Ty>>,
        n: usize,
        pack: Option<Align>,
        a: Ghost<Align>
    | -> USize { align_max_first::<F>(s, n, pack, a).pow2 });
    let at = thrust_macros::ghost!(|
        s: Ghost<Seq<<F as Model>::Ty>>,
        order: Ghost<S>,
        n: usize,
        pack: Option<Align>,
        a: Ghost<Align>
    | -> USize { align_max_at::<F, S>(s, order, n, pack, a).pow2 });
    align_max_at_lub::<F, S>(s, order, n, pack, a, first);
    align_max_first_lub::<F>(s, n, pack, a, at);
}

/// The sizes of the first `k` fields of `s` are `k` entries, entry `i` field `i`'s size.
#[context]
#[lemma]
#[thrust_macros::variant(k)]
#[ensures(forall(|s: Seq<<F as Model>::Ty>| size_seq::<F>(s, k).len() == k))]
#[ensures(forall(|s: Seq<<F as Model>::Ty>, i: USize|
    0 <= i && i < k && k <= s.len() ==> size_seq::<F>(s, k)[i] == F::size_of(s[i])))]
pub(crate) fn size_seq_nth<F: Weighted>(k: usize) {
    if k > 0 {
        size_seq_nth::<F>(k - 1);
    }
}

/// `g` gives each of the first `n` fields of `s` a group alignment, as rustc's
/// `alignment_group_key` does: at least the field's alignment lowered by `pack`, below `2^64`, and
/// dividing the field's size.
#[predicate]
fn grouped<F: Weighted>(s: Seq<<F as Model>::Ty>, n: USize, pack: Option<Align>, g: Seq<Align>) -> bool {
    forall(|i: USize|
        implies(
            0 <= i && i < n,
            0 <= packed(F::align_of(s[i]), pack).pow2 && packed(F::align_of(s[i]), pack).pow2
                <= g[i].pow2
            && g[i].pow2 < 64
            && 0 <= F::size_of(s[i]) && F::size_of(s[i]) <= u64::MAX
            && aligned(F::size_of(s[i]), g[i])
        ))
}

/// One field placed with no padding: a multiple `w` of the previous field's group alignment `gp`
/// is a multiple of the next field's alignment `af`, which rounding leaves, and adding the next
/// field's size `s`, a multiple of its group alignment `gf <= gp`, gives a multiple of `gf`.
#[lemma]
#[requires(0 <= w && 0 <= s && w + s <= u64::MAX)]
#[requires(0 <= af.pow2 && af.pow2 <= gf.pow2 && gf.pow2 <= gp.pow2 && gp.pow2 < 64)]
#[requires(aligned(w, gp) && aligned(s, gf))]
#[ensures(align_up(BitVec::<64, false>::from_int(w), af) == w && aligned(w + s, gf))]
#[thrust::reveal(align_up)]
fn no_padding_step(w: Ghost<Int>, s: Ghost<Int>, af: Ghost<Align>, gf: Ghost<Align>, gp: Ghost<Align>) {}

/// One field placed after fields whose greatest alignment is `mk`, both at most the field's group
/// alignment `gf`, which divides its size `s`: placing it at its alignment `af` after the earlier
/// fields' end, `x` rounded up to `mk`, ends at `x + s` rounded up to the greater of `mk` and `af`.
#[lemma]
#[requires(0 <= x && 0 <= s && x + s + m <= u64::MAX)]
#[requires(
    0 <= mk.pow2 && mk.pow2 <= gf.pow2 && 0 <= af.pow2 && af.pow2 <= gf.pow2 && gf.pow2 < 64
)]
#[requires(align_mask(gf).to_int() <= m && aligned(s, gf))]
#[ensures(
    align_up(BitVec::<64, false>::from_int(align_up(BitVec::<64, false>::from_int(x), mk)), af) + s
        == align_up(BitVec::<64, false>::from_int(x + s), align_max(mk, af))
)]
#[ensures(align_mask(align_max(mk, af)).to_int() <= m)]
fn rounded_step(x: Ghost<Int>, s: Ghost<Int>, mk: Ghost<Align>, af: Ghost<Align>, gf: Ghost<Align>, m: Ghost<Int>) {
    // `af <= mk`: the end `y` is a multiple of `mk`, so of `af`, which leaves it; otherwise the
    // rounding up to `mk` is absorbed by the one up to `af`. Either way `s`, a multiple of the
    // greater, is added after the rounding.
    let y = thrust_macros::ghost!(|x: Ghost<Int>, mk: Ghost<Align>| -> Int {
        align_up(BitVec::<64, false>::from_int(x), mk)
    });
    align_mask_mono(gf, mk);
    align_mask_mono(gf, af);
    aligned_of_align_up(x, mk);
    aligned_weaken(y, mk, af);
    align_up_of_aligned(y, af);
    align_up_twice(x, af, mk);
    aligned_weaken(s, gf, mk);
    aligned_weaken(s, gf, af);
    align_up_add(x, s, mk);
    align_up_add(x, s, af);
}

/// Fields placed from 0 in an order whose group alignments do not rise get no padding: they end at
/// the sum of their sizes, a multiple of the last one's group alignment (rustc sorts by
/// descending `alignment_group_key` for `StructKind::AlwaysSized`).
#[lemma]
#[thrust_macros::variant(k)]
#[requires(0 <= k && k <= n && n <= s.len())]
#[requires(grouped::<F>(s, n, pack, g))]
#[requires(forall(|j: USize| (0 <= j && j < n) ==> (0 <= S::at(order, j) && S::at(order, j) < n)))]
#[requires(forall(|i: USize, j: USize|
    (0 <= i && i < j && j < n) ==> g[S::at(order, j)].pow2 <= g[S::at(order, i)].pow2))]
#[requires(weight_at::<S>(size_seq::<F>(s, n), order, k) <= u64::MAX)]
#[ensures(
    placed_at::<F, S>(s, order, k, BitVec::<64, false>::from_int(0), pack)
        == weight_at::<S>(size_seq::<F>(s, n), order, k)
)]
#[ensures(k == 0 || aligned(weight_at::<S>(size_seq::<F>(s, n), order, k), g[S::at(order, k - 1)]))]
fn placed_at_descending<F: Weighted, S: IndexSeq>(
    s: Ghost<Seq<<F as Model>::Ty>>,
    order: Ghost<S>,
    n: usize,
    k: usize,
    pack: Option<Align>,
    g: Ghost<Seq<Align>>,
) {
    placed_at_unfold::<F, S>(s, order, pack);
    size_seq_nth::<F>(n);
    if k > 0 {
        placed_at_descending::<F, S>(s, order, n, k - 1, pack, g);
        let w = thrust_macros::ghost!(|
            s: Ghost<Seq<<F as Model>::Ty>>,
            order: Ghost<S>,
            n: usize,
            k: usize
        | -> Int { weight_at::<S>(size_seq::<F>(s, n), order, k - 1) });
        let size = thrust_macros::ghost!(|
            s: Ghost<Seq<<F as Model>::Ty>>,
            order: Ghost<S>,
            k: usize
        | -> Int { F::size_of(s[S::at(order, k - 1)]) });
        let af = thrust_macros::ghost!(|
            s: Ghost<Seq<<F as Model>::Ty>>,
            order: Ghost<S>,
            k: usize,
            pack: Option<Align>
        | -> Align { packed(F::align_of(s[S::at(order, k - 1)]), pack) });
        let gf = thrust_macros::ghost!(|order: Ghost<S>, k: usize, g: Ghost<Seq<Align>>| -> Align {
            g[S::at(order, k - 1)]
        });
        let gp = thrust_macros::ghost!(|order: Ghost<S>, k: usize, g: Ghost<Seq<Align>>| -> Align {
            if k >= 2 { g[S::at(order, k - 2)] } else { g[S::at(order, k - 1)] }
        });
        thrust_macros::proof_assert!(|
            s: Ghost<Seq<<F as Model>::Ty>>,
            order: Ghost<S>,
            n: usize,
            k: usize,
            w: Ghost<Int>,
            size: Ghost<Int>
        |
            weight_at::<S>(size_seq::<F>(s, n), order, k) == w + size && 0 <= size);
        thrust_macros::proof_assert!(|w: Ghost<Int>, size: Ghost<Int>|
            0 <= w && w + size <= u64::MAX);
        thrust_macros::proof_assert!(|
            s: Ghost<Seq<<F as Model>::Ty>>,
            order: Ghost<S>,
            k: usize,
            pack: Option<Align>,
            w: Ghost<Int>
        |
            placed_at::<F, S>(s, order, k - 1, BitVec::<64, false>::from_int(0), pack) == w);
        thrust_macros::proof_assert!(|af: Ghost<Align>, gf: Ghost<Align>, gp: Ghost<Align>|
            0 <= af.pow2 && af.pow2 <= gf.pow2 && gf.pow2 <= gp.pow2 && gp.pow2 < 64);
        thrust_macros::proof_assert!(|
            w: Ghost<Int>,
            size: Ghost<Int>,
            gf: Ghost<Align>,
            gp: Ghost<Align>
        |
            aligned(w, gp) && aligned(size, gf));
        no_padding_step(w, size, af, gf, gp);
        thrust_macros::proof_assert!(|
            s: Ghost<Seq<<F as Model>::Ty>>,
            order: Ghost<S>,
            k: usize,
            pack: Option<Align>,
            af: Ghost<Align>,
            size: Ghost<Int>
        |
            placed_at::<F, S>(s, order, k, BitVec::<64, false>::from_int(0), pack)
                == (align_up(
                        BitVec::<64, false>::from_int(
                            placed_at::<F, S>(
                                s,
                                order,
                                k - 1,
                                BitVec::<64, false>::from_int(0),
                                pack
                            )
                        ),
                        af
                    )
                    + size));
    }
}

/// Fields placed from `start` in an order whose group alignments do not fall end at `start` plus
/// the sum of their sizes rounded up to the greatest alignment placed so far, as each earlier
/// alignment divides the later sizes (rustc sorts by ascending `alignment_group_key` for
/// `StructKind::Prefixed`). `m` bounds the masks, so that no rounding wraps.
#[lemma]
#[thrust_macros::variant(k)]
#[requires(0 <= k && k <= n && n <= s.len())]
#[requires(grouped::<F>(s, n, pack, g))]
#[requires(forall(|j: USize| (0 <= j && j < n) ==> (0 <= S::at(order, j) && S::at(order, j) < n)))]
#[requires(forall(|i: USize, j: USize|
    (0 <= i && i < j && j < n) ==> g[S::at(order, i)].pow2 <= g[S::at(order, j)].pow2))]
#[requires(0 <= a.pow2 && a.pow2 < 64 && aligned(start.to_int(), a))]
#[requires(forall(|j: USize| (0 <= j && j < n) ==> a.pow2 <= g[S::at(order, j)].pow2))]
#[requires(forall(|j: USize| (0 <= j && j < n) ==> align_mask(g[S::at(order, j)]).to_int() <= m))]
#[requires(align_mask(a).to_int() <= m)]
#[requires(start.to_int() + weight_at::<S>(size_seq::<F>(s, n), order, k) + m <= u64::MAX)]
#[ensures(
    placed_at::<F, S>(s, order, k, start, pack)
        == align_up(
            BitVec::<64, false>::from_int(
                start.to_int() + weight_at::<S>(size_seq::<F>(s, n), order, k)
            ),
            align_max_at::<F, S>(s, order, k, pack, a)
        )
)]
#[ensures(
    0 <= align_max_at::<F, S>(s, order, k, pack, a).pow2 && align_max_at::<F, S>(
        s,
        order,
        k,
        pack,
        a
    ).pow2
        < 64
    && align_mask(align_max_at::<F, S>(s, order, k, pack, a)).to_int() <= m
)]
#[ensures(k == 0 || align_max_at::<F, S>(s, order, k, pack, a).pow2 <= g[S::at(order, k - 1)].pow2)]
fn placed_at_ascending<F: Weighted, S: IndexSeq>(
    s: Ghost<Seq<<F as Model>::Ty>>,
    order: Ghost<S>,
    n: usize,
    k: usize,
    pack: Option<Align>,
    g: Ghost<Seq<Align>>,
    a: Ghost<Align>,
    start: Ghost<BitVec<64, false>>,
    m: Ghost<Int>,
) {
    placed_at_unfold::<F, S>(s, order, pack);
    align_max_at_unfold::<F, S>(s, order, pack);
    size_seq_nth::<F>(n);
    if k > 0 {
        placed_at_ascending::<F, S>(s, order, n, k - 1, pack, g, a, start, m);
        let x = thrust_macros::ghost!(|
            s: Ghost<Seq<<F as Model>::Ty>>,
            order: Ghost<S>,
            n: usize,
            k: usize,
            start: Ghost<BitVec<64, false>>
        | -> Int { start.to_int() + weight_at::<S>(size_seq::<F>(s, n), order, k - 1) });
        let size = thrust_macros::ghost!(|
            s: Ghost<Seq<<F as Model>::Ty>>,
            order: Ghost<S>,
            k: usize
        | -> Int { F::size_of(s[S::at(order, k - 1)]) });
        let mk = thrust_macros::ghost!(|
            s: Ghost<Seq<<F as Model>::Ty>>,
            order: Ghost<S>,
            k: usize,
            pack: Option<Align>,
            a: Ghost<Align>
        | -> Align { align_max_at::<F, S>(s, order, k - 1, pack, a) });
        let af = thrust_macros::ghost!(|
            s: Ghost<Seq<<F as Model>::Ty>>,
            order: Ghost<S>,
            k: usize,
            pack: Option<Align>
        | -> Align { packed(F::align_of(s[S::at(order, k - 1)]), pack) });
        let gf = thrust_macros::ghost!(|order: Ghost<S>, k: usize, g: Ghost<Seq<Align>>| -> Align {
            g[S::at(order, k - 1)]
        });
        thrust_macros::proof_assert!(|
            s: Ghost<Seq<<F as Model>::Ty>>,
            order: Ghost<S>,
            n: usize,
            k: usize,
            start: Ghost<BitVec<64, false>>,
            x: Ghost<Int>,
            size: Ghost<Int>
        |
            start.to_int() + weight_at::<S>(size_seq::<F>(s, n), order, k) == x + size
            && 0 <= x
            && 0 <= size);
        thrust_macros::proof_assert!(|mk: Ghost<Align>, af: Ghost<Align>, gf: Ghost<Align>|
            0 <= mk.pow2 && mk.pow2 <= gf.pow2
            && 0 <= af.pow2 && af.pow2 <= gf.pow2
            && gf.pow2 < 64);
        thrust_macros::proof_assert!(|size: Ghost<Int>, gf: Ghost<Align>, m: Ghost<Int>|
            align_mask(gf).to_int() <= m && aligned(size, gf));
        rounded_step(x, size, mk, af, gf, m);
        thrust_macros::proof_assert!(|
            s: Ghost<Seq<<F as Model>::Ty>>,
            order: Ghost<S>,
            k: usize,
            pack: Option<Align>,
            start: Ghost<BitVec<64, false>>,
            af: Ghost<Align>,
            size: Ghost<Int>
        |
            placed_at::<F, S>(s, order, k, start, pack)
                == (align_up(
                        BitVec::<64, false>::from_int(
                            placed_at::<F, S>(s, order, k - 1, start, pack)
                        ),
                        af
                    )
                    + size));
        thrust_macros::proof_assert!(|
            s: Ghost<Seq<<F as Model>::Ty>>,
            order: Ghost<S>,
            k: usize,
            pack: Option<Align>,
            a: Ghost<Align>,
            mk: Ghost<Align>,
            af: Ghost<Align>
        |
            align_max_at::<F, S>(s, order, k, pack, a) == align_max(mk, af));
    } else {
        let start_int = thrust_macros::ghost!(|start: Ghost<BitVec<64, false>>| -> Int {
            start.to_int()
        });
        align_up_of_aligned(start_int, a);
    }
}

/// Over the identity order, `placed_at` is `placed_first`.
#[lemma]
#[thrust_macros::variant(k)]
#[requires(forall(|j: USize| (0 <= j && j < k) ==> S::at(order, j) == j))]
#[ensures(placed_at::<F, S>(s, order, k, start, pack) == placed_first::<F>(s, k, start, pack))]
fn placed_at_identity<F: Weighted, S: IndexSeq>(
    s: Ghost<Seq<<F as Model>::Ty>>,
    order: Ghost<S>,
    k: usize,
    start: Ghost<BitVec<64, false>>,
    pack: Option<Align>,
) {
    placed_at_unfold::<F, S>(s, order, pack);
    if k > 0 {
        placed_at_identity::<F, S>(s, order, k - 1, start, pack);
    }
}

/// The weights of the first `k` fields of `s`: entry `i` is `F::weight_of(s[i])`.
#[context]
#[logic]
#[thrust_macros::variant(k)]
fn weight_seq<F: Weighted>(s: Seq<<F as Model>::Ty>, k: USize) -> Seq<Int> {
    if k <= 0 { Seq::empty() } else { weight_seq::<F>(s, k - 1).push(F::weight_of(s[k - 1])) }
}

/// The weight of a list of fields: the sum of its entries' weights, which `weight` states of `w`.
#[context]
#[logic]
pub(crate) fn weight_total<I: Idx, F: Weighted>(fields: &IndexSlice<I, F>) -> Int {
    weight_first(weight_seq::<F>(*fields, (*fields).len()), (*fields).len())
}

/// The first `k` entries of `weight_seq` are `k` weights.
#[context]
#[lemma]
#[thrust_macros::variant(k)]
#[ensures(forall(|s: Seq<<F as Model>::Ty>| weight_seq::<F>(s, k).len() == k))]
pub(crate) fn weight_seq_len<F: Weighted>(k: usize) {
    if k > 0 {
        weight_seq_len::<F>(k - 1);
    }
}

/// The weights of the first `k` fields of `s` are `k` weights.
#[context]
#[lemma]
#[thrust_macros::variant(k)]
#[ensures(weight_seq::<F>(s, k).len() == k)]
pub(crate) fn weight_seq_len_of<F: Weighted>(s: Ghost<Seq<<F as Model>::Ty>>, k: usize) {
    if k > 0 {
        weight_seq_len_of::<F>(s, k - 1);
    }
}

/// Entry `i` of the weights of the first `k` fields is field `i`'s weight.
#[context]
#[lemma]
#[thrust_macros::variant(k)]
#[ensures(forall(|s: Seq<<F as Model>::Ty>, i: USize|
    0 <= i && i < k && k <= s.len() ==> weight_seq::<F>(s, k)[i] == F::weight_of(s[i])))]
pub(crate) fn weight_seq_nth<F: Weighted>(k: usize) {
    if k > 0 {
        weight_seq_len::<F>(k - 1);
        weight_seq_nth::<F>(k - 1);
    }
}

/// A sequence pushed with one more entry keeps the sum of its first `k` entries.
#[lemma]
#[thrust_macros::variant(k)]
#[requires(k <= ts.len())]
#[ensures(weight_first(ts.push(w), k) == weight_first(ts, k))]
pub(crate) fn sum_first_push_prefix(ts: Ghost<Seq<Int>>, w: Ghost<Int>, k: usize) {
    if k > 0 {
        sum_first_push_prefix(ts, w, k - 1);
    }
}

/// A sequence pushed with one more entry keeps the sum of its first `k` entries, for every sequence.
#[lemma]
#[thrust_macros::variant(k)]
#[ensures(forall(|ts: Seq<Int>, w: Int|
    k <= ts.len() ==> weight_first(ts.push(w), k) == weight_first(ts, k)))]
pub(crate) fn sum_first_push_prefix_all(k: usize) {
    if k > 0 {
        sum_first_push_prefix_all(k - 1);
    }
}

/// The weight of the first `k` fields of `s` is not negative when no weight is.
#[context]
#[lemma]
#[thrust_macros::variant(k)]
#[requires(k <= s.len())]
#[requires(forall(|x: <F as Model>::Ty| 0 <= F::weight_of(x)))]
#[ensures(0 <= weight_first(weight_seq::<F>(s, k), k))]
pub(crate) fn weight_seq_sum_nonneg<F: Weighted>(s: Ghost<Seq<<F as Model>::Ty>>, k: usize) {
    if k > 0 {
        weight_seq_sum_nonneg::<F>(s, k - 1);
        weight_seq_len_of::<F>(s, k - 1);
        sum_first_push_prefix_all(k - 1);
    }
}

/// The weight of the first `k` fields of a list whose entries are those of `l` at the indices the
/// first `k` entries of `s` hold, all below `n`, is the weight of those entries of `s` in `l`'s
/// weights.
#[context]
#[lemma]
#[thrust_macros::variant(k)]
#[requires(n <= l.len() && k <= fs.len())]
#[requires(forall(|j: Int|
    0 <= j && j < k ==> (fs[j] == l[L::index_logic(s[j])] && L::index_logic(s[j]) < n)))]
#[ensures(
    weight_first(weight_seq::<F>(fs, k), k)
        == weight_at::<IndexVec<u32, L>>(weight_seq::<F>(l, n), s, k)
)]
pub(crate) fn weight_total_of_list<F: Weighted, L: Idx + Model>(
    l: Ghost<Seq<<F as Model>::Ty>>,
    n: usize,
    fs: Ghost<Seq<<F as Model>::Ty>>,
    s: Ghost<IndexVec<u32, L>>,
    k: usize,
) {
    if k > 0 {
        weight_total_of_list::<F, L>(l, n, fs, s, k - 1);
        weight_seq_len::<F>(k - 1);
        weight_seq_nth::<F>(n);
        sum_first_push_prefix_all(k - 1);
    }
}

/// The weights of the first `k` fields of `s` are not negative when no weight is.
#[context]
#[lemma]
#[requires(k <= s.len())]
#[requires(forall(|x: <F as Model>::Ty| 0 <= F::weight_of(x)))]
#[ensures(forall(|i: Int| 0 <= i && i < k ==> 0 <= weight_seq::<F>(s, k)[i]))]
pub(crate) fn weight_seq_nonneg<F: Weighted>(s: Ghost<Seq<<F as Model>::Ty>>, k: usize) {
    weight_seq_nth::<F>(k);
}

/// `dl`'s pointer size is one Rust supports: 16, 32 or 64 bits.
#[predicate(inline)]
fn supported_pointer_size(dl: TargetDataLayout) -> bool {
    dl.default_address_space_pointer_spec.pointer_size.raw == 2
    || dl.default_address_space_pointer_spec.pointer_size.raw == 4
    || dl.default_address_space_pointer_spec.pointer_size.raw == 8
}

/// `fs` lists the fields of `local_layouts` at the `m` (`mu`) positions `f` of a selection of the
/// entries of class `e` of `vf`.
#[predicate(inline)]
fn selected_fields<F: Weighted, J: Idx + Model, L: Idx + Model, K: Idx + Model, T: Model>(
    vf: &IndexVec<J, L>,
    a: &IndexVec<K, T>,
    e: &T,
    local_layouts: &IndexSlice<L, F>,
    fs: Seq<<F as Model>::Ty>,
    f: Array<Int, Int>,
    m: Int,
    mu: USize,
) -> bool {
    m == mu
    && mu == fs.len()
    && selects::<J, L, K, T>(*vf, *a, *e, f, m, (*vf).len())
    && forall(|k: Int|
        implies(0 <= k && k < fs.len(), fs[k] == (*local_layouts)[L::index_logic((*vf)[f[k]])]))
}

/// The weight of the fields a selection of the entries of class `e` of `vf` holds, with the weight
/// of a list of distinct entries of `local_layouts` of another class, is at most the weight of all
/// of `local_layouts`: the two share no local, as the class sets the list and the selection come
/// from are disjoint (the selection is `counts::selection_of`; the list is the promoted locals).
#[lemma]
#[requires(nv == vf.len())]
#[requires(n == local_layouts.len())]
#[requires(forall(|x: <F as Model>::Ty| 0 <= F::weight_of(x)))]
#[requires(distinct::<IndexVec<u32, L>>(p, c))]
#[requires(forall(|j: Int|
    0 <= j && j < c ==> (L::index_logic(p[j]) < n && !(a[L::index_logic(p[j])] == *e))))]
#[requires(forall(|j: Int| 0 <= j && j < vf.len() ==> L::index_logic(vf[j]) < n))]
#[requires(forall(|p1: Int, q1: Int|
    (0 <= p1 && p1 < vf.len()
        && 0 <= q1 && q1 < vf.len()
        && L::index_logic(vf[p1]) == L::index_logic(vf[q1])
        && a[L::index_logic(vf[p1])] == *e)
    ==> p1 == q1))]
#[ensures(forall(|fs: Seq<<F as Model>::Ty>|
    selection_of::<J, L, K, T, F>(&fs, *vf, *a, *e, local_layouts)
    ==> (0 <= weight_first(weight_seq::<F>(fs, fs.len()), fs.len())
        && ((weight_first(weight_seq::<F>(fs, fs.len()), fs.len())
            + weight_at::<IndexVec<u32, L>>(weight_seq::<F>(*local_layouts, n), p, c))
            <= weight_first(weight_seq::<F>(*local_layouts, n), n)))))]
#[thrust::reveal(selection_of, crate::case_study::counts::selects)]
#[thrust::split_goals]
pub(crate) fn selection_weight_bound<'a, F: Weighted, J: Idx + Model, L: Idx + Model, K: Idx + Model, T: Model>(
    local_layouts: &IndexSlice<L, F>,
    vf: &IndexVec<J, L>,
    a: &IndexVec<K, T>,
    e: &T,
    p: Ghost<IndexVec<u32, L>>,
    c: usize,
    n: usize,
    nv: usize,
) {
    let l = thrust_macros::ghost!(|local_layouts: &IndexSlice<L, F>| -> Seq<<F as Model>::Ty> {
        *local_layouts
    });
    let ts = thrust_macros::ghost!(|local_layouts: &IndexSlice<L, F>, n: usize| -> Seq<Int> {
        weight_seq::<F>(*local_layouts, n)
    });
    thrust_macros::use_lemma!(weight_seq_nonneg::<F>(l, n));
    thrust_macros::use_lemma!(lemmas::l4_all(p, c));
    thrust_macros::use_lemma!(lemmas::occurs(p, c));
    // Each lemma at every selection `f` of `m` positions, and at every list `s`.
    let vf_g = thrust_macros::ghost!(|vf: &IndexVec<J, L>| -> IndexVec<J, L> { *vf });
    let a_g = thrust_macros::ghost!(|a: &IndexVec<K, T>| -> IndexVec<K, T> { *a });
    let e_g = thrust_macros::ghost!(|e: &T| -> T { *e });
    thrust_macros::use_lemma!(forall(|f: Ghost<Array<Int, Int>>, m: usize, mi: Ghost<Int>|
        selection_weights::sel_list_distinct(vf_g, f, a_g, e_g, m, mi)));
    thrust_macros::use_lemma!(forall(|s: Ghost<IndexVec<u32, L>>, k: usize| lemmas::l4_all(s, k)));
    thrust_macros::use_lemma!(forall(|s: Ghost<IndexVec<u32, L>>, k: usize| lemmas::occurs(s, k)));
    thrust_macros::use_lemma!(forall(|
        fs: Ghost<Seq<<F as Model>::Ty>>,
        s: Ghost<IndexVec<u32, L>>,
        k: usize
    |
        weight_total_of_list::<F, L>(l, n, fs, s, k)));
    thrust_macros::use_lemma!(forall(|fs: Ghost<Seq<<F as Model>::Ty>>, k: usize|
        weight_seq_sum_nonneg::<F>(fs, k)));
    thrust_macros::use_lemma!(forall(|s: Ghost<IndexVec<u32, L>>, k: usize|
        weights::weight_at_le(ts, p, c, s, k, n)));
    // The goal in steps, each a goal of its own: the locals at the positions `f` of a selection of
    // `fs` (`sel_list`) are distinct, below `n` and of class `e`, so none is in the list; they
    // weigh what `fs` weighs; with the list, at most the first `n` weights.
    thrust_macros::proof_assert!(|
        vf: &IndexVec<J, L>,
        a: &IndexVec<K, T>,
        e: &T,
        local_layouts: &IndexSlice<L, F>,
        p: Ghost<IndexVec<u32, L>>,
        c: usize,
        n: usize
    |
        forall(|fs: Seq<<F as Model>::Ty>, f: Array<Int, Int>, m: Int, mu: USize|
            selected_fields::<F, J, L, K, T>(vf, a, e, local_layouts, fs, f, m, mu)
            ==> (distinct::<IndexVec<u32, L>>(sel_list::<J, L>(*vf, f, mu), mu)
                && forall(|j: Int|
                    0 <= j && j < mu
                    ==> ((fs[j]
                        == (*local_layouts)[L::index_logic(sel_list::<J, L>(*vf, f, mu)[j])])
                        && L::index_logic(sel_list::<J, L>(*vf, f, mu)[j]) < n
                        && ((*a)[L::index_logic(sel_list::<J, L>(*vf, f, mu)[j])] == *e))))));
    thrust_macros::proof_assert!(|
        vf: &IndexVec<J, L>,
        a: &IndexVec<K, T>,
        e: &T,
        local_layouts: &IndexSlice<L, F>,
        p: Ghost<IndexVec<u32, L>>,
        c: usize,
        n: usize
    |
        forall(|fs: Seq<<F as Model>::Ty>, f: Array<Int, Int>, m: Int, mu: USize|
            selected_fields::<F, J, L, K, T>(vf, a, e, local_layouts, fs, f, m, mu)
            ==> forall(|x: USize|
                (occ::<IndexVec<u32, L>>(x, p, c)
                    + occ::<IndexVec<u32, L>>(x, sel_list::<J, L>(*vf, f, mu), mu))
                    <= 1)));
    thrust_macros::proof_assert!(|
        vf: &IndexVec<J, L>,
        a: &IndexVec<K, T>,
        e: &T,
        local_layouts: &IndexSlice<L, F>,
        p: Ghost<IndexVec<u32, L>>,
        c: usize,
        n: usize
    |
        forall(|fs: Seq<<F as Model>::Ty>, f: Array<Int, Int>, m: Int, mu: USize|
            selected_fields::<F, J, L, K, T>(vf, a, e, local_layouts, fs, f, m, mu)
            ==> ((weight_first(weight_seq::<F>(fs, fs.len()), fs.len())
                == weight_at::<IndexVec<u32, L>>(
                    weight_seq::<F>(*local_layouts, n),
                    sel_list::<J, L>(*vf, f, mu),
                    mu
                ))
                && 0 <= weight_first(weight_seq::<F>(fs, fs.len()), fs.len()))));
    thrust_macros::proof_assert!(|
        vf: &IndexVec<J, L>,
        a: &IndexVec<K, T>,
        e: &T,
        local_layouts: &IndexSlice<L, F>,
        p: Ghost<IndexVec<u32, L>>,
        c: usize,
        n: usize
    |
        forall(|fs: Seq<<F as Model>::Ty>, f: Array<Int, Int>, m: Int, mu: USize|
            selected_fields::<F, J, L, K, T>(vf, a, e, local_layouts, fs, f, m, mu)
            ==> ((weight_at::<IndexVec<u32, L>>(weight_seq::<F>(*local_layouts, n), p, c)
                + weight_at::<IndexVec<u32, L>>(
                    weight_seq::<F>(*local_layouts, n),
                    sel_list::<J, L>(*vf, f, mu),
                    mu
                ))
                <= weight_first(weight_seq::<F>(*local_layouts, n), n))));
}

/// A list pushed with one more field keeps the weights of its first `k` fields.
#[context]
#[lemma]
#[thrust_macros::variant(k)]
#[requires(k <= s.len())]
#[ensures(weight_seq::<F>(s.push(x), k) == weight_seq::<F>(s, k))]
pub(crate) fn weight_seq_push_prefix<F: Weighted>(s: Ghost<Seq<<F as Model>::Ty>>, x: F, k: usize) {
    if k > 0 {
        weight_seq_push_prefix::<F>(s, x, k - 1);
    }
}

/// The weight of a list pushed with one field is the list's weight plus the field's.
#[lemma]
#[requires(n == s.len())]
#[ensures(
    weight_first(weight_seq::<F>(s.push(x), s.len() + 1), s.len() + 1)
        == weight_first(weight_seq::<F>(s, s.len()), s.len()) + F::weight_of(x)
)]
pub(crate) fn weight_total_push<F: Weighted>(s: Ghost<Seq<<F as Model>::Ty>>, x: F, n: usize) {
    weight_seq_push_prefix::<F>(s, x, n);
    weight_seq_len_of::<F>(s, n);
    let ts = thrust_macros::ghost!(|s: Ghost<Seq<<F as Model>::Ty>>, n: usize| -> Seq<Int> {
        weight_seq::<F>(s, n)
    });
    let w = thrust_macros::ghost!(|x: F| -> Int { F::weight_of(x) });
    sum_first_push_prefix(ts, w, n);
}

/// `pow2` is monotone.
#[lemma]
#[thrust_macros::variant(b)]
#[requires(a <= b)]
#[ensures(pow2(a) <= pow2(b))]
fn pow2_mono(a: u64, b: u64) {
    if a < b {
        pow2_mono(a, b - 1);
    }
}

/// The bytes of any alignment, `1 << (q & 63)`, are at most `2^q` and at most `2^63`.
#[lemma]
#[ensures(forall(|b: USize|
    b == (BitVec::<64, false>::from_int(1) << (BitVec::from_int(q) & BitVec::from_int(63))).to_int()
    ==> (b <= pow2(q) && b <= 9223372036854775808u64)))]
fn bytes_within(q: u64) {
    shl_is_pow2(q & 63);
    pow2_mono(q & 63, q);
}

/// `Size::align_to`'s result `r` in `pow2` terms, for any alignment and an offset up to `2^62`.
#[lemma]
#[requires(x.raw <= 4611686018427387904u64)]
#[requires(forall(|b: USize|
    ((b
        == (BitVec::<64, false>::from_int(1)
            << (BitVec::from_int(a.pow2) & BitVec::from_int(63))).to_int())
        && x.raw + b - 1 <= u64::MAX)
    ==> (x.raw <= r.raw && r.raw < x.raw + b)))]
#[ensures(forall(|q: USize|
    q == a.pow2
    ==> (x.raw <= r.raw && r.raw < x.raw + pow2(q) && r.raw < x.raw + 9223372036854775808u64)))]
fn aligned_within(x: Size, a: Align, r: Size) {
    bytes_within(a.pow2 as u64);
}

/// `pow2` is positive.
#[lemma]
#[thrust_macros::variant(q)]
#[ensures(pow2(q) >= 1)]
fn pow2_pos(q: u64) {
    if q > 0 {
        pow2_pos(q - 1);
    }
}

/// `niche`, if any, is well formed under `dl` and ends at or before `end`.
#[predicate]
#[thrust::opaque]
fn niche_ends_by(niche: Option<Niche>, dl: TargetDataLayout, end: Size) -> bool {
    forall(|n: Niche, s: Size|
        implies(
            niche == Some(n),
            Niche::wf_in(n, dl)
            && implies(Primitive::size_in(n.value, dl, s), n.offset.raw + s.raw <= end.raw)
        ))
}

/// `niche_ends_by` unfolded, for a body that does not reveal it.
#[lemma]
#[requires(niche_ends_by(*niche, *dl, end))]
#[ensures(forall(|n: Niche, s: Size|
    *niche == Some(n)
    ==> (Niche::wf_in(n, *dl)
        && (Primitive::size_in(n.value, *dl, s) ==> n.offset.raw + s.raw <= end.raw))))]
#[thrust::reveal(niche_ends_by)]
fn niche_ends_by_unfold(niche: &Option<Niche>, dl: &TargetDataLayout, end: Size) {}

/// `size` and `2^q` are below `t`, a sum of `weighs`' body.
#[predicate]
fn below_sum(size: Size, q: USize, t: Int) -> bool {
    size.raw < t && pow2(q) <= t
}

/// An alignment `pack` lowers `a` to has at most `a`'s `2^pow2`.
#[lemma]
#[ensures(forall(|p: Align, qp: USize, qa: USize|
    pack == Some(p) && p.pow2 < a.pow2 && qp == p.pow2 && qa == a.pow2 ==> pow2(qp) <= pow2(qa)))]
fn pack_lowers(a: Align, pack: Option<Align>) {
    if let Some(p) = pack {
        if p.pow2 < a.pow2 {
            pow2_mono(p.pow2 as u64, a.pow2 as u64);
        }
    }
}

/// No niche ends by any end.
#[lemma]
#[ensures(niche_ends_by(None, *dl, end))]
#[thrust::reveal(niche_ends_by)]
fn no_niche_ends_by(dl: &TargetDataLayout, end: Size) {}

/// A niche that ends by `end` ends by any later end.
#[lemma]
#[requires(end.raw <= later.raw && niche_ends_by(*niche, *dl, end))]
#[ensures(niche_ends_by(*niche, *dl, later))]
#[thrust::reveal(niche_ends_by)]
fn niche_ends_later(niche: &Option<Niche>, dl: &TargetDataLayout, end: Size, later: Size) {}

/// A niche well formed under `dl` has a primitive with a size there; `k` is the number of entries
/// of `address_space_info`.
#[lemma]
#[requires(forall(|nn: Niche| niche == Some(nn) ==> Niche::wf_in(nn, *dl)))]
#[requires(forall(|s: Seq<(AddressSpace, PointerSpec)>|
    s == (*dl).address_space_info ==> s.len() == k))]
#[ensures(forall(|nn: Niche|
    niche == Some(nn) ==> exists(|s: Size| Primitive::size_in(nn.value, *dl, s) && s.raw >= 0)))]
fn niche_sized(niche: Option<Niche>, dl: &TargetDataLayout, k: usize) {
    if let Some(nn) = niche {
        super::size_in_total(nn.value, dl, k);
    }
}

// Stage 6 spec (README.md, "stage 6"). The `requires` of both methods is the panic condition of
// `univariant_biased` apart from the size: `fields.indices()` builds every field index up to
// `fields.len()`, the single variant is `VariantIdx::new(0)`, and `MaybeUnsized` takes
// `fields.len() - 1`, which wraps below zero (overflow checks are off) so that the slice `[..end]`
// panics; `dl_wf` of the data layout `self.cx` names (the default pointer size is 2, 4 or 8
// bytes, which `Size::checked_add` needs), named by `Cx::dl(*self)` since the calculator's
// model is `self.cx`'s; `niche_wf` of every field's largest niche under that layout
// (`Niche::wf_in`, which `Niche::available` and `Primitive::size` need), the field's layout named
// by `post!` of `Deref::deref` (probes/layout_ref_niche.rs); every field's niche within the
// field, which rustc's layouts satisfy and the sort key's subtractions and the niche of the
// result rely on; and `Scalar::wf_in` of every field whose `backend_repr` is a scalar, which
// `scalar_pair` requires of the two scalars it pairs. Like `niche_wf`, the last is an invariant of
// the layouts rustc computes, not a check of the caller's. The one panic of the offset arithmetic
// is `niche.offset += offset` (`Size::add` on an overflow); `align_to` and `Align::bytes` wrap
// without overflow checks and `checked_add` returns `None`. It needs the prefix's and each field's
// size below the object size bound: then the offset a field is placed at is below the bound plus
// the field's alignment mask (`2^63 - 1` at most, so no rounding wraps), and the niche's offset is
// within its field (`Primitive::size_in` gives every primitive a size, `size_in_total`), so the sum
// stays below `2^64`. A field's size is that of a layout rustc computed, and so is the prefix's
// (the tag's, or the prefix layout's in `layout()`); every layout constructor checks it against
// the bound. No alignment needs a bound, but the first field is placed after the prefix rounded
// to its alignment, which both methods require to end by `2^62` (`prefix_fits`): the offset a
// field is placed at then stays below `2^62 + 2^63`, as the alignment's bytes are at most `2^63`.
//
// `univariant_biased` ensures, besides `arbitrary_of`: it fails only with `UnexpectedUnsized` or
// `SizeOverflow`; `UnexpectedUnsized` only when an unsized field is not the tail of a
// `MaybeUnsized` struct, which does not depend on the order, and then with one of the two, as
// the loop returns `SizeOverflow` at a field before the unsized one when the offset overflows
// there; `SizeOverflow` never when the fields fit in any order (`fits_in_any_order`), so that
// under it a misplaced unsized field gives `UnexpectedUnsized`; with `Start` a niche comes from
// some field's, and with `End` any field's niche gives one; the niche is well formed and lies
// within the size. Both methods also require
// that `F`'s `deref` is a function (`deref_functional`): the code reads each field's layout once,
// so the directions that conclude from some layout `post!` allows (an unsized field gives
// `UnexpectedUnsized`, a field's niche gives `End` one) hold only for the layout `deref` returns. `univariant` needs these
// for its two `expect`s on the `End` layout, and requires that the fields fit in any
// order: rustc assumes the `End` layout succeeds whenever the `Start` one does
// (`expect("alt layout should always work")`), but the two orders pad differently, so one of them
// can overflow `checked_add` or `obj_size_bound` alone; summing every field's size and twice its
// alignment, with the prefix, the aggregate and `repr` alignments, bounds the size of every order.
// rustc's callers do not guarantee this bound: they pass any fields and handle `SizeOverflow`. It
// is a scope restriction, to fields whose sum is below the object size bound, under which no
// `SizeOverflow` path is taken. What the `expect` needs is only that `End` succeeds when `Start`
// does, which no contract states without a model of the padding of the two orders.
//
// Both methods also ensure that an `Ok` layout's size is below that sum S (`weighs`) and its
// alignment at most S, which `layout()` needs to bound the prefix its variants start with. The
// first field starts below ps + 2^pa (the prefix's size and alignment), each field adds at most
// 2^a - 1 of padding and its size s, and the final padding is below the alignment, which is one of
// the field's 2^a, the prefix's 2^pa, the `repr` alignment or the aggregate or `i8` alignment
// (`pack` only lowers them): each is a summand of S not yet spent, as S counts a field's and the
// prefix's alignment twice. `univariant` proves it from its two calls; `univariant_biased` is
// verified against it in its own root, and the other roots take it as part of its contract.
// They ensure too that an `Ok` layout is one `layout_pre` accepts as a field or a prefix, which
// `layout()` passes the prefix's layout on as: its size below the object size bound, for which
// the final check `size.bytes() >= dl.obj_size_bound()` returns `SizeOverflow`.
impl<Cx: HasDataLayout> LayoutCalculator<Cx> {
    /// The panic condition of `univariant` and `univariant_biased` apart from the size.
    #[predicate]
    #[thrust::opaque]
    pub(crate) fn layout_pre<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >(
        self,
        fields: &IndexSlice<FieldIdx, F>,
        kind: StructKind,
    ) -> bool {
        forall(|k: USize| implies(0 <= k && k <= (*fields).len(), <FieldIdx as Idx>::can_new(k)))
        && forall(|z: USize| implies(z == 0usize, <VariantIdx as Idx>::can_new(z)))
        && (!matches!(kind, StructKind::MaybeUnsized) || (*fields).len() > 0)
        && supported_pointer_size(Cx::dl(self))
        && forall(|ps: Size, pa: Align|
            kind != StructKind::Prefixed(ps, pa) || ps.raw < super::obj_bound(Cx::dl(self)))
        && forall(|
            i: usize,
            l: LayoutData<FieldIdx, VariantIdx>,
            d: &&LayoutData<FieldIdx, VariantIdx>
        |
            implies(
                0 <= i && i < (*fields).len()
                && thrust_macros::post!(<F as Deref>::deref(&(*fields)[i]), d)
                && **d == l,
                l.size.raw < super::obj_bound(Cx::dl(self))
            ))
        && forall(|
            i: usize,
            l: LayoutData<FieldIdx, VariantIdx>,
            d: &&LayoutData<FieldIdx, VariantIdx>,
            n: Niche
        |
            implies(
                0 <= i && i < (*fields).len()
                && thrust_macros::post!(<F as Deref>::deref(&(*fields)[i]), d)
                && **d == l
                && l.largest_niche == Some(n),
                Niche::wf_in(n, Cx::dl(self))
            ))
        && forall(|
            i: usize,
            l: LayoutData<FieldIdx, VariantIdx>,
            d: &&LayoutData<FieldIdx, VariantIdx>,
            n: Niche,
            s: Size
        |
            implies(
                0 <= i && i < (*fields).len()
                && thrust_macros::post!(<F as Deref>::deref(&(*fields)[i]), d)
                && **d == l
                && l.largest_niche == Some(n)
                && Primitive::size_in(n.value, Cx::dl(self), s),
                n.offset.raw + s.raw <= l.size.raw
            ))
        && forall(|
            i: usize,
            l: LayoutData<FieldIdx, VariantIdx>,
            d: &&LayoutData<FieldIdx, VariantIdx>,
            c: Scalar
        |
            implies(
                0 <= i && i < (*fields).len()
                && thrust_macros::post!(<F as Deref>::deref(&(*fields)[i]), d)
                && **d == l
                && l.backend_repr == BackendRepr::Scalar(c),
                Scalar::wf_in(c, Cx::dl(self))
            ))
    }

    /// The no-overflow condition of placing the first field after a prefix: the prefix's size plus
    /// the bytes `b` of its alignment after `pack` is at most `2^62`.
    #[predicate]
    pub(crate) fn prefix_fits(repr: &ReprOptions, kind: StructKind) -> bool {
        forall(|ps: Size, pa: Align, q: USize, b: USize|
            implies(
                kind == StructKind::Prefixed(ps, pa)
                && (q == pa.pow2
                    || exists(|p: Align|
                        (*repr).pack == Some(p) && p.pow2 < pa.pow2 && q == p.pow2))
                && (b
                    == (BitVec::<64, false>::from_int(1)
                        << (BitVec::from_int(q) & BitVec::from_int(63))).to_int()),
                ps.raw + b <= 4611686018427387904u64
            ))
    }

    /// `w` is the weight of `fields`: the sum of each field's size and twice its alignment.
    #[predicate]
    pub(crate) fn weight<
        'a,
        I: Idx,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >(
        fields: &IndexSlice<I, F>,
        w: USize,
    ) -> bool {
        w == weight_first(weight_seq::<F>(*fields, (*fields).len()), (*fields).len())
    }

    /// `s` is the weight of `fields` with the prefix's size and twice its alignment, the `repr`
    /// alignment and the aggregate and `i8` alignments of `dl`. It bounds the size and the
    /// alignment of every order of the fields.
    #[predicate]
    #[thrust::opaque]
    pub(crate) fn weighs<
        'a,
        FieldIdx: Idx + Model<Ty: PartialEq>,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted<Ty: PartialEq>,
    >(
        fields: &IndexSlice<FieldIdx, F>,
        repr: &ReprOptions,
        kind: StructKind,
        dl: TargetDataLayout,
        s: USize,
    ) -> bool {
        exists(|w: USize, p: USize, r: USize, qa: USize, qi: USize|
            Self::weight::<FieldIdx, FieldIdx, VariantIdx, F>(fields, w)
            && ((forall(|ps: Size, pa: Align| kind != StructKind::Prefixed(ps, pa)) && p == 0)
                || exists(|ps: Size, pa: Align, q: USize|
                    kind == StructKind::Prefixed(ps, pa)
                    && q == pa.pow2
                    && p == pow2(q) * 2 + ps.raw))
            && (((*repr).align == None && r == 0)
                || exists(|ra: Align, q: USize|
                    (*repr).align == Some(ra) && q == ra.pow2 && r == pow2(q)))
            && qa == dl.aggregate_align.pow2
            && qi == dl.i8_align.pow2
            && s == w + p + r + pow2(qa) + pow2(qi))
    }

    /// Every order of the fields stays below the object size bound of the data layout.
    #[predicate]
    #[thrust::opaque]
    pub(crate) fn fits_in_any_order<
        'a,
        FieldIdx: Idx + Model<Ty: PartialEq>,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted<Ty: PartialEq>,
    >(
        self,
        fields: &IndexSlice<FieldIdx, F>,
        repr: &ReprOptions,
        kind: StructKind,
    ) -> bool {
        exists(|s: USize, b: USize|
            Self::weighs::<FieldIdx, VariantIdx, F>(fields, repr, kind, Cx::dl(self), s)
            && ((Cx::dl(self).default_address_space_pointer_spec.pointer_size.raw == 2
                && b == 32768u64)
                || (Cx::dl(self).default_address_space_pointer_spec.pointer_size.raw == 4
                    && b == 2147483648u64)
                || (Cx::dl(self).default_address_space_pointer_spec.pointer_size.raw == 8
                    && b == 2305843009213693952u64))
            && s < b)
    }

    /// `F`'s `deref` is a function: each value of `F` dereferences to one layout. `post!` of a
    /// generic `Deref::deref` is a relation, as Creusot's `T::deref.postcondition` is, so a
    /// contract that names a field's layout by `exists d. post!(.., d) && **d == l` speaks of every
    /// layout the relation allows; this predicate makes that the one layout `deref` returns.
    #[predicate]
    pub(crate) fn deref_unique<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >() -> bool {
        forall(|
            x: <F as Model>::Ty,
            d1: &&LayoutData<FieldIdx, VariantIdx>,
            d2: &&LayoutData<FieldIdx, VariantIdx>
        |
            implies(
                thrust_macros::post!(<F as Deref>::deref(&x), d1)
                && thrust_macros::post!(<F as Deref>::deref(&x), d2),
                **d1 == **d2
            ))
    }

    /// `F::weight_of` is the weight of the layout `F`'s `deref` returns: `weight_of` of a value is its
    /// layout's size plus twice its alignment's bytes at every layout `post!` allows (a read of a
    /// field gives such a layout, so the field's weight is that of the layout read), and is
    /// non-negative. Opaque, so that a proof that reads no weights sees one symbol: the functions
    /// that read weights reveal it.
    #[predicate]
    #[thrust::opaque]
    pub(crate) fn weight_graph<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >() -> bool {
        forall(|x: <F as Model>::Ty, d: &&LayoutData<FieldIdx, VariantIdx>, q: USize|
            implies(
                thrust_macros::post!(<F as Deref>::deref(&x), d) && q == (**d).align.abi.pow2,
                F::weight_of(x) == pow2(q) * 2 + (**d).size.raw
            ))
        && forall(|x: <F as Model>::Ty| F::weight_of(x) >= 0)
    }

    /// `F::size_of` and `F::align_of` of a value are the size and alignment of the layout `F`'s
    /// `deref` returns. Opaque and apart from `weight_graph`, as `weight_graph` is apart from
    /// `deref_unique`, so that a proof that reads weights but no sizes does not carry these ties:
    /// `field_size_align_is` reveals it.
    #[predicate]
    #[thrust::opaque]
    pub(crate) fn size_align_graph<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >() -> bool {
        forall(|x: <F as Model>::Ty, d: &&LayoutData<FieldIdx, VariantIdx>|
            implies(
                thrust_macros::post!(<F as Deref>::deref(&x), d),
                F::size_of(x) == (**d).size.raw && F::align_of(x) == (**d).align.abi
            ))
    }

    /// `F`'s `deref` is a function (`deref_unique`) and `F::weight_of` is the weight of the layout
    /// it returns (`weight_graph`), and `F::size_of` and `F::align_of` are its size and alignment
    /// (`size_align_graph`). It is a requirement on `F` that the
    /// verified functions state and no root discharges, as `deref_unique` is. A real field type
    /// satisfies it: rustc's `Layout` dereferences to the interned `&LayoutData`, `weight_of` of
    /// it is the weight of that referent, a function of the field's value as `deref` is, and a
    /// size and an alignment's bytes are non-negative. Functions that do not read weights
    /// (`place_field`) require `deref_unique` alone.
    #[predicate]
    pub(crate) fn deref_functional<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >() -> bool {
        Self::deref_unique::<FieldIdx, VariantIdx, F>()
        && Self::weight_graph::<FieldIdx, VariantIdx, F>()
        && Self::size_align_graph::<FieldIdx, VariantIdx, F>()
    }

    /// An invariant of the layouts rustc computes that `place_field` relies on: the size below the
    /// object size bound, and the niche well formed, starting within the field and ending by its
    /// end where its primitive has a size.
    #[predicate]
    #[thrust::opaque]
    fn field_wf<FieldIdx: Idx + Model, VariantIdx: Idx>(
        l: LayoutData<FieldIdx, VariantIdx>,
        dl: TargetDataLayout,
    ) -> bool {
        l.size.raw < super::obj_bound(dl)
        && forall(|n: Niche, s: Size|
            implies(
                l.largest_niche == Some(n),
                Niche::wf_in(n, dl)
                && n.offset.raw <= l.size.raw
                && implies(Primitive::size_in(n.value, dl, s), n.offset.raw + s.raw <= l.size.raw)
            ))
    }

    /// What `place_fields` needs of every field's layout, which `layout_pre` states: the size below
    /// the object size bound, and the niche well formed and ending by the field's end where its
    /// primitive has a size.
    #[predicate]
    fn fields_ok<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >(
        fields: &IndexSlice<FieldIdx, F>,
        dl: TargetDataLayout,
    ) -> bool {
        forall(|
            i: USize,
            l: LayoutData<FieldIdx, VariantIdx>,
            d: &&LayoutData<FieldIdx, VariantIdx>,
            n: Niche,
            s: Size
        |
            implies(
                0 <= i && i < (*fields).len()
                && thrust_macros::post!(<F as Deref>::deref(&(*fields)[i]), d)
                && **d == l,
                l.size.raw < super::obj_bound(dl)
                && implies(
                    l.largest_niche == Some(n),
                    Niche::wf_in(n, dl)
                    && implies(
                        Primitive::size_in(n.value, dl, s),
                        n.offset.raw + s.raw <= l.size.raw
                    )
                )
            ))
    }

    /// The field `field` at index `i` of fields that are `fields_ok` under `dl`, whose layout
    /// (`deref`'s one result, `deref_unique`) has the niche `niche`, is `field_wf` there, which
    /// `place_field` requires: the niche starts
    /// within the field, since its primitive has a size (`niche_sized`, `k` being the number of
    /// entries of `address_space_info`) and the niche ends by the field's end.
    #[lemma]
    #[requires(Self::fields_ok::<FieldIdx, VariantIdx, F>(fields, *dl))]
    #[requires(
        <FieldIdx as Idx>::index_logic(i) < (*fields).len()
        && *field == (*fields)[<FieldIdx as Idx>::index_logic(i)]
    )]
    #[requires(Self::deref_unique::<FieldIdx, VariantIdx, F>())]
    #[requires(exists(|d: &&LayoutData<FieldIdx, VariantIdx>|
        thrust_macros::post!(<F as Deref>::deref(field), d) && (**d).largest_niche == niche))]
    #[requires(forall(|s: Seq<(AddressSpace, PointerSpec)>|
        s == (*dl).address_space_info ==> s.len() == k))]
    #[ensures(forall(|d: &&LayoutData<FieldIdx, VariantIdx>|
        !thrust_macros::post!(<F as Deref>::deref(field), d)
        || Self::field_wf::<FieldIdx, VariantIdx>(**d, *dl)))]
    #[thrust::reveal(LayoutCalculator::field_wf)]
    fn field_wf_of_fields_ok<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >(
        fields: &IndexSlice<FieldIdx, F>,
        i: FieldIdx,
        field: &F,
        niche: Option<Niche>,
        dl: &TargetDataLayout,
        k: usize,
    ) {
        niche_sized(niche, dl, k);
    }

    /// The weights at the first `k` entries of an order that is `order_ok` for `n` fields sum to at
    /// most the `n` weights, for every `k` up to `n` and non-negative weights: the bound
    /// `place_fields`' invariant states, here a lemma of its own so that its goal does not read the
    /// unknowns of the code before the loop.
    #[lemma]
    #[requires(Self::order_ok::<FieldIdx>(order, n, kind))]
    #[ensures(forall(|ts: Seq<Int>, k: USize|
        (0 <= k && k <= n && forall(|x: USize| 0 <= x && x < n ==> ts[x] >= 0))
        ==> (weight_at::<IndexVec<u32, FieldIdx>>(ts, order, k) <= weight_first(ts, n))))]
    fn weight_at_le_of_order_ok<FieldIdx: Idx + Model>(
        order: Ghost<IndexVec<u32, FieldIdx>>,
        n: usize,
        kind: StructKind,
    ) {
        thrust_macros::use_lemma!(forall(|ts: Ghost<Seq<Int>>, k: usize|
            weights::weight_at_le_distinct(order, ts, k, n)));
    }

    /// The `n` fields' weights are non-negative (`weight_graph`), as `weights_are` makes `ts` the
    /// fields' weights (`weight_seq_nth`).
    #[lemma]
    #[requires(Self::weight_graph::<FieldIdx, VariantIdx, F>() && n == (*fields).len())]
    #[ensures(forall(|ts: Seq<Int>, x: USize|
        Self::weights_are::<FieldIdx, VariantIdx, F>(fields, ts) && 0 <= x && x < n
        ==> ts[x] >= 0))]
    #[thrust::reveal(LayoutCalculator::weight_graph)]
    fn weights_nonneg<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >(
        fields: &IndexSlice<FieldIdx, F>,
        n: usize,
    ) {
        weight_seq_nth::<F>(n);
    }

    /// No unsized field is misplaced when, at every position of an `order_ok` order, the field is
    /// sized, or unsized only last in a `MaybeUnsized` struct where `unsized_field` holds one.
    #[lemma]
    #[requires(Self::order_ok::<FieldIdx>(*order, (*fields).len(), kind))]
    #[requires(
        unsized_field != None
        || forall(|j: USize, i: USize, d: &&LayoutData<FieldIdx, VariantIdx>|
            (0 <= j && j < (*fields).len()
                && i == <FieldIdx as Idx>::index_logic((*order)[j])
                && thrust_macros::post!(<F as Deref>::deref(&(*fields)[i]), d))
            ==> (**d).backend_repr != BackendRepr::Memory { sized: false })
    )]
    #[requires(
        unsized_field == None
        || (matches!(kind, StructKind::MaybeUnsized)
            && forall(|j: USize, i: USize, d: &&LayoutData<FieldIdx, VariantIdx>|
                (0 <= j && j < (*fields).len()
                    && i == <FieldIdx as Idx>::index_logic((*order)[j])
                    && thrust_macros::post!(<F as Deref>::deref(&(*fields)[i]), d))
                ==> ((j + 1 == (*fields).len())
                    == ((**d).backend_repr == BackendRepr::Memory { sized: false }))))
    )]
    #[ensures(!Self::unsized_misplaced::<FieldIdx, VariantIdx, F>(fields, kind))]
    #[thrust::reveal(LayoutCalculator::unsized_misplaced)]
    fn none_misplaced_of_placed<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >(
        fields: &IndexSlice<FieldIdx, F>,
        order: &IndexVec<u32, FieldIdx>,
        kind: StructKind,
        unsized_field: Option<&F>,
    ) {
    }

    /// With `End` and no niche found, no field has a niche when the field at every position of an
    /// `order_ok` order has none.
    #[lemma]
    #[requires(Self::order_ok::<FieldIdx>(*order, (*fields).len(), kind))]
    #[requires(
        matches!(*niche_bias, NicheBias::End) && largest_niche == None
        ==> forall(|j: USize, i: USize, d: &&LayoutData<FieldIdx, VariantIdx>|
            (0 <= j && j < (*fields).len()
                && i == <FieldIdx as Idx>::index_logic((*order)[j])
                && thrust_macros::post!(<F as Deref>::deref(&(*fields)[i]), d))
            ==> (**d).largest_niche == None)
    )]
    #[ensures(
        (matches!(*niche_bias, NicheBias::End)
            && Self::some_field_niche::<FieldIdx, VariantIdx, F>(fields))
        ==> largest_niche != None
    )]
    #[thrust::reveal(LayoutCalculator::some_field_niche)]
    fn end_niche_of_placed<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >(
        fields: &IndexSlice<FieldIdx, F>,
        order: &IndexVec<u32, FieldIdx>,
        kind: StructKind,
        niche_bias: &NicheBias,
        largest_niche: Option<Niche>,
    ) {
    }

    /// The weight `ts` gives the field `field` at index `i` of the `n` fields is the weight of its
    /// layout, twice its alignment's bytes and its size (`weight_graph`), as `weights_are` makes
    /// `ts` the fields' weights (`weight_seq_nth`).
    #[lemma]
    #[requires(Self::weight_graph::<FieldIdx, VariantIdx, F>())]
    #[requires(
        <FieldIdx as Idx>::index_logic(i) < (*fields).len()
        && *field == (*fields)[<FieldIdx as Idx>::index_logic(i)]
        && n == (*fields).len()
    )]
    #[ensures(forall(|ts: Seq<Int>, d: &&LayoutData<FieldIdx, VariantIdx>, qf: USize|
        (Self::weights_are::<FieldIdx, VariantIdx, F>(fields, ts)
            && thrust_macros::post!(<F as Deref>::deref(field), d)
            && qf == (**d).align.abi.pow2)
        ==> ts[<FieldIdx as Idx>::index_logic(i)] == pow2(qf) * 2 + (**d).size.raw))]
    #[thrust::reveal(LayoutCalculator::weight_graph)]
    fn field_weight_is<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >(
        fields: &IndexSlice<FieldIdx, F>,
        i: FieldIdx,
        field: &F,
        n: usize,
    ) {
        weight_seq_nth::<F>(n);
    }

    /// `F::size_of` and `F::align_of` of the field `field` are its layout's size and alignment
    /// (`size_align_graph`).
    #[lemma]
    #[requires(Self::size_align_graph::<FieldIdx, VariantIdx, F>())]
    #[ensures(forall(|d: &&LayoutData<FieldIdx, VariantIdx>|
        thrust_macros::post!(<F as Deref>::deref(field), d)
        ==> (F::size_of(*field) == (**d).size.raw && F::align_of(*field) == (**d).align.abi)))]
    #[thrust::reveal(LayoutCalculator::size_align_graph)]
    fn field_size_align_is<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >(
        field: &F,
    ) {
    }

    /// `fields_ok` for the data layout `dl` of `self`, from `layout_pre`: the conjuncts of
    /// `layout_pre` over the fields' layouts, stated at `dl`. A lemma of its own, so that its goal
    /// does not read the unknowns of a caller's code before the call.
    #[requires(Self::layout_pre::<FieldIdx, VariantIdx, F>(*self, fields, kind))]
    #[requires(*dl == Cx::dl(*self))]
    #[ensures(Self::fields_ok::<FieldIdx, VariantIdx, F>(fields, *dl))]
    #[thrust::reveal(LayoutCalculator::layout_pre)]
    fn fields_ok_of_layout_pre<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >(
        &self,
        fields: &IndexSlice<FieldIdx, F>,
        kind: StructKind,
        dl: &TargetDataLayout,
    ) {
    }

    /// `n` offsets with a memory order that `order_ok` holds of make an
    /// `Arbitrary` shape that `arbitrary_of` holds of.
    #[lemma]
    #[requires(o.len() == n && Self::order_ok::<FieldIdx>(m, n, kind))]
    #[ensures(forall(|
        fs: FieldsShape<FieldIdx>,
        oo: IndexVec<FieldIdx, Size>,
        mm: IndexVec<u32, FieldIdx>
    |
        fs == FieldsShape::Arbitrary { offsets: oo, in_memory_order: mm } && o == oo && m == mm
        ==> FieldsShape::<FieldIdx>::arbitrary_of(fs, n)))]
    #[thrust::reveal(super::FieldsShape::arbitrary_of)]
    fn arbitrary_of_of_order_ok<FieldIdx: Idx + Model<Ty: PartialEq>>(
        o: Ghost<IndexVec<FieldIdx, Size>>,
        m: Ghost<IndexVec<u32, FieldIdx>>,
        n: usize,
        kind: StructKind,
    ) {
    }

    /// A bound on `size` and `2^align` by the sum of `weighs`' body is one by
    /// every `s` that `weighs` holds of. The sum is stated per case of the prefix and the `repr`
    /// alignment by a `match`, with the fields' weight the term `weight_total`, so that each
    /// quantifier of the `requires` binds one value (`q == align.pow2`) and the prefix's and the
    /// `repr` alignment's parts are terms, not bound variables the solver has to instantiate under
    /// the recursive `pow2`.
    #[lemma]
    #[requires(forall(|q: USize, qa: USize, qi: USize|
        q == align.pow2 && qa == (*dl).aggregate_align.pow2 && qi == (*dl).i8_align.pow2 ==> match kind {
            StructKind::Prefixed(ps, pa) => forall(|qp: USize| qp != pa.pow2
                || match (*repr).align {
                    Some(ra) => forall(|qr: USize| qr != ra.pow2
                        || below_sum(size, q, weight_total::<FieldIdx, F>(fields) + pow2(qp) * 2 + ps.raw + pow2(qr) + pow2(qa) + pow2(qi))),
                    None => below_sum(size, q, weight_total::<FieldIdx, F>(fields) + pow2(qp) * 2 + ps.raw + pow2(qa) + pow2(qi)),
                }),
            _ => match (*repr).align {
                Some(ra) => forall(|qr: USize| qr != ra.pow2
                    || below_sum(size, q, weight_total::<FieldIdx, F>(fields) + pow2(qr) + pow2(qa) + pow2(qi))),
                None => below_sum(size, q, weight_total::<FieldIdx, F>(fields) + pow2(qa) + pow2(qi)),
            },
        }))]
    #[ensures(forall(|s: USize, q: USize|
        Self::weighs::<FieldIdx, VariantIdx, F>(fields, repr, kind, *dl, s) && q == align.pow2
        ==> (size.raw < s && pow2(q) <= s)))]
    #[thrust::reveal(LayoutCalculator::weighs)]
    fn weighs_bound_of_unfolded<
        'a,
        FieldIdx: Idx + Model<Ty: PartialEq>,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted + Model<Ty: PartialEq>,
    >(
        fields: &IndexSlice<FieldIdx, F>,
        repr: &ReprOptions,
        kind: StructKind,
        dl: &TargetDataLayout,
        size: Size,
        align: Align,
    ) {
    }

    /// `ts` holds each field's weight: its size and twice its alignment's bytes.
    #[predicate]
    fn weights_are<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >(
        fields: &IndexSlice<FieldIdx, F>,
        ts: Seq<Int>,
    ) -> bool {
        ts == weight_seq::<F>(*fields, (*fields).len())
    }

    /// `order` is a permutation of the `n` field indices, which holds the last field last when
    /// the struct is `MaybeUnsized`.
    #[predicate]
    fn order_ok<FieldIdx: Idx + Model>(order: IndexVec<u32, FieldIdx>, n: USize, kind: StructKind) -> bool {
        order.len() == n
        && distinct::<IndexVec<u32, FieldIdx>>(order, n)
        && forall(|j: USize| implies(0 <= j && j < n, <FieldIdx as Idx>::index_logic(order[j]) < n))
        && forall(|i: USize|
            implies(
                0 <= i && i < n,
                exists(|j: USize| 0 <= j && j < n && <FieldIdx as Idx>::index_logic(order[j]) == i)
            ))
        && (!matches!(kind, StructKind::MaybeUnsized)
            || <FieldIdx as Idx>::index_logic(order[n - 1]) == n - 1)
    }

    /// An unsized field is not the tail of a `MaybeUnsized` struct.
    #[predicate]
    #[thrust::opaque]
    fn unsized_misplaced<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >(
        fields: &IndexSlice<FieldIdx, F>,
        kind: StructKind,
    ) -> bool {
        exists(|
            i: USize,
            l: LayoutData<FieldIdx, VariantIdx>,
            d: &&LayoutData<FieldIdx, VariantIdx>
        |
            0 <= i && i < (*fields).len()
            && thrust_macros::post!(<F as Deref>::deref(&(*fields)[i]), d)
            && **d == l
            && l.backend_repr == BackendRepr::Memory { sized: false }
            && (!matches!(kind, StructKind::MaybeUnsized) || i + 1 < (*fields).len()))
    }

    /// Some field has a largest niche.
    #[predicate]
    #[thrust::opaque]
    fn some_field_niche<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >(
        fields: &IndexSlice<FieldIdx, F>,
    ) -> bool {
        exists(|
            i: USize,
            l: LayoutData<FieldIdx, VariantIdx>,
            d: &&LayoutData<FieldIdx, VariantIdx>,
            n: Niche
        |
            0 <= i && i < (*fields).len()
            && thrust_macros::post!(<F as Deref>::deref(&(*fields)[i]), d)
            && **d == l
            && l.largest_niche == Some(n))
    }

    #[requires(Self::layout_pre::<FieldIdx, VariantIdx, F>(*self, fields, kind))]
    #[requires(Self::prefix_fits(repr, kind))]
    #[requires(Self::deref_functional::<FieldIdx, VariantIdx, F>())]
    #[requires(Self::fits_in_any_order::<FieldIdx, VariantIdx, F>(*self, fields, repr, kind))]
    #[ensures(forall(|l: LayoutData<FieldIdx, VariantIdx>|
        result != Ok(l) || FieldsShape::<FieldIdx>::arbitrary_of(l.fields, (*fields).len())))]
    #[ensures(forall(|l: LayoutData<FieldIdx, VariantIdx>, s: USize, q: USize|
        (result == Ok(l)
            && Self::weighs::<FieldIdx, VariantIdx, F>(fields, repr, kind, Cx::dl(*self), s)
            && q == l.align.abi.pow2)
        ==> (l.size.raw < s && pow2(q) <= s)))]
    #[ensures(forall(|l: LayoutData<FieldIdx, VariantIdx>|
        result == Ok(l) ==> l.size.raw < super::obj_bound(Cx::dl(*self))))]
    #[thrust::reveal(LayoutCalculator::layout_pre, LayoutCalculator::univariant_biased_post)]
    pub fn univariant<
        'a,
        FieldIdx: Idx + Model<Ty: PartialEq>,
        VariantIdx: Idx + Model<Ty: PartialEq>,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Debug + Copy + Weighted<Ty: PartialEq>,
    >(
        &self,
        fields: &IndexSlice<FieldIdx, F>,
        repr: &ReprOptions,
        kind: StructKind,
    ) -> LayoutCalculatorResult<FieldIdx, VariantIdx, F>
    where
        Cx: Model<Ty: PartialEq>,
    {
        let dl = self.cx.data_layout();
        let layout = self.univariant_biased(fields, repr, kind, NicheBias::Start);

        if let Ok(layout) = &layout {
            if !matches!(kind, StructKind::MaybeUnsized) {
                if let Some(niche) = layout.largest_niche {
                    let head_space = niche.offset.bytes();
                    let niche_len = niche.value.size(dl).bytes();
                    let tail_space = layout.size.bytes() - head_space - niche_len;

                    if fields.len() > 1 && head_space != 0 && tail_space > 0 {
                        let alt_layout = self
                            .univariant_biased(fields, repr, kind, NicheBias::End)
                            .expect("alt layout should always work");
                        let alt_niche = alt_layout
                            .largest_niche
                            .expect("alt layout should have a niche like the regular one");
                        let alt_head_space = alt_niche.offset.bytes();
                        let alt_niche_len = alt_niche.value.size(dl).bytes();
                        let alt_tail_space =
                            alt_layout.size.bytes() - alt_head_space - alt_niche_len;

                        // Rewrite: rustc's `debug_assert_eq!` as `assert_eq!`, so that the
                        // equality is checked with debug assertions off; it reads
                        // `unbiased_size` of `univariant_biased_post`.
                        assert_eq!(layout.size.bytes(), alt_layout.size.bytes());

                        let prefer_alt_layout =
                            alt_head_space > head_space && alt_head_space > tail_space;

                        debug!(
                            "sz: {}, default_niche_at: {}+{}, default_tail_space: {}, alt_niche_at/head_space: {}+{}, alt_tail: {}, num_fields: {}, better: {}\n\
                            layout: {}\n\
                            alt_layout: {}\n",
                            layout.size.bytes(),
                            head_space,
                            niche_len,
                            tail_space,
                            alt_head_space,
                            alt_niche_len,
                            alt_tail_space,
                            layout.fields.count(),
                            prefer_alt_layout,
                            self.format_field_niches(layout, fields),
                            self.format_field_niches(&alt_layout, fields),
                        );

                        if prefer_alt_layout {
                            return Ok(alt_layout);
                        }
                    }
                }
            }
        }
        layout
    }

    /// The offset the fields start at: 0, or after a prefix, its size rounded up to its alignment
    /// lowered by `pack`.
    #[logic]
    fn fields_start(kind: StructKind, pack: Option<Align>) -> Int {
        match kind {
            StructKind::Prefixed(ps, pa) => align_up(BitVec::<64, false>::from_int(ps.raw), packed(pa, pack)),
            _ => 0,
        }
    }

    /// The alignment before the fields: the `i8` alignment with `pack`, the aggregate one without,
    /// and the prefix's, lowered by `pack`.
    #[logic]
    fn start_align(kind: StructKind, pack: Option<Align>, dl: TargetDataLayout) -> Align {
        match kind {
            StructKind::Prefixed(_, pa) => align_max(
                match pack {
                    Some(_) => dl.i8_align,
                    None => dl.aggregate_align,
                },
                packed(pa, pack)
            ),
            _ => match pack {
                Some(_) => dl.i8_align,
                None => dl.aggregate_align,
            },
        }
    }

    /// The struct's alignment: the greatest of the alignment before the fields, the fields'
    /// (lowered by `pack`) and the `repr` alignment. Opaque, so that a goal that only carries
    /// `unbiased_size` or `order_size_unbiased` sees one symbol rather than the recursive
    /// `align_max_first`: `size_unbiased_of_placed` reveals it.
    #[logic]
    #[thrust::opaque]
    fn struct_align<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >(
        fields: &IndexSlice<FieldIdx, F>,
        repr: &ReprOptions,
        kind: StructKind,
        dl: TargetDataLayout,
    ) -> Align {
        match (*repr).align {
            Some(ra) => align_max(
                align_max_first::<F>(
                    *fields,
                    (*fields).len(),
                    (*repr).pack,
                    Self::start_align(kind, (*repr).pack, dl)
                ),
                ra
            ),
            None => align_max_first::<F>(
                *fields,
                (*fields).len(),
                (*repr).pack,
                Self::start_align(kind, (*repr).pack, dl)
            ),
        }
    }

    /// The size `univariant_biased` gives a struct that is not `MaybeUnsized`, whichever its niche
    /// bias: with the field order optimized (`field_order_fixed` false, more than one field), the
    /// fields' sizes added from the fields' start, rounded up to the struct's alignment, as the
    /// sort groups the fields by a pseudo-alignment that leaves no padding between them;
    /// otherwise the end of the fields placed in their declared order, rounded up so.
    #[logic]
    #[thrust::opaque]
    pub(crate) fn unbiased_size<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >(
        fields: &IndexSlice<FieldIdx, F>,
        repr: &ReprOptions,
        kind: StructKind,
        dl: TargetDataLayout,
    ) -> Int {
        if !ReprOptions::field_order_fixed(*repr) && (*fields).len() > 1 {
            align_up(
                BitVec::<64, false>::from_int(
                    Self::fields_start(kind, (*repr).pack)
                        + weight_first(size_seq::<F>(*fields, (*fields).len()), (*fields).len())
                ),
                Self::struct_align::<FieldIdx, VariantIdx, F>(fields, repr, kind, dl)
            )
        } else {
            align_up(
                BitVec::<64, false>::from_int(
                    placed_first::<F>(
                        *fields,
                        (*fields).len(),
                        BitVec::<64, false>::from_int(Self::fields_start(kind, (*repr).pack)),
                        (*repr).pack
                    )
                ),
                Self::struct_align::<FieldIdx, VariantIdx, F>(fields, repr, kind, dl)
            )
        }
    }

    /// The fields placed in `order` from `fields_start`, rounded up to `struct_align`, end at
    /// `unbiased_size` when the struct is not `MaybeUnsized`: what the order `univariant_biased`
    /// chooses gives `univariant_biased_place`. Opaque, so that the goals before the size see one
    /// atom: `size_unbiased_of_placed` reveals it.
    #[predicate]
    #[thrust::opaque]
    fn order_size_unbiased<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >(
        fields: &IndexSlice<FieldIdx, F>,
        repr: &ReprOptions,
        kind: StructKind,
        dl: TargetDataLayout,
        order: IndexVec<u32, FieldIdx>,
    ) -> bool {
        matches!(kind, StructKind::MaybeUnsized)
        || (align_up(
                BitVec::<64, false>::from_int(
                    placed_at::<F, IndexVec<u32, FieldIdx>>(
                        *fields,
                        order,
                        (*fields).len(),
                        BitVec::<64, false>::from_int(Self::fields_start(kind, (*repr).pack)),
                        (*repr).pack
                    )
                ),
                Self::struct_align::<FieldIdx, VariantIdx, F>(fields, repr, kind, dl)
            )
            == Self::unbiased_size::<FieldIdx, VariantIdx, F>(fields, repr, kind, dl))
    }

    /// The size `univariant_biased_place` computes from the end and the
    /// alignment `place_fields` leaves, with the `repr` alignment, is `unbiased_size` under
    /// `order_size_unbiased`, as the alignment does not depend on the order
    /// (`align_max_at_permutation`).
    #[lemma]
    #[requires(
        n == (*fields).len() && Self::order_ok::<FieldIdx>(order, n, kind) && pack == (*repr).pack
    )]
    #[requires(
        Self::order_size_unbiased::<FieldIdx, VariantIdx, F>(fields, repr, kind, *dl, order)
    )]
    #[requires(
        offset0.raw == Self::fields_start(kind, (*repr).pack)
        && align0 == Self::start_align(kind, (*repr).pack, *dl)
    )]
    #[requires(
        end.raw
            == placed_at::<F, IndexVec<u32, FieldIdx>>(
                *fields,
                order,
                (*fields).len(),
                BitVec::<64, false>::from_int(offset0.raw),
                (*repr).pack
            )
    )]
    #[requires(
        placed_align
            == align_max_at::<F, IndexVec<u32, FieldIdx>>(
                *fields,
                order,
                (*fields).len(),
                (*repr).pack,
                align0
            )
    )]
    #[requires(match (*repr).align {
        Some(ra) => align == align_max(placed_align, ra),
        None => align == placed_align,
    })]
    #[requires(size.raw == align_up(BitVec::<64, false>::from_int(end.raw), align))]
    #[ensures(
        matches!(kind, StructKind::MaybeUnsized)
        || size.raw == Self::unbiased_size::<FieldIdx, VariantIdx, F>(fields, repr, kind, *dl)
    )]
    #[thrust::reveal(LayoutCalculator::order_size_unbiased, LayoutCalculator::struct_align)]
    fn size_unbiased_of_placed<
        'a,
        FieldIdx: Idx + Model,
        VariantIdx: Idx,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted,
    >(
        fields: &IndexSlice<FieldIdx, F>,
        repr: &ReprOptions,
        kind: StructKind,
        dl: &TargetDataLayout,
        order: Ghost<IndexVec<u32, FieldIdx>>,
        n: usize,
        pack: Option<Align>,
        offset0: Ghost<Size>,
        align0: Ghost<Align>,
        end: Size,
        placed_align: Align,
        align: Align,
        size: Size,
    ) {
        let fields_g = thrust_macros::ghost!(|
            fields: &IndexSlice<FieldIdx, F>
        | -> Seq<<F as Model>::Ty> { *fields });
        thrust_macros::use_lemma!(
            align_max_at_permutation::<F, IndexVec<u32, FieldIdx>>(fields_g, order, n, pack, align0)
        );
    }

    /// `univariant_biased`'s postcondition, the conjunction of its ten `ensures`, named so that
    /// it reaches `univariant_biased`'s return from `univariant_biased_place`'s as one atom.
    #[predicate]
    #[thrust::opaque]
    pub(crate) fn univariant_biased_post<
        'a,
        FieldIdx: Idx + Model<Ty: PartialEq>,
        VariantIdx: Idx + Model<Ty: PartialEq>,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Debug + Copy + Weighted<Ty: PartialEq>,
    >(
        self,
        fields: &IndexSlice<FieldIdx, F>,
        repr: &ReprOptions,
        kind: StructKind,
        niche_bias: NicheBias,
        result: LayoutCalculatorResult<FieldIdx, VariantIdx, F>,
    ) -> bool
    where
        Cx: Model<Ty: PartialEq>,
    {
        forall(|l: LayoutData<FieldIdx, VariantIdx>|
            result != Ok(l) || FieldsShape::<FieldIdx>::arbitrary_of(l.fields, (*fields).len()))
        && forall(|l: LayoutData<FieldIdx, VariantIdx>, s: USize, q: USize|
            implies(
                result == Ok(l)
                && Self::weighs::<FieldIdx, VariantIdx, F>(fields, repr, kind, Cx::dl(self), s)
                && q == l.align.abi.pow2,
                l.size.raw < s && pow2(q) <= s
            ))
        && forall(|l: LayoutData<FieldIdx, VariantIdx>|
            result != Ok(l) || l.size.raw < super::obj_bound(Cx::dl(self)))
        && forall(|e: LayoutCalculatorError<<F as Model>::Ty>|
            result != Err(e)
            || e == LayoutCalculatorError::SizeOverflow
            || exists(|f: <F as Model>::Ty| e == LayoutCalculatorError::UnexpectedUnsized(f)))
        && implies(
            exists(|f: <F as Model>::Ty|
                result == Err(LayoutCalculatorError::UnexpectedUnsized(f))),
            Self::unsized_misplaced::<FieldIdx, VariantIdx, F>(fields, kind)
        )
        && implies(
            Self::unsized_misplaced::<FieldIdx, VariantIdx, F>(fields, kind),
            exists(|f: <F as Model>::Ty| result == Err(LayoutCalculatorError::UnexpectedUnsized(f)))
            || result == Err(LayoutCalculatorError::SizeOverflow)
        )
        && implies(
            Self::fits_in_any_order::<FieldIdx, VariantIdx, F>(self, fields, repr, kind),
            result != Err(LayoutCalculatorError::SizeOverflow)
        )
        && forall(|l: LayoutData<FieldIdx, VariantIdx>|
            result != Ok(l)
            || (implies(
                    matches!(niche_bias, NicheBias::Start) && l.largest_niche != None,
                    Self::some_field_niche::<FieldIdx, VariantIdx, F>(fields)
                )
                && implies(
                    matches!(niche_bias, NicheBias::End)
                    && Self::some_field_niche::<FieldIdx, VariantIdx, F>(fields),
                    l.largest_niche != None
                )))
        && forall(|l: LayoutData<FieldIdx, VariantIdx>, n: Niche, s: Size|
            implies(
                result == Ok(l) && l.largest_niche == Some(n),
                Niche::wf_in(n, Cx::dl(self))
                && implies(
                    Primitive::size_in(n.value, Cx::dl(self), s),
                    n.offset.raw + s.raw <= l.size.raw
                )
            ))
        && forall(|l: LayoutData<FieldIdx, VariantIdx>|
            result != Ok(l)
            || matches!(kind, StructKind::MaybeUnsized)
            || (l.size.raw
                == Self::unbiased_size::<FieldIdx, VariantIdx, F>(
                    fields,
                    repr,
                    kind,
                    Cx::dl(self)
                )))
    }

    /// `univariant_biased_post` from its ten conjuncts, for the returns of
    /// `univariant_biased_place`, where the solver does not fold the conjuncts it proves.
    #[lemma]
    #[requires(forall(|l: LayoutData<FieldIdx, VariantIdx>|
        *res != Ok(l) || FieldsShape::<FieldIdx>::arbitrary_of(l.fields, (*fields).len())))]
    #[requires(forall(|l: LayoutData<FieldIdx, VariantIdx>, s: USize, q: USize|
        (*res == Ok(l)
            && Self::weighs::<FieldIdx, VariantIdx, F>(fields, repr, kind, Cx::dl(*me), s)
            && q == l.align.abi.pow2)
        ==> (l.size.raw < s && pow2(q) <= s)))]
    #[requires(forall(|l: LayoutData<FieldIdx, VariantIdx>|
        *res != Ok(l) || l.size.raw < super::obj_bound(Cx::dl(*me))))]
    #[requires(forall(|e: LayoutCalculatorError<<F as Model>::Ty>|
        *res != Err(e)
        || e == LayoutCalculatorError::SizeOverflow
        || exists(|f: <F as Model>::Ty| e == LayoutCalculatorError::UnexpectedUnsized(f))))]
    #[requires(
        exists(|f: <F as Model>::Ty| *res == Err(LayoutCalculatorError::UnexpectedUnsized(f)))
        ==> Self::unsized_misplaced::<FieldIdx, VariantIdx, F>(fields, kind)
    )]
    #[requires(
        Self::unsized_misplaced::<FieldIdx, VariantIdx, F>(fields, kind)
        ==> (exists(|f: <F as Model>::Ty| *res == Err(LayoutCalculatorError::UnexpectedUnsized(f)))
            || *res == Err(LayoutCalculatorError::SizeOverflow))
    )]
    #[requires(
        Self::fits_in_any_order::<FieldIdx, VariantIdx, F>(*me, fields, repr, kind)
        ==> *res != Err(LayoutCalculatorError::SizeOverflow)
    )]
    #[requires(forall(|l: LayoutData<FieldIdx, VariantIdx>|
        *res != Ok(l)
        || ((matches!(niche_bias, NicheBias::Start) && l.largest_niche != None
            ==> Self::some_field_niche::<FieldIdx, VariantIdx, F>(fields))
            && ((matches!(niche_bias, NicheBias::End)
                && Self::some_field_niche::<FieldIdx, VariantIdx, F>(fields))
                ==> l.largest_niche != None))))]
    #[requires(forall(|l: LayoutData<FieldIdx, VariantIdx>, n: Niche, s: Size|
        *res == Ok(l) && l.largest_niche == Some(n)
        ==> (Niche::wf_in(n, Cx::dl(*me))
            && (Primitive::size_in(n.value, Cx::dl(*me), s)
                ==> n.offset.raw + s.raw <= l.size.raw))))]
    #[requires(forall(|l: LayoutData<FieldIdx, VariantIdx>|
        *res != Ok(l)
        || matches!(kind, StructKind::MaybeUnsized)
        || (l.size.raw
            == Self::unbiased_size::<FieldIdx, VariantIdx, F>(fields, repr, kind, Cx::dl(*me)))))]
    #[ensures(
        Self::univariant_biased_post::<FieldIdx, VariantIdx, F>(
            *me,
            fields,
            repr,
            kind,
            niche_bias,
            *res
        )
    )]
    #[thrust::reveal(LayoutCalculator::univariant_biased_post)]
    fn univariant_biased_post_of_conjuncts<
        'a,
        FieldIdx: Idx + Model<Ty: PartialEq>,
        VariantIdx: Idx + Model<Ty: PartialEq>,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Debug + Copy + Weighted<Ty: PartialEq>,
    >(
        me: &Self,
        fields: &IndexSlice<FieldIdx, F>,
        repr: &ReprOptions,
        kind: StructKind,
        niche_bias: NicheBias,
        res: &LayoutCalculatorResult<FieldIdx, VariantIdx, F>,
    ) where
        Cx: Model<Ty: PartialEq>,
    {
    }

    #[requires(Self::layout_pre::<FieldIdx, VariantIdx, F>(*self, fields, kind))]
    #[requires(Self::prefix_fits(repr, kind))]
    #[requires(Self::deref_functional::<FieldIdx, VariantIdx, F>())]
    #[ensures(
        Self::univariant_biased_post::<FieldIdx, VariantIdx, F>(
            *self,
            fields,
            repr,
            kind,
            niche_bias,
            result
        )
    )]
    #[thrust::reveal(
        LayoutCalculator::layout_pre,
        LayoutCalculator::fits_in_any_order,
        LayoutCalculator::weighs,
        LayoutCalculator::unsized_misplaced,
        LayoutCalculator::some_field_niche,
        super::Primitive::size_in,
        super::FieldsShape::arbitrary_of
    )]
    #[thrust::split_goals]
    fn univariant_biased<
        'a,
        FieldIdx: Idx + Model<Ty: PartialEq>,
        VariantIdx: Idx + Model<Ty: PartialEq>,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Debug + Copy + Weighted<Ty: PartialEq>,
    >(
        &self,
        fields: &IndexSlice<FieldIdx, F>,
        repr: &ReprOptions,
        kind: StructKind,
        niche_bias: NicheBias,
    ) -> LayoutCalculatorResult<FieldIdx, VariantIdx, F>
    where
        Cx: Model<Ty: PartialEq>,
    {
        let dl = self.cx.data_layout();
        let pack = repr.pack;
        // Rewrite (rewrites.md R8): `collect_index_vec` for `collect`.
        let mut in_memory_order: IndexVec<u32, FieldIdx> = collect_index_vec(fields.indices());
        thrust_macros::proof_assert!(
            in_memory_order.len() == (*fields).len()
            && forall(|j: USize|
                0 <= j && j < (*fields).len()
                ==> <FieldIdx as Idx>::index_logic(in_memory_order[j]) == j)
        );
        let optimize_field_order = !repr.inhibit_struct_field_reordering();
        let end = if let StructKind::MaybeUnsized = kind { fields.len() - 1 } else { fields.len() };
        let optimizing = &mut in_memory_order.raw[..end];
        let fields_excluding_tail = &fields.raw[..end];
        // unsizable tail fields are excluded so that we use the same seed for the sized and unsized layouts.
        let field_seed = fields_excluding_tail
            .iter()
            .fold(Hash64::ZERO, |acc, f| acc.wrapping_add(f.randomization_seed));

        if optimize_field_order && fields.len() > 1 {
            if repr.can_randomize_type_layout() && cfg!(feature = "randomize") {
                #[cfg(feature = "randomize")]
                {
                    let mut rng = rand_xoshiro::Xoshiro128StarStar::seed_from_u64(
                        field_seed.wrapping_add(repr.field_shuffle_seed).as_u64(),
                    );

                    optimizing.shuffle(&mut rng);
                }
            } else {
                // Rewrite (rewrites.md R8): `Map::new(it, f)` for `it.map(f)`.
                let max_field_align = Map::new(fields_excluding_tail.iter(), thrust_macros::closure!(
                    requires(true),
                    ensures(true),
                    |f: &F| -> u64 { f.align.bytes() },
                ))
                .max()
                .unwrap_or(1);
                // Rewrite (rewrites.md R8): `Map::new` of the niche's `available`, 0 without one,
                // for `filter_map` of the niche and `map` of `available`: the two maxima agree,
                // as `available` is never negative.
                // `Map::new`'s `requires` is proved here, in a block contract: `requires` states the
                // facts the proof reads (the layout's precondition, the iterator's membership in `fields`, the
                // closure's `requires` from `fields_ok`), `fields_ok_of_layout_pre` gives `fields_ok`, and
                // `Map::preservation_inv_of_stable_closure` gives `preservation_inv` from the closure's `requires`
                // at the items produced; `ensures` is `Map::new`'s `requires`, the goal of each part.
                let field_iter = fields_excluding_tail.iter();
                let niche_available = thrust_macros::closure!(
                    captures(dl: &&&TargetDataLayout),
                    requires(forall(|d: &&LayoutData<FieldIdx, VariantIdx>, n: Niche|
                        thrust_macros::post!(<F as Deref>::deref(f), d) && (**d).largest_niche == Some(n) ==> Niche::wf_in(n, ***dl))),
                    ensures(true),
                    |f: &F| -> u128 {
                        f.largest_niche.map_or(0, thrust_macros::closure!(
                            captures(dl: &&&TargetDataLayout),
                            requires(Niche::wf_in(n, ***dl)),
                            ensures(true),
                            |n: Niche| -> u128 { n.available(dl) },
                        ))
                    },
                );
                // the block only reads `field_iter`, which the code after it moves
                let field_iter_ref = &field_iter;
                thrust_macros::block_contract!(
                    <P: FnMut(&F) -> u128>
                    |self: &LayoutCalculator<Cx>, fields: &IndexSlice<FieldIdx, F>, kind: StructKind, dl: &TargetDataLayout,
                     field_iter_ref: &Iter<'_, F>, niche_available: P| -> ()
                    requires(
                        Self::layout_pre::<FieldIdx, VariantIdx, F>(*self, fields, kind)
                        && *dl == Cx::dl(*self)
                        && <Iter<'_, F> as crate::IteratorSpec>::inv(*field_iter_ref)
                        && forall(|
                            s: Seq<<&F as Model>::Ty>,
                            e: <&F as Model>::Ty,
                            i: <Iter<'_, F> as Model>::Ty
                        |
                            <Iter<'_, F> as crate::IteratorSpec>::produces(
                                *field_iter_ref,
                                s.push(e),
                                i
                            )
                            ==> exists(|j: USize|
                                0 <= j && j < (*fields).len() && e == (&(*fields)[j])))
                        && forall(|e: <&F as Model>::Ty|
                            !forall(|d: &&LayoutData<FieldIdx, VariantIdx>, n: Niche|
                                (thrust_macros::post!(<F as Deref>::deref(e), d)
                                    && (**d).largest_niche == Some(n))
                                ==> Niche::wf_in(n, *dl))
                            || thrust_macros::pre!(niche_available(e)))
                    ),
                    ensures(
                        <Iter<'_, F> as crate::IteratorSpec>::inv(*field_iter_ref)
                        && Map::<Iter<'_, F>, P>::reinitialize()
                        && Map::<Iter<'_, F>, P>::preservation_inv(*field_iter_ref, niche_available)
                        && Map::<Iter<'_, F>, P>::next_precondition(
                            *field_iter_ref,
                            niche_available
                        )
                    ),
                    {
                        Self::fields_ok_of_layout_pre::<FieldIdx, VariantIdx, F>(self, fields, kind, dl);
                        thrust_macros::use_lemma!(Map::preservation_inv_of_stable_closure(field_iter_ref, &niche_available));
                        // Toward `next_precondition`, the first produced element is a
                        // field, and its niche is well formed.
                        thrust_macros::proof_assert!(|field_iter_ref: &Iter<'_, F>, fields: &IndexSlice<FieldIdx, F>|
                            forall(|e: <&F as Model>::Ty, i: <Iter<'_, F> as Model>::Ty|
                                <Iter<'_, F> as crate::IteratorSpec>::produces(*field_iter_ref, Seq::singleton(e), i) ==> exists(|j: USize| 0 <= j && j < (*fields).len() && e == (&(*fields)[j]))));
                        thrust_macros::proof_assert!(|field_iter_ref: &Iter<'_, F>, dl: &TargetDataLayout|
                            forall(|e: <&F as Model>::Ty, i: <Iter<'_, F> as Model>::Ty|
                                <Iter<'_, F> as crate::IteratorSpec>::produces(*field_iter_ref, Seq::singleton(e), i) ==> forall(|d: &&LayoutData<FieldIdx, VariantIdx>, n: Niche|
                                        thrust_macros::post!(<F as Deref>::deref(e), d) && (**d).largest_niche == Some(n) ==> Niche::wf_in(n, *dl))));
                    }
                );
                let largest_niche_size = Map::new(field_iter, niche_available).max().unwrap_or(0);
                #[cfg(thrust_univariant_biased_reach = "largest_niche")]
                thrust_macros::proof_assert!(|kind: StructKind| false);

                // Rewrite (rewrites.md R20): the data layout as a parameter instead of a capture.
                let alignment_group_key = thrust_macros::closure!(
                    requires(forall(|d: &&LayoutData<FieldIdx, VariantIdx>, n: Niche|
                        thrust_macros::post!(<F as Deref>::deref(layout), d) && (**d).largest_niche == Some(n) ==> Niche::wf_in(n, *dl))),
                    |layout: &F, dl: &TargetDataLayout| {
                        if let Some(pack) = pack {
                            layout.align.abi.min(pack).bytes()
                        } else {
                            let align = layout.align.bytes();
                            let size = layout.size.bytes();
                            let niche_size = layout.largest_niche.map(thrust_macros::closure!(
                                captures(dl: &&TargetDataLayout),
                                requires(Niche::wf_in(n, **dl)),
                                ensures(true),
                                |n: Niche| -> u128 { n.available(dl) },
                            )).unwrap_or(0);
                            #[cfg(thrust_univariant_biased_reach = "map")]
                            thrust_macros::proof_assert!(|layout: &F| false);

                            let size_as_align = align.max(size).trailing_zeros();
                            let size_as_align = if largest_niche_size > 0 {
                                match niche_bias {
                                    NicheBias::Start => {
                                        max_field_align.trailing_zeros().min(size_as_align)
                                    }

                                    NicheBias::End if niche_size == largest_niche_size => {
                                        align.trailing_zeros()
                                    }
                                    NicheBias::End => size_as_align,
                                }
                            } else {
                                size_as_align
                            };
                            size_as_align as u64
                        }
                    },
                );

                match kind {
                    StructKind::AlwaysSized | StructKind::MaybeUnsized => {
                        let sort_key = thrust_macros::closure!(
                            captures(fields: &&IndexSlice<FieldIdx, F>, dl: &&&TargetDataLayout),
                            requires(LayoutCalculator::<Cx>::deref_functional::<FieldIdx, VariantIdx, F>()),
                            requires(forall(|i: USize| <FieldIdx as Idx>::index_is(x, i) ==> i < (**fields).len())),
                            requires(forall(|i: USize, d: &&LayoutData<FieldIdx, VariantIdx>, n: Niche|
                                <FieldIdx as Idx>::index_is(x, i)
                                    && thrust_macros::post!(<F as Deref>::deref(&(**fields)[i]), d)
                                    && (**d).largest_niche == Some(n) ==> Niche::wf_in(n, ***dl))),
                            requires(forall(|i: USize, d: &&LayoutData<FieldIdx, VariantIdx>, n: Niche, s: Size|
                                <FieldIdx as Idx>::index_is(x, i)
                                    && thrust_macros::post!(<F as Deref>::deref(&(**fields)[i]), d)
                                    && (**d).largest_niche == Some(n)
                                    && Primitive::size_in(n.value, ***dl, s) ==> n.offset.raw + s.raw <= (**d).size.raw)),
                            |&x: &FieldIdx| {
                                let f = &fields[x];
                                let field_size = f.size.bytes();
                                // The three `map_or` calls' preconditions, stated as `proof_assert!`s before each call.
                                let niche = f.largest_niche;
                                let size_of_niche = thrust_macros::closure!(
                                    captures(dl: &&&TargetDataLayout),
                                    requires(Niche::wf_in(n, ***dl)),
                                    ensures(true),
                                    |n: Niche| -> u128 { n.available(dl) },
                                );
                                thrust_macros::proof_assert!(|niche: Option<Niche>, size_of_niche: _|
                                    niche == None || exists(|i: <Niche as Model>::Ty| niche == Some(i) && thrust_macros::pre!(size_of_niche(i))));
                                let niche_size = niche.map_or(0, size_of_niche);
                                let niche_size_key = match niche_bias {
                                    NicheBias::Start => !niche_size,

                                    NicheBias::End => niche_size,
                                };
                                let inner_niche_offset_key = match niche_bias {
                                    NicheBias::Start => {
                                        let niche = f.largest_niche;
                                        let offset_of_niche = thrust_macros::closure!(
                                            requires(true),
                                            ensures(true),
                                            |n: Niche| -> u64 { n.offset.bytes() },
                                        );
                                        thrust_macros::proof_assert!(|niche: Option<Niche>, offset_of_niche: _|
                                            niche == None || exists(|i: <Niche as Model>::Ty| niche == Some(i) && thrust_macros::pre!(offset_of_niche(i))));
                                        niche.map_or(0, offset_of_niche)
                                    }
                                    NicheBias::End => {
                                        let niche = f.largest_niche;
                                        let end_offset_of_niche = thrust_macros::closure!(
                                        captures(field_size: &u64, dl: &&&TargetDataLayout),
                                        requires(Niche::wf_in(n, ***dl)),
                                        requires(forall(|s: Size| Primitive::size_in(n.value, ***dl, s) ==> n.offset.raw + s.raw <= *field_size)),
                                        ensures(true),
                                        |n: Niche| -> u64 {
                                            // Rewrite: the niche's value size bound to a local
                                            // so that a `proof_assert!` states that the two
                                            // subtractions do not underflow, as the niche lies
                                            // within its field (`requires` above, with
                                            // `Primitive::size`'s `ensures`); the solver does not
                                            // answer them as one goal.
                                            let value_size = n.value.size(dl).bytes();
                                            thrust_macros::proof_assert!(|field_size: u64, value_size: u64| value_size <= field_size);
                                            thrust_macros::proof_assert!(|n: Niche, field_size: u64, value_size: u64| n.offset.raw <= field_size - value_size);
                                            !(field_size - value_size - n.offset.bytes())
                                        },
                                        );
                                        thrust_macros::proof_assert!(|niche: Option<Niche>, end_offset_of_niche: _|
                                            niche == None || exists(|i: <Niche as Model>::Ty| niche == Some(i) && thrust_macros::pre!(end_offset_of_niche(i))));
                                        niche.map_or(0, end_offset_of_niche)
                                    }
                                };

                                // The `proof_assert!` below states `alignment_group_key`'s
                                // `requires` at this call over the capture `dl` (captured as `*dl`,
                                // so named at `TargetDataLayout`): `f` is the field at `x`, whose
                                // niche is well formed by this closure's `requires`.
                                thrust_macros::proof_assert!(|f: &F, dl: TargetDataLayout|
                                    forall(|d: &&LayoutData<FieldIdx, VariantIdx>, n: Niche|
                                        thrust_macros::post!(<F as Deref>::deref(f), d) && (**d).largest_niche == Some(n) ==> Niche::wf_in(n, dl)));
                                #[cfg(thrust_univariant_biased_reach = "alignment_group_key")]
                                thrust_macros::proof_assert!(|x: FieldIdx| false);
                                (
                                    cmp::Reverse(alignment_group_key(f, dl)),
                                    niche_size_key,
                                    inner_niche_offset_key,
                                )
                            },
                        );
                        // The solver can derive these; without them univariant_biased's goal at 1382 gets
                        // no answer.
                        Self::fields_ok_of_layout_pre::<FieldIdx, VariantIdx, F>(self, fields, kind, dl);
                        thrust_macros::proof_assert!(|dl: &TargetDataLayout|
                            forall(|i: usize, d: &&LayoutData<FieldIdx, VariantIdx>, n: Niche|
                                (0 <= i && i < (*fields).len()
                                    && thrust_macros::post!(<F as Deref>::deref(&(*fields)[i]), d)
                                    && (**d).largest_niche == Some(n))
                                ==> Niche::wf_in(n, *dl)));
                        thrust_macros::proof_assert!(|
                            fields: &IndexSlice<FieldIdx, F>,
                            dl: &TargetDataLayout
                        |
                            forall(|
                                i: usize,
                                d: &&LayoutData<FieldIdx, VariantIdx>,
                                n: Niche,
                                s: Size
                            |
                                (0 <= i && i < (*fields).len()
                                    && thrust_macros::post!(<F as Deref>::deref(&(*fields)[i]), d)
                                    && (**d).largest_niche == Some(n)
                                    && Primitive::size_in(n.value, *dl, s))
                                ==> n.offset.raw + s.raw <= (**d).size.raw));
                        thrust_macros::proof_assert!(|optimizing: &mut [FieldIdx], sort_key: _|
                            forall(|c: Closure<_>, i: Int|
                                (thrust_macros::hist_inv!(sort_key, c)
                                    && 0 <= i && i < (*optimizing).len())
                                ==> thrust_macros::pre!(c(&(*optimizing)[i]))));
                        optimizing.sort_by_key(sort_key);
                    }

                    StructKind::Prefixed(..) => {
                        optimizing.sort_by_key(thrust_macros::closure!(
                            captures(fields: &mut &IndexSlice<FieldIdx, F>, dl: &mut &&TargetDataLayout),
                            requires(forall(|i: USize| <FieldIdx as Idx>::index_is(x, i) ==> i < (**fields).len())),
                            requires(forall(|i: USize, d: &&LayoutData<FieldIdx, VariantIdx>, n: Niche|
                                <FieldIdx as Idx>::index_is(x, i)
                                    && thrust_macros::post!(<F as Deref>::deref(&(**fields)[i]), d)
                                    && (**d).largest_niche == Some(n) ==> Niche::wf_in(n, ***dl))),
                            |&x: &FieldIdx| {
                                let f = &fields[x];
                                let niche_size = f.largest_niche.map_or(0, thrust_macros::closure!(
                                    captures(dl: &&&TargetDataLayout),
                                    requires(Niche::wf_in(n, ***dl)),
                                    ensures(true),
                                    |n: Niche| -> u128 { n.available(dl) },
                                ));
                                (alignment_group_key(f, dl), niche_size)
                            },
                        ));
                    }
                }
            }
        }

        // The memory order is a permutation of the fields that keeps a `MaybeUnsized` tail last:
        // the sort permutes the first `end` entries of the identity order and keeps the rest, so
        // the indices stay distinct and below `n`, and every field occurs by the pigeonhole
        // principle (`lemmas::every_index_occurs`).
        thrust_macros::proof_assert!(
            in_memory_order.len() == (*fields).len()
            && forall(|j: USize|
                0 <= j && j < (*fields).len()
                ==> <FieldIdx as Idx>::index_logic(in_memory_order[j]) < (*fields).len())
            && (!matches!(kind, StructKind::MaybeUnsized)
                || (<FieldIdx as Idx>::index_logic(in_memory_order[(*fields).len() - 1])
                    == (*fields).len() - 1))
        );
        thrust_macros::proof_assert!(
            distinct::<IndexVec<u32, FieldIdx>>(in_memory_order, (*fields).len())
        );
        let order = thrust_macros::ghost!(|| -> IndexVec<u32, FieldIdx> { in_memory_order });
        thrust_macros::use_lemma!(lemmas::every_index_occurs(order, fields.len(), fields.len()));

        // `univariant_biased_place`'s `requires` `order_ok` is the conjunction of the facts asserted
        // above and of `every_index_occurs`' `ensures`.
        // Rewrite (rewrites.md R24): the field placement and the layout's construction in
        // `univariant_biased_place`, whose contract is this function's with the order's facts.
        self.univariant_biased_place::<FieldIdx, VariantIdx, F>(fields, repr, kind, niche_bias, in_memory_order, field_seed)
    }

    /// `univariant_biased` from the field placement on: the code after the field order is
    /// chosen, moved here (rewrite, rewrites.md R24) so that `univariant_biased` reaches its
    /// return by one path and its postcondition is this function's, at the same arguments.
    #[requires(Self::layout_pre::<FieldIdx, VariantIdx, F>(*self, fields, kind))]
    #[requires(Self::prefix_fits(repr, kind))]
    #[requires(Self::deref_functional::<FieldIdx, VariantIdx, F>())]
    #[requires(Self::order_ok::<FieldIdx>(in_memory_order, (*fields).len(), kind))]
    #[requires(
        Self::order_size_unbiased::<FieldIdx, VariantIdx, F>(
            fields,
            repr,
            kind,
            Cx::dl(*self),
            in_memory_order
        )
    )]
    #[ensures(
        Self::univariant_biased_post::<FieldIdx, VariantIdx, F>(
            *self,
            fields,
            repr,
            kind,
            niche_bias,
            result
        )
    )]
    #[thrust::reveal(
        LayoutCalculator::univariant_biased_post,
        LayoutCalculator::layout_pre,
        LayoutCalculator::fits_in_any_order,
        LayoutCalculator::weighs,
        LayoutCalculator::unsized_misplaced,
        LayoutCalculator::some_field_niche,
        super::Primitive::size_in,
        super::FieldsShape::arbitrary_of
    )]
    fn univariant_biased_place<
        'a,
        FieldIdx: Idx + Model<Ty: PartialEq>,
        VariantIdx: Idx + Model<Ty: PartialEq>,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Debug + Copy + Weighted<Ty: PartialEq>,
    >(
        &self,
        fields: &IndexSlice<FieldIdx, F>,
        repr: &ReprOptions,
        kind: StructKind,
        niche_bias: NicheBias,
        in_memory_order: IndexVec<u32, FieldIdx>,
        field_seed: Hash64,
    ) -> LayoutCalculatorResult<FieldIdx, VariantIdx, F>
    where
        Cx: Model<Ty: PartialEq>,
    {
        let dl = self.cx.data_layout();
        let pack = repr.pack;
        let mut align = if pack.is_some() {
            dl.i8_align
        } else {
            dl.aggregate_align
        };
        let mut max_repr_align = repr.align;
        let mut offsets = IndexVec::from_elem(Size::ZERO, fields);
        let mut offset = Size::ZERO;
        let mut largest_niche = None;
        let mut largest_niche_available = 0;
        // The proof steps of this body state the bounds from the prefix, the `repr` alignment and
        // `place_fields`' growth to `weighs`, and the postcondition at each return. The solver does
        // not carry these facts across the joins and the call of `place_fields` to the
        // postcondition within 300 s without them.
        if let StructKind::Prefixed(prefix_size, prefix_align) = kind {
            // `pack` lowers the prefix's alignment to one of no greater `pow2`.
            thrust_macros::use_lemma!(pack_lowers(prefix_align, pack));
            let prefix_align = if let Some(pack) = pack {
                prefix_align.min(pack)
            } else {
                prefix_align
            };
            align = align.max(prefix_align);
            offset = prefix_size.align_to(prefix_align);
            // The first field starts below the prefix's size plus `2^` its alignment.
            thrust_macros::use_lemma!(aligned_within(prefix_size, prefix_align, offset));
            // The start bound, in the prefixed case.
            thrust_macros::proof_assert!(|
                offset: Size,
                align: Align,
                dl: &TargetDataLayout,
                kind: StructKind
            |
                forall(|ps: Size, pa: Align, q: USize, qp: USize, q1: USize, q2: USize|
                    (kind == StructKind::Prefixed(ps, pa)
                        && q == align.pow2
                        && qp == pa.pow2
                        && q1 == (*dl).aggregate_align.pow2
                        && q2 == (*dl).i8_align.pow2)
                    ==> offset.raw + pow2(q) <= ps.raw + pow2(qp) * 2 + pow2(q1) + pow2(q2)));
        }
        // The offset and the alignment before the fields are placed.
        let offset0 = thrust_macros::ghost!(|offset: Size| -> Size { offset });
        let align0 = thrust_macros::ghost!(|align: Align| -> Align { align });
        // They are `fields_start` and `start_align`, which `unbiased_size` reads.
        thrust_macros::proof_assert!(|
            offset0: Ghost<Size>,
            align0: Ghost<Align>,
            kind: StructKind,
            pack: Option<Align>,
            dl: &TargetDataLayout
        |
            offset0.raw == Self::fields_start(kind, pack)
            && align0 == Self::start_align(kind, pack, *dl));
        // The start bound: the offset plus `2^` the alignment before the fields is at
        // most the prefix's part of `weighs` plus `2^` the aggregate and the `i8` alignments.
        thrust_macros::proof_assert!(|offset0: Ghost<Size>, align0: Ghost<Align>, dl: &TargetDataLayout, kind: StructKind|
            forall(|q: USize, q1: USize, q2: USize|
                q == align0.pow2 && q1 == (*dl).aggregate_align.pow2 && q2 == (*dl).i8_align.pow2 ==> match kind {
                    StructKind::Prefixed(ps, pa) => forall(|qp: USize| qp != pa.pow2
                        || offset0.raw + pow2(q) <= pow2(qp) * 2 + ps.raw + pow2(q1) + pow2(q2)),
                    _ => offset0.raw + pow2(q) <= pow2(q1) + pow2(q2),
                }));
        // The univariant_biased_place root checks this body; the univariant_biased root takes it on
        // its contract.
        // Rewrite (rewrites.md R19): the field loop as `place_fields`.
        Self::fields_ok_of_layout_pre::<FieldIdx, VariantIdx, F>(self, fields, kind, dl);
        // The proof steps below name `self` as `me`.
        let me = self;
        // When the fields fit in any order, `place_fields`' premise for never
        // failing with `SizeOverflow` holds at the offset and the alignment before the fields.
        thrust_macros::proof_assert!(|
            me: &LayoutCalculator<Cx>,
            fields: &IndexSlice<FieldIdx, F>,
            repr: &ReprOptions,
            kind: StructKind,
            dl: &TargetDataLayout,
            offset0: Ghost<Size>,
            align0: Ghost<Align>
        |
            !Self::fits_in_any_order::<FieldIdx, VariantIdx, F>(*me, fields, repr, kind)
            || forall(|ts: Seq<Int>, q0: USize|
                !(Self::weights_are::<FieldIdx, VariantIdx, F>(fields, ts) && q0 == align0.pow2)
                || (offset0.raw + pow2(q0) + weight_first(ts, (*fields).len())
                    <= super::obj_bound(*dl))));
        // `match` in place of rustc's `?`, for the step at the `Err` return.
        let unsized_field = match Self::place_fields::<FieldIdx, VariantIdx, F>(
            fields,
            &in_memory_order,
            kind,
            pack,
            &niche_bias,
            dl,
            &mut offsets,
            &mut offset,
            &mut align,
            &mut max_repr_align,
            &mut largest_niche,
            &mut largest_niche_available,
        ) {
            Ok(unsized_field) => unsized_field,
            Err(e) => {
                // The postcondition at this return, before the join of the returns.
                let result: LayoutCalculatorResult<FieldIdx, VariantIdx, F> = Err(e);
                // The postcondition from its conjuncts, in a lemma.
                thrust_macros::use_lemma!(
                    Self::univariant_biased_post_of_conjuncts::<FieldIdx, VariantIdx, F>(
                        me,
                        fields,
                        repr,
                        kind,
                        niche_bias,
                        &result
                    )
                );
                return result;
            }
        };

        // `place_fields`' growth bound at the offset and the alignment it leaves.
        thrust_macros::proof_assert!(|
            offset: Size,
            align: Align,
            offset0: Ghost<Size>,
            align0: Ghost<Align>,
            fields: &IndexSlice<FieldIdx, F>
        |
            forall(|ts: Seq<Int>, q: USize, q0: USize|
                !(Self::weights_are::<FieldIdx, VariantIdx, F>(fields, ts)
                    && q == align.pow2
                    && q0 == align0.pow2)
                || (offset.raw + pow2(q)
                    <= offset0.raw + pow2(q0) + weight_first(ts, (*fields).len()))));
        let unadjusted_abi_align = align;
        if let Some(repr_align) = repr.align {
            align = align.max(repr_align);
        }

        let align = align;
        // The `repr` alignment adds at most the `repr` part of `weighs`.
        thrust_macros::proof_assert!(|align: Align, unadjusted_abi_align: Align, repr: &ReprOptions|
            forall(|q: USize, qu: USize|
                q == align.pow2 && qu == unadjusted_abi_align.pow2 ==> match (*repr).align {
                    Some(ra) => forall(|qr: USize| qr != ra.pow2 || pow2(q) <= pow2(qu) + pow2(qr)),
                    None => pow2(q) <= pow2(qu),
                }));
        // `place_fields`' growth bound with the fields' weight `weight_total`.
        thrust_macros::proof_assert!(|
            offset: Size,
            unadjusted_abi_align: Align,
            offset0: Ghost<Size>,
            align0: Ghost<Align>,
            fields: &IndexSlice<FieldIdx, F>
        |
            forall(|q: USize, q0: USize|
                q == unadjusted_abi_align.pow2 && q0 == align0.pow2
                ==> (offset.raw + pow2(q)
                    <= offset0.raw + pow2(q0) + weight_total::<FieldIdx, F>(fields))));

        debug!("univariant min_size: {:?}", offset);
        let min_size = offset;
        let size = min_size.align_to(align);
        // The memory order the size and the layout are built from.
        let order_ghost = thrust_macros::ghost!(|
            in_memory_order: IndexVec<u32, FieldIdx>
        | -> IndexVec<u32, FieldIdx> { in_memory_order });
        // The size is `unbiased_size`, the postcondition's tenth conjunct.
        thrust_macros::use_lemma!(
            Self::size_unbiased_of_placed::<FieldIdx, VariantIdx, F>(
                fields,
                repr,
                kind,
                dl,
                order_ghost,
                fields.len(),
                pack,
                offset0,
                align0,
                min_size,
                unadjusted_abi_align,
                align,
                size
            )
        );

        // `align_to` keeps the size at or above the placed fields' end and below it plus `2^align`.
        thrust_macros::use_lemma!(aligned_within(min_size, align, size));
        // The step from `weighs`' body, per case of the prefix and the `repr`
        // alignment, to `weighs`, in a lemma.
        thrust_macros::use_lemma!(
            Self::weighs_bound_of_unfolded::<FieldIdx, VariantIdx, F>(
                fields,
                repr,
                kind,
                dl,
                size,
                align
            )
        );
        // The postcondition's `weighs` conjunct at the layout `data_layout` returns.
        thrust_macros::proof_assert!(|
            size: Size,
            align: Align,
            dl: &TargetDataLayout,
            fields: &IndexSlice<FieldIdx, F>,
            repr: &ReprOptions,
            kind: StructKind
        |
            forall(|s: USize, q: USize|
                !(Self::weighs::<FieldIdx, VariantIdx, F>(fields, repr, kind, *dl, s)
                    && q == align.pow2)
                || (size.raw < s && pow2(q) <= s)));
        if size.bytes() >= dl.obj_size_bound() {
            // The postcondition at this return, before the join of the returns.
            let result: LayoutCalculatorResult<FieldIdx, VariantIdx, F> = Err(LayoutCalculatorError::SizeOverflow);
            // The postcondition from its conjuncts, in a lemma.
            thrust_macros::use_lemma!(
                Self::univariant_biased_post_of_conjuncts::<FieldIdx, VariantIdx, F>(
                    me,
                    fields,
                    repr,
                    kind,
                    niche_bias,
                    &result
                )
            );
            return result;
        }
        // The size is below the object size bound of the layout `data_layout` returns.
        thrust_macros::proof_assert!(|size: Size, dl: &TargetDataLayout|
            size.raw < super::obj_bound(*dl));
        // `place_fields`' `niche_ends_by` at the fields' end, unfolded.
        thrust_macros::use_lemma!(niche_ends_by_unfold(&largest_niche, dl, min_size));
        // The postcondition's niche conjunct at the layout `data_layout` returns.
        thrust_macros::proof_assert!(|
            largest_niche: Option<Niche>,
            dl: &TargetDataLayout,
            size: Size
        |
            forall(|n: Niche, s: Size|
                largest_niche == Some(n)
                ==> (Niche::wf_in(n, *dl)
                    && (Primitive::size_in(n.value, *dl, s)
                        ==> n.offset.raw + s.raw <= size.raw))));
        // Rewrite (rewrites.md R24): the layout from the placed fields in
        // `univariant_biased_finish`, whose `ensures` give the fields the postcondition reads.
        // The offsets and the memory order the layout is built from.
        let offsets_ghost = thrust_macros::ghost!(|
            offsets: IndexVec<FieldIdx, Size>
        | -> IndexVec<FieldIdx, Size> { offsets });
        thrust_macros::use_lemma!(
            Self::arbitrary_of_of_order_ok::<FieldIdx>(
                offsets_ghost,
                order_ghost,
                fields.len(),
                kind
            )
        );
        let result: LayoutCalculatorResult<FieldIdx, VariantIdx, F> = Ok(self.univariant_biased_finish::<FieldIdx, VariantIdx, F>(
            fields, repr, kind, offsets, in_memory_order, largest_niche, align, size, max_repr_align,
            unadjusted_abi_align, unsized_field.is_none(), field_seed,
        ));
        // The postcondition at the `Ok` return, before the join of the returns,
        // from its conjuncts, in a lemma.
        thrust_macros::use_lemma!(
            Self::univariant_biased_post_of_conjuncts::<FieldIdx, VariantIdx, F>(
                me,
                fields,
                repr,
                kind,
                niche_bias,
                &result
            )
        );
        result
    }

    /// `univariant_biased_place`'s layout from the placed fields: the code after the size check,
    /// moved here (rewrite, rewrites.md R24), checked, with the four fields
    /// `univariant_biased_post` reads in its `ensures`. Its `requires` on `offsets`' length is
    /// established in `univariant_biased_place`'s body (`IndexVec::from_elem` over `fields`, kept by
    /// `place_fields`' `ensures`), which the univariant_biased_place root checks.
    #[requires(Self::layout_pre::<FieldIdx, VariantIdx, F>(*self, fields, kind))]
    #[requires(offsets.len() == (*fields).len())]
    #[requires(Self::deref_functional::<FieldIdx, VariantIdx, F>())]
    #[ensures(exists(|o: IndexVec<FieldIdx, Size>, m: IndexVec<u32, FieldIdx>|
        result.fields == FieldsShape::Arbitrary { offsets: o, in_memory_order: m }
        && offsets == o
        && in_memory_order == m))]
    #[ensures(result.size == size)]
    #[ensures(result.align.abi == align)]
    #[ensures(result.largest_niche == largest_niche)]
    #[thrust::reveal(
        LayoutCalculator::layout_pre,
        LayoutCalculator::fits_in_any_order,
        LayoutCalculator::weighs,
        LayoutCalculator::unsized_misplaced,
        LayoutCalculator::some_field_niche,
        super::Primitive::size_in,
        super::FieldsShape::arbitrary_of
    )]
    #[thrust::split_goals]
    fn univariant_biased_finish<
        'a,
        FieldIdx: Idx + Model<Ty: PartialEq>,
        VariantIdx: Idx + Model<Ty: PartialEq>,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Debug + Copy + Weighted<Ty: PartialEq>,
    >(
        &self,
        fields: &IndexSlice<FieldIdx, F>,
        repr: &ReprOptions,
        kind: StructKind,
        offsets: IndexVec<FieldIdx, Size>,
        in_memory_order: IndexVec<u32, FieldIdx>,
        largest_niche: Option<Niche>,
        align: Align,
        size: Size,
        max_repr_align: Option<Align>,
        unadjusted_abi_align: Align,
        sized: bool,
        field_seed: Hash64,
    ) -> LayoutData<FieldIdx, VariantIdx>
    where
        Cx: Model<Ty: PartialEq>,
    {
        // Rewrite (rewrites.md R23): a block contract on rustc's backend representation and
        // unadjusted alignment, so that what the postcondition reads reaches the return without
        // the joins of that code. Its `ensures` says nothing of them, which the postcondition
        // does not read.
        // the block only reads `offsets`, which the code after it uses
        let offsets_ref = &offsets;
        let (abi, unadjusted_abi_align) = thrust_macros::block_contract!(
            |self: &LayoutCalculator<Cx>, fields: &IndexSlice<FieldIdx, F>, kind: StructKind, offsets_ref: &IndexVec<FieldIdx, Size>,
             repr: &ReprOptions, sized: bool, size: Size, align: Align, unadjusted_abi_align: Align| -> (BackendRepr, Align)
            requires(
                Self::layout_pre::<FieldIdx, VariantIdx, F>(*self, fields, kind)
                && (*offsets_ref).len() == (*fields).len()
                && Self::deref_functional::<FieldIdx, VariantIdx, F>()
            ),
            ensures(true),
            {
                let mut layout_of_single_non_zst_field = None;
                let mut abi = BackendRepr::Memory { sized };

                let optimize_abi = !repr.inhibit_newtype_abi_optimization();

                if sized && size.bytes() > 0 {
                    // `iter_enumerated`'s requires, `layout_pre`'s `can_new` at the number of fields.
                    thrust_macros::proof_assert!(|fields: &IndexSlice<FieldIdx, F>| <FieldIdx as Idx>::can_new((*fields).len()));
                    // Rewrite (rewrites.md R8): `Filter::new(it, p)` for `it.filter(p)`. The preconditions
                    // of `Filter::new` and of each `next` are `proof_assert!`s before the calls; the closure
                    // is bound to a name for the formula to take its type.
                    // Rewrite: `iter_enumerated` through `iter_enumerated_trusted` of thrust/iter.rs, whose
                    // contract states the iterator's start and whose body the root checks.
                    let field_iter = crate::case_study::iter::iter_enumerated_trusted(fields);
                    let is_not_zst = thrust_macros::closure!(
                        requires(true),
                        ensures(true),
                        |&(_, f): &(FieldIdx, &F)| -> bool { !f.is_zst() },
                    );
                    thrust_macros::proof_assert!(<P: Fn(&(FieldIdx, &F)) -> bool> |field_iter: IterEnumerated<'_, FieldIdx, F>, is_not_zst: P|
                        <IterEnumerated<'_, FieldIdx, F> as crate::IteratorSpec>::inv(field_iter)
                            && Filter::<IterEnumerated<'_, FieldIdx, F>, P>::reinitialize()
                            && Filter::<IterEnumerated<'_, FieldIdx, F>, P>::pre_all(field_iter, is_not_zst));
                    let mut non_zst_fields = Filter::new(field_iter, is_not_zst);

                    match (
                        {
                            // `next`'s precondition, the filter's `inv`.
                            thrust_macros::proof_assert!(<P: Fn(&(FieldIdx, &F)) -> bool> |non_zst_fields: Filter<IterEnumerated<'_, FieldIdx, F>, P>|
                                <Filter<IterEnumerated<'_, FieldIdx, F>, P> as crate::IteratorSpec>::inv(non_zst_fields));
                            non_zst_fields.next()
                        },
                        {
                            // `next`'s precondition, the filter's `inv`.
                            thrust_macros::proof_assert!(<P: Fn(&(FieldIdx, &F)) -> bool> |non_zst_fields: Filter<IterEnumerated<'_, FieldIdx, F>, P>|
                                <Filter<IterEnumerated<'_, FieldIdx, F>, P> as crate::IteratorSpec>::inv(non_zst_fields));
                            non_zst_fields.next()
                        },
                        {
                            // `next`'s precondition, the filter's `inv`.
                            thrust_macros::proof_assert!(<P: Fn(&(FieldIdx, &F)) -> bool> |non_zst_fields: Filter<IterEnumerated<'_, FieldIdx, F>, P>|
                                <Filter<IterEnumerated<'_, FieldIdx, F>, P> as crate::IteratorSpec>::inv(non_zst_fields));
                            non_zst_fields.next()
                        },
                    ) {
                        (Some((i, field)), None, None) => {
                            // The position of `i` within `fields`, then `offsets[i]`'s requires.
                            thrust_macros::proof_assert!(|i: FieldIdx, fields: &IndexSlice<FieldIdx, F>| <FieldIdx as Idx>::index_logic(i) < (*fields).len());
                            thrust_macros::proof_assert!(|i: FieldIdx, offsets_ref: &IndexVec<FieldIdx, Size>| <FieldIdx as crate::rustc_index::IntoSliceIdx<FieldIdx, [Size]>>::into_logic(i) < (*offsets_ref).len());
                            layout_of_single_non_zst_field = Some(field);

                            if offsets_ref[i].bytes() == 0 && align == field.align.abi && size == field.size {
                                match field.backend_repr {
                                    BackendRepr::Scalar(_) | BackendRepr::SimdVector { .. }
                                        if optimize_abi =>
                                    {
                                        abi = field.backend_repr;
                                    }

                                    BackendRepr::ScalarPair(..) => {
                                        abi = field.backend_repr;
                                    }
                                    _ => {}
                                }
                            }
                        }

                        (Some((i, a)), Some((j, b)), None) => {
                            // The two fields are the entries of `fields` at their positions.
                            thrust_macros::proof_assert!(|i: FieldIdx, a: &F, fields: &IndexSlice<FieldIdx, F>| <FieldIdx as Idx>::index_logic(i) < (*fields).len() && a == &(*fields)[<FieldIdx as Idx>::index_logic(i)]);
                            thrust_macros::proof_assert!(|j: FieldIdx, b: &F, fields: &IndexSlice<FieldIdx, F>| <FieldIdx as Idx>::index_logic(j) < (*fields).len() && b == &(*fields)[<FieldIdx as Idx>::index_logic(j)]);
                            match (a.backend_repr, b.backend_repr) {
                                (BackendRepr::Scalar(a), BackendRepr::Scalar(b)) => {
                                    // A step of `scalar_pair`'s `requires`, before the order of the pair is
                                    // chosen.
                                    // Each scalar on its own.
                                    thrust_macros::proof_assert!(|a: Scalar, self: &LayoutCalculator<Cx>| Scalar::wf_in(a, Cx::dl(*self)));
                                    thrust_macros::proof_assert!(|b: Scalar, self: &LayoutCalculator<Cx>| Scalar::wf_in(b, Cx::dl(*self)));
                                    thrust_macros::proof_assert!(|a: Scalar, b: Scalar, self: &LayoutCalculator<Cx>|
                                        Scalar::wf_in(a, Cx::dl(*self)) && Scalar::wf_in(b, Cx::dl(*self)));
                                    // The indexes `offsets[i]` and `offsets[j]`'s requires. They hold: `i` and `j` are
                                    // positions of `iter_enumerated(fields)`, and `offsets` has as many entries as
                                    // `fields` (the `requires`).
                                    thrust_macros::proof_assert!(|i: FieldIdx, offsets_ref: &IndexVec<FieldIdx, Size>| <FieldIdx as crate::rustc_index::IntoSliceIdx<FieldIdx, [Size]>>::into_logic(i) < (*offsets_ref).len());
                                    thrust_macros::proof_assert!(|j: FieldIdx, offsets_ref: &IndexVec<FieldIdx, Size>| <FieldIdx as crate::rustc_index::IntoSliceIdx<FieldIdx, [Size]>>::into_logic(j) < (*offsets_ref).len());
                                    #[cfg(thrust_univariant_biased_reach = "pair")]
                                    thrust_macros::proof_assert!(|kind: StructKind| false);
                                    // The pair's order through a function with a contract,
                                    // so that the facts about `i` and `j` do not cross the join of the two arms.
                                    let ((i, a), (j, b)) = order_pair(i, a, j, b, offsets_ref);
                                    // `scalar_pair`'s requires, on the pair as ordered.
                                    thrust_macros::proof_assert!(|a: Scalar, b: Scalar, self: &LayoutCalculator<Cx>|
                                        Scalar::wf_in(a, Cx::dl(*self)) && Scalar::wf_in(b, Cx::dl(*self))
                                            && forall(|z: USize| z == 0usize ==> <VariantIdx as Idx>::can_new(z))
                                            && forall(|k: USize| k == 0usize || k == 1usize ==> <FieldIdx as Idx>::can_new(k)));
                                    let pair = LayoutData::<FieldIdx, VariantIdx>::scalar_pair(&self.cx, a, b);
                                    // Checked: the match's panicking arm is unreachable, because `scalar_pair`'s
                                    // `ensures` makes the fields `Arbitrary`; this is `arbitrary_parts`'s `requires`.
                                    thrust_macros::proof_assert!(|pair: LayoutData<FieldIdx, VariantIdx>| matches!(pair.fields, FieldsShape::Arbitrary { .. }));
                                    #[cfg(thrust_univariant_biased_reach = "scalar_pair")]
                                    thrust_macros::proof_assert!(|kind: StructKind| false);
                                    // The match on the pair's fields, through `arbitrary_parts` at the end of
                                    // this file (checked against its contract).
                                    let pair_offsets = {
                                        let (offsets, in_memory_order) = arbitrary_parts(&pair.fields);
                                        // `FieldIdx::new(0)` and `FieldIdx::new(1)`'s requires, checked here.
                                        thrust_macros::proof_assert!(|kind: StructKind| forall(|z: USize| z == 0usize ==> <FieldIdx as Idx>::can_new(z)));
                                        thrust_macros::proof_assert!(|kind: StructKind| forall(|z: USize| z == 1usize ==> <FieldIdx as Idx>::can_new(z)));
                                        // Rewrite: the expected order is bound to `expected` so that a
                                        // `proof_assert!` states the comparison: `assert_eq!`'s panic is
                                        // unreachable.
                                        let expected = [FieldIdx::new(0), FieldIdx::new(1)];
                                        thrust_macros::proof_assert!(|in_memory_order: &IndexVec<u32, FieldIdx>, expected: [FieldIdx; 2]| *in_memory_order == expected);
                                        assert_eq!(in_memory_order.raw, expected);
                                        #[cfg(thrust_univariant_biased_reach = "arbitrary")]
                                        thrust_macros::proof_assert!(|kind: StructKind| false);
                                        offsets
                                    };
                                    // The requires of the indexes and of `FieldIdx::new` in the condition below,
                                    // which binds the two indices to `k0` and `k1` so that they can be stated.
                                    // They hold: `i` and `j` are positions of `iter_enumerated(fields)`, `offsets` has as
                                    // many entries as `fields` (the `requires`), and `FieldIdx::new(0)` is in range.
                                    thrust_macros::proof_assert!(|i: FieldIdx, offsets_ref: &IndexVec<FieldIdx, Size>| <FieldIdx as crate::rustc_index::IntoSliceIdx<FieldIdx, [Size]>>::into_logic(i) < (*offsets_ref).len());
                                    thrust_macros::proof_assert!(|j: FieldIdx, offsets_ref: &IndexVec<FieldIdx, Size>| <FieldIdx as crate::rustc_index::IntoSliceIdx<FieldIdx, [Size]>>::into_logic(j) < (*offsets_ref).len());
                                    thrust_macros::proof_assert!(|kind: StructKind| forall(|z: USize| z == 0usize ==> <FieldIdx as Idx>::can_new(z)));
                                    let k0 = FieldIdx::new(0);
                                    thrust_macros::proof_assert!(|kind: StructKind| forall(|z: USize| z == 1usize ==> <FieldIdx as Idx>::can_new(z)));
                                    let k1 = FieldIdx::new(1);
                                    thrust_macros::proof_assert!(|k0: FieldIdx, pair_offsets: &IndexVec<FieldIdx, Size>| <FieldIdx as crate::rustc_index::IntoSliceIdx<FieldIdx, [Size]>>::into_logic(k0) < (*pair_offsets).len());
                                    thrust_macros::proof_assert!(|k1: FieldIdx, pair_offsets: &IndexVec<FieldIdx, Size>| <FieldIdx as crate::rustc_index::IntoSliceIdx<FieldIdx, [Size]>>::into_logic(k1) < (*pair_offsets).len());
                                    #[cfg(thrust_univariant_biased_reach = "pair_condition")]
                                    thrust_macros::proof_assert!(|kind: StructKind| false);
                                    if offsets_ref[i] == pair_offsets[k0]
                                        && offsets_ref[j] == pair_offsets[k1]
                                        && align == pair.align.abi
                                        && size == pair.size
                                    {
                                        abi = pair.backend_repr;
                                    }
                                }
                                _ => {}
                            }
                        }

                        _ => {}
                    }
                }
                let unadjusted_abi_align = if repr.transparent() {
                    match layout_of_single_non_zst_field {
                        Some(l) => l.unadjusted_abi_align,
                        None => {
                            // `repr(transparent)` with all ZST fields.
                            align
                        }
                    }
                } else {
                    unadjusted_abi_align
                };
                (abi, unadjusted_abi_align)
            }
        );
        let uninhabited = fields.iter().any(|f| f.is_uninhabited());


        let seed = field_seed.wrapping_add(repr.field_shuffle_seed);

        // `VariantIdx::new(0)`'s requires, `layout_pre`'s `can_new` at 0.
        thrust_macros::proof_assert!(|kind: StructKind|
            forall(|z: USize| z == 0usize ==> <VariantIdx as Idx>::can_new(z)));
        LayoutData {
            variants: Variants::Single {
                index: VariantIdx::new(0),
            },
            fields: FieldsShape::Arbitrary {
                offsets,
                in_memory_order,
            },
            backend_repr: abi,
            largest_niche,
            uninhabited,
            align: AbiAlign::new(align),
            size,
            max_repr_align,
            unadjusted_abi_align,
            randomization_seed: seed,
        }
    }

    /// The niche choice of `univariant_biased`'s field loop for `field` placed at `offset`: the
    /// chosen niche ends by the field's end; it stays when the field has none and is never
    /// dropped, and with `End` the field's niche is taken while none has been. It stays a function
    /// (rewrites.md R18): in place under a block contract, `place_field` has to reveal
    /// `niche_ends_by`, and four of its goals after the niche choice get no answer at 300 s.
    #[requires(Self::deref_unique::<FieldIdx, VariantIdx, F>())]
    #[requires(forall(|d: &&LayoutData<FieldIdx, VariantIdx>|
        !thrust_macros::post!(<F as Deref>::deref(field), d)
        || Self::field_wf::<FieldIdx, VariantIdx>(**d, *dl)))]
    #[requires(offset.raw < 13835058055282163712u64)]
    #[requires(niche_ends_by(*largest_niche, *dl, offset))]
    #[ensures(forall(|d: &&LayoutData<FieldIdx, VariantIdx>|
        !thrust_macros::post!(<F as Deref>::deref(field), d)
        || niche_ends_by(!largest_niche, *dl, Size { raw: offset.raw + (**d).size.raw })))]
    #[ensures(
        (!largest_niche) == None
        ==> ((*largest_niche) == None && (!largest_niche_available) == (*largest_niche_available))
    )]
    #[ensures(
        (!largest_niche) == (*largest_niche)
        || exists(|d: &&LayoutData<FieldIdx, VariantIdx>, nn: Niche|
            thrust_macros::post!(<F as Deref>::deref(field), d) && (**d).largest_niche == Some(nn))
    )]
    #[ensures(forall(|d: &&LayoutData<FieldIdx, VariantIdx>, nn: Niche|
        (thrust_macros::post!(<F as Deref>::deref(field), d)
            && (**d).largest_niche == Some(nn)
            && matches!(*niche_bias, NicheBias::End)
            && *largest_niche_available == 0)
        ==> (!largest_niche) != None))]
    #[thrust::reveal(niche_ends_by, LayoutCalculator::field_wf)]
    fn offer_niche<
        'a,
        FieldIdx: Idx + Model<Ty: PartialEq>,
        VariantIdx: Idx + Model<Ty: PartialEq>,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted<Ty: PartialEq>,
    >(
        largest_niche: &mut Option<Niche>,
        largest_niche_available: &mut u128,
        field: &F,
        offset: Size,
        niche_bias: &NicheBias,
        dl: &TargetDataLayout,
    ) {
        if let Some(mut niche) = field.largest_niche {
            let available = niche.available(dl);

            let prefer_new_niche = match niche_bias {
                NicheBias::Start => available > *largest_niche_available,

                NicheBias::End => available >= *largest_niche_available,
            };
            if prefer_new_niche {
                *largest_niche_available = available;
                niche.offset += offset;
                *largest_niche = Some(niche);
            }
        }
    }

    /// One pass of `univariant_biased`'s field loop over `field` at index `i`, after the unsized
    /// checks: its padding, the alignments, its offset, the niche it may offer and its size. The
    /// offset and the alignment's bytes grow by less than the field's weight, and the step fails
    /// only with `SizeOverflow`, when the padded field reaches the object size bound. The niche
    /// changes as `offer_niche` changes it.
    #[requires(Self::deref_unique::<FieldIdx, VariantIdx, F>())]
    #[requires(forall(|d: &&LayoutData<FieldIdx, VariantIdx>|
        !thrust_macros::post!(<F as Deref>::deref(field), d)
        || Self::field_wf::<FieldIdx, VariantIdx>(**d, *dl)))]
    #[requires(
        (*dl).default_address_space_pointer_spec.pointer_size.raw == 2
        || (*dl).default_address_space_pointer_spec.pointer_size.raw == 4
        || (*dl).default_address_space_pointer_spec.pointer_size.raw == 8
    )]
    #[requires((*offset).raw <= 4611686018427387904u64)]
    #[requires(forall(|j: USize| <FieldIdx as Idx>::index_is(i, j) ==> j < (*offsets).len()))]
    #[requires(niche_ends_by(*largest_niche, *dl, *offset))]
    #[ensures(result == Ok(()) || result == Err(LayoutCalculatorError::SizeOverflow))]
    #[ensures(
        result == Ok(())
        ==> ((!offset).raw < super::obj_bound(*dl) && niche_ends_by(!largest_niche, *dl, !offset))
    )]
    #[ensures(forall(|d: &&LayoutData<FieldIdx, VariantIdx>, q: USize, q2: USize, qf: USize|
        (result == Ok(())
            && thrust_macros::post!(<F as Deref>::deref(field), d)
            && q == (*align).pow2
            && q2 == (!align).pow2
            && qf == (**d).align.abi.pow2)
        ==> (!offset).raw + pow2(q2) < (*offset).raw + pow2(q) + pow2(qf) * 2 + (**d).size.raw))]
    #[ensures(forall(|d: &&LayoutData<FieldIdx, VariantIdx>|
        (result == Ok(()) && thrust_macros::post!(<F as Deref>::deref(field), d))
        ==> ((!offset).raw
            == (align_up(
                    BitVec::<64, false>::from_int((*offset).raw),
                    packed((**d).align.abi, pack)
                )
                + (**d).size.raw))))]
    #[ensures(forall(|d: &&LayoutData<FieldIdx, VariantIdx>|
        thrust_macros::post!(<F as Deref>::deref(field), d)
        ==> !align == align_max(*align, packed((**d).align.abi, pack))))]
    #[ensures(forall(|d: &&LayoutData<FieldIdx, VariantIdx>, qf: USize|
        (result == Err(LayoutCalculatorError::SizeOverflow)
            && thrust_macros::post!(<F as Deref>::deref(field), d)
            && qf == (**d).align.abi.pow2)
        ==> (*offset).raw + pow2(qf) + (**d).size.raw > super::obj_bound(*dl)))]
    #[ensures((!offsets).len() == (*offsets).len())]
    #[ensures(forall(|j: USize|
        0 <= j && j < (*offsets).len() && !<FieldIdx as Idx>::index_is(i, j)
        ==> (!offsets)[j] == (*offsets)[j]))]
    #[ensures(forall(|j: USize, d: &&LayoutData<FieldIdx, VariantIdx>|
        (result == Ok(())
            && <FieldIdx as Idx>::index_is(i, j)
            && thrust_macros::post!(<F as Deref>::deref(field), d))
        ==> ((*offset).raw <= (!offsets)[j].raw
            && (!offsets)[j].raw + (**d).size.raw == (!offset).raw)))]
    #[ensures(
        (!largest_niche) == None
        ==> ((*largest_niche) == None && (!largest_niche_available) == (*largest_niche_available))
    )]
    #[ensures(
        (!largest_niche) == (*largest_niche)
        || exists(|d: &&LayoutData<FieldIdx, VariantIdx>, nn: Niche|
            thrust_macros::post!(<F as Deref>::deref(field), d) && (**d).largest_niche == Some(nn))
    )]
    #[ensures(forall(|d: &&LayoutData<FieldIdx, VariantIdx>, nn: Niche|
        (thrust_macros::post!(<F as Deref>::deref(field), d)
            && (**d).largest_niche == Some(nn)
            && matches!(*niche_bias, NicheBias::End)
            && *largest_niche_available == 0)
        ==> (!largest_niche) != None))]
    #[thrust::reveal(LayoutCalculator::field_wf)]
    fn place_field<
        'a,
        FieldIdx: Idx + Model<Ty: PartialEq>,
        VariantIdx: Idx + Model<Ty: PartialEq>,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted<Ty: PartialEq>,
    >(
        offset: &mut Size,
        align: &mut Align,
        max_repr_align: &mut Option<Align>,
        offsets: &mut IndexVec<FieldIdx, Size>,
        i: FieldIdx,
        largest_niche: &mut Option<Niche>,
        largest_niche_available: &mut u128,
        field: &F,
        pack: Option<Align>,
        niche_bias: &NicheBias,
        dl: &TargetDataLayout,
    ) -> Result<(), LayoutCalculatorError<F>> {
        // The fail twin of the place_field root sets this cfg: the contract allows a field placed
        // at offset 0, so an assertion that the offset is not 0 is refuted.
        #[cfg(thrust_place_field_fail)]
        thrust_macros::proof_assert!(|offset: &mut Size| !((*offset).raw == 0));
        let field_align = if let Some(pack) = pack {
            field.align.min(AbiAlign::new(pack))
        } else {
            field.align
        };
        // The alignment the field is placed at is its layout's, `packed`.
        thrust_macros::proof_assert!(|field: &F, field_align: AbiAlign, pack: Option<Align>|
            forall(|d: &&LayoutData<FieldIdx, VariantIdx>|
                thrust_macros::post!(<F as Deref>::deref(field), d)
                ==> field_align.abi == packed((**d).align.abi, pack)));
        // `pack` only lowers the alignment, so its bytes stay within the field's.
        thrust_macros::use_lemma!(
            pow2_mono(field_align.abi.pow2 as u64, field.align.abi.pow2 as u64)
        );
        let before = *offset;
        // Rewrite (rewrites.md R18): a block contract on rustc's padding to the field's alignment
        // and the struct alignment's maximum, which the rest of the body reads in place of the
        // results of `align_to` and `max`: the offset grows by less than the alignment's bytes,
        // and the struct's alignment's bytes by at most them.
        thrust_macros::block_contract!(
            |mut offset: &mut Size, mut align: &mut Align, field_align: AbiAlign| -> ()
            requires((*offset).raw <= 4611686018427387904u64),
            ensures(
                ((!offset).raw
                    == align_up(BitVec::<64, false>::from_int((*offset).raw), field_align.abi))
                && !align == align_max(*align, field_align.abi)
                && (*offset).raw <= (!offset).raw && (!offset).raw
                    < (*offset).raw + 9223372036854775808u64
                && forall(|q: USize, q2: USize, qa: USize|
                    q == (*align).pow2 && q2 == (!align).pow2 && qa == field_align.abi.pow2
                    ==> ((!offset).raw < (*offset).raw + pow2(qa)
                        && pow2(q2) <= pow2(q) + pow2(qa)))
            ),
            {
                let aligned = (*offset).align_to(field_align.abi);
                thrust_macros::use_lemma!(aligned_within(*offset, field_align.abi, aligned));
                thrust_macros::use_lemma!(pow2_pos((*align).pow2 as u64));
                thrust_macros::use_lemma!(pow2_pos(field_align.abi.pow2 as u64));
                *offset = aligned;
                *align = (*align).max(field_align.abi);
            }
        );
        // The offset and the alignment after the padding, at the field's layout,
        // before the calls up to the `Ok` return.
        thrust_macros::proof_assert!(|
            offset: &mut Size,
            align: &mut Align,
            before: Size,
            old!(align): &mut Align,
            field: &F,
            pack: Option<Align>
        |
            forall(|d: &&LayoutData<FieldIdx, VariantIdx>|
                thrust_macros::post!(<F as Deref>::deref(field), d)
                ==> (((*offset).raw
                    == align_up(
                        BitVec::<64, false>::from_int(before.raw),
                        packed((**d).align.abi, pack)
                    ))
                    && *align == align_max(*old!(align), packed((**d).align.abi, pack)))));
        thrust_macros::use_lemma!(niche_ends_later(&*largest_niche, dl, before, *offset));
        *max_repr_align = (*max_repr_align).max(field.max_repr_align);

        debug!("univariant offset: {:?} field: {:#?}", offset, field);
        // Rewrite (rewrites.md R18): a block contract on rustc's write of the offset, which the
        // rest of the body reads in place of the result of `index_mut`. The assignment evaluates
        // `*offset` before the place, as the call evaluated its argument before the body.
        thrust_macros::block_contract!(
            |mut offsets: &mut IndexVec<FieldIdx, Size>, i: FieldIdx, offset: &mut Size| -> ()
            requires(forall(|j: USize| <FieldIdx as Idx>::index_is(i, j) ==> j < (*offsets).len())),
            ensures(
                (!offsets).len() == (*offsets).len()
                && forall(|j: USize| <FieldIdx as Idx>::index_is(i, j) ==> (!offsets)[j] == *offset)
                && forall(|j: USize|
                    0 <= j && j < (*offsets).len() && !<FieldIdx as Idx>::index_is(i, j)
                    ==> (!offsets)[j] == (*offsets)[j])
            ),
            {
                offsets[i] = *offset;
            }
        );

        Self::offer_niche::<FieldIdx, VariantIdx, F>(largest_niche, largest_niche_available, field, *offset, niche_bias, dl);
        // The same facts after the write of the offset and the niche choice.
        thrust_macros::proof_assert!(|
            offset: &mut Size,
            align: &mut Align,
            before: Size,
            old!(align): &mut Align,
            field: &F,
            pack: Option<Align>
        |
            forall(|d: &&LayoutData<FieldIdx, VariantIdx>|
                thrust_macros::post!(<F as Deref>::deref(field), d)
                ==> (((*offset).raw
                    == align_up(
                        BitVec::<64, false>::from_int(before.raw),
                        packed((**d).align.abi, pack)
                    ))
                    && *align == align_max(*old!(align), packed((**d).align.abi, pack)))));

        *offset = (*offset)
            .checked_add(field.size, dl)
            .ok_or(LayoutCalculatorError::SizeOverflow)?;
        // The offset after the field and the alignment, at the field's layout,
        // as the postconditions state them.
        thrust_macros::proof_assert!(|
            offset: &mut Size,
            align: &mut Align,
            old!(offset): &mut Size,
            old!(align): &mut Align,
            field: &F,
            pack: Option<Align>
        |
            forall(|d: &&LayoutData<FieldIdx, VariantIdx>|
                thrust_macros::post!(<F as Deref>::deref(field), d)
                ==> (((*offset).raw
                    == (align_up(
                            BitVec::<64, false>::from_int((*old!(offset)).raw),
                            packed((**d).align.abi, pack)
                        )
                        + (**d).size.raw))
                    && *align == align_max(*old!(align), packed((**d).align.abi, pack)))));
        thrust_macros::proof_assert!(|
            largest_niche: &mut Option<Niche>,
            dl: &TargetDataLayout,
            offset: &mut Size
        |
            niche_ends_by(*largest_niche, *dl, *offset));
        Ok(())
    }

    /// `univariant_biased`'s field loop (rewrites.md R19): places the fields in `in_memory_order`
    /// after `offset` and returns the unsized tail of a `MaybeUnsized` struct, if any. It fails
    /// with `UnexpectedUnsized` exactly when an unsized field is misplaced, unless it fails with
    /// `SizeOverflow` first, and with `SizeOverflow` only when the fields' weight from `offset`
    /// and the alignment's bytes reaches the object size bound; the offset and the alignment's
    /// bytes grow by at most the fields' weight. With `Start` a niche comes from some field's, and
    /// with `End` any field's niche gives one.
    #[requires(Self::deref_functional::<FieldIdx, VariantIdx, F>())]
    #[requires(
        (*dl).default_address_space_pointer_spec.pointer_size.raw == 2
        || (*dl).default_address_space_pointer_spec.pointer_size.raw == 4
        || (*dl).default_address_space_pointer_spec.pointer_size.raw == 8
    )]
    #[requires(Self::fields_ok::<FieldIdx, VariantIdx, F>(fields, *dl))]
    #[requires(Self::order_ok::<FieldIdx>(*in_memory_order, (*fields).len(), kind))]
    #[requires((*offsets).len() == (*fields).len())]
    #[requires((*offset).raw <= 4611686018427387904u64)]
    #[requires(*largest_niche == None && *largest_niche_available == 0)]
    #[ensures(forall(|e: LayoutCalculatorError<<F as Model>::Ty>|
        result != Err(e)
        || e == LayoutCalculatorError::SizeOverflow
        || exists(|f: <F as Model>::Ty| e == LayoutCalculatorError::UnexpectedUnsized(f))))]
    #[ensures((!offsets).len() == (*offsets).len())]
    #[ensures(
        (exists(|f: <F as Model>::Ty| result == Err(LayoutCalculatorError::UnexpectedUnsized(f)))
            ==> Self::unsized_misplaced::<FieldIdx, VariantIdx, F>(fields, kind))
        && (Self::unsized_misplaced::<FieldIdx, VariantIdx, F>(fields, kind)
            ==> (exists(|f: <F as Model>::Ty|
                    result == Err(LayoutCalculatorError::UnexpectedUnsized(f)))
                || result == Err(LayoutCalculatorError::SizeOverflow)))
    )]
    #[ensures(forall(|u: Option<&<F as Model>::Ty>|
        result == Ok(u)
        ==> ((!offset).raw <= 4611686018427387904u64
            && niche_ends_by(!largest_niche, *dl, !offset))))]
    #[ensures(forall(|u: Option<&<F as Model>::Ty>|
        result == Ok(u)
        ==> (((!offset).raw
            == placed_at::<F, IndexVec<u32, FieldIdx>>(
                *fields,
                *in_memory_order,
                (*fields).len(),
                BitVec::<64, false>::from_int((*offset).raw),
                pack
            ))
            && (!align
                == align_max_at::<F, IndexVec<u32, FieldIdx>>(
                    *fields,
                    *in_memory_order,
                    (*fields).len(),
                    pack,
                    *align
                )))))]
    #[ensures(forall(|u: Option<&<F as Model>::Ty>, ts: Seq<Int>, q: USize, q0: USize|
        (result == Ok(u)
            && Self::weights_are::<FieldIdx, VariantIdx, F>(fields, ts)
            && q == (!align).pow2
            && q0 == (*align).pow2)
        ==> ((!offset).raw + pow2(q)
            <= (*offset).raw + pow2(q0) + weight_first(ts, (*fields).len()))))]
    #[ensures(forall(|ts: Seq<Int>, q0: USize|
        (Self::weights_are::<FieldIdx, VariantIdx, F>(fields, ts)
            && q0 == (*align).pow2
            && ((*offset).raw + pow2(q0) + weight_first(ts, (*fields).len())
                <= super::obj_bound(*dl)))
        ==> result != Err(LayoutCalculatorError::SizeOverflow)))]
    #[ensures(
        (!largest_niche) != None ==> Self::some_field_niche::<FieldIdx, VariantIdx, F>(fields)
    )]
    #[ensures(forall(|u: Option<&<F as Model>::Ty>|
        (result == Ok(u)
            && matches!(*niche_bias, NicheBias::End)
            && Self::some_field_niche::<FieldIdx, VariantIdx, F>(fields))
        ==> (!largest_niche) != None))]
    #[thrust::reveal(
        LayoutCalculator::field_wf,
        LayoutCalculator::unsized_misplaced,
        LayoutCalculator::some_field_niche
    )]
    fn place_fields<
        'a,
        'b,
        FieldIdx: Idx + Model<Ty: PartialEq>,
        VariantIdx: Idx + Model<Ty: PartialEq>,
        F: Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + Copy + Weighted<Ty: PartialEq>,
    >(
        fields: &'b IndexSlice<FieldIdx, F>,
        in_memory_order: &IndexVec<u32, FieldIdx>,
        kind: StructKind,
        pack: Option<Align>,
        niche_bias: &NicheBias,
        dl: &TargetDataLayout,
        offsets: &mut IndexVec<FieldIdx, Size>,
        offset: &mut Size,
        align: &mut Align,
        max_repr_align: &mut Option<Align>,
        largest_niche: &mut Option<Niche>,
        largest_niche_available: &mut u128,
    ) -> Result<Option<&'b F>, LayoutCalculatorError<F>> {
        // The lemmas for the invariant at the loop's entry, in a block contract, so that the loop is
        // reached without the joins of their `use_lemma!` branches; `placed_at` and `align_max_at`
        // of no field are the offset and the alignment.
        thrust_macros::block_contract!(
            |fields: &IndexSlice<FieldIdx, F>, in_memory_order: &IndexVec<u32, FieldIdx>, kind: StructKind, pack: Option<Align>,
             dl: &TargetDataLayout, offset: &mut Size, align: &mut Align| -> ()
            requires(Self::order_ok::<FieldIdx>(*in_memory_order, (*fields).len(), kind)),
            ensures(
                forall(|ts: Seq<Int>, k: USize|
                    (0 <= k && k <= (*fields).len()
                        && forall(|x: USize| 0 <= x && x < (*fields).len() ==> ts[x] >= 0))
                    ==> (weight_at::<IndexVec<u32, FieldIdx>>(ts, *in_memory_order, k)
                        <= weight_first(ts, (*fields).len())))
                && niche_ends_by(None, *dl, *offset)
                && forall(|z: USize|
                    z == 0usize
                    ==> ((placed_at::<F, IndexVec<u32, FieldIdx>>(
                            *fields,
                            *in_memory_order,
                            z,
                            BitVec::<64, false>::from_int((*offset).raw),
                            pack
                        )
                        == (*offset).raw)
                        && (align_max_at::<F, IndexVec<u32, FieldIdx>>(
                                *fields,
                                *in_memory_order,
                                z,
                                pack,
                                *align
                            )
                            == *align)))
            ),
            {
                let order = thrust_macros::ghost!(|in_memory_order: &IndexVec<u32, FieldIdx>| -> IndexVec<u32, FieldIdx> {
                    *in_memory_order
                });
                let fields_g = thrust_macros::ghost!(|fields: &IndexSlice<FieldIdx, F>| -> Seq<<F as Model>::Ty> { *fields });
                thrust_macros::use_lemma!(Self::weight_at_le_of_order_ok::<FieldIdx>(order, fields.len(), kind));
                thrust_macros::use_lemma!(no_niche_ends_by(dl, *offset));
                thrust_macros::use_lemma!(placed_at_unfold::<F, IndexVec<u32, FieldIdx>>(fields_g, order, pack));
                thrust_macros::use_lemma!(align_max_at_unfold::<F, IndexVec<u32, FieldIdx>>(fields_g, order, pack));
            }
        );
        // The fail twin of the place_fields root sets this cfg: the invariant lets the loop move
        // the offset, so an assertion that it ends where it started is refuted.
        #[cfg(thrust_place_fields_fail)]
        let offset_before = thrust_macros::ghost!(|offset: &mut Size| -> Size { *offset });
        // The loop's invariant names the entry values of `offset` and `align` by the parameters, and
        // those of the other `&mut` parameters the postcondition reads by `old!`: a written
        // invariant is the loop's whole invariant, so it relates their final values to the
        // parameters', and states the entry length of `offsets` the postcondition compares with.
        let (next_offset, struct_align) = (offset, align);
        let mut unsized_field = None::<&F>;
        // The label names the loop's `produced` in the temporary step before `place_field`.
        'place: for &i in in_memory_order {
            thrust_macros::invariant!(|
                iter: Iter<'_, FieldIdx>,
                iter_old: Ghost<Iter<'_, FieldIdx>>,
                produced: Ghost<Seq<&<FieldIdx as Model>::Ty>>,
                in_memory_order: FnParam<&IndexVec<u32, FieldIdx>>,
                offset: FnParam<&mut Size>,
                align: FnParam<&mut Align>,
                fields: &IndexSlice<FieldIdx, F>,
                kind: StructKind,
                niche_bias: &NicheBias,
                dl: &TargetDataLayout,
                offsets: &mut IndexVec<FieldIdx, Size>,
                next_offset: &mut Size,
                struct_align: &mut Align,
                largest_niche: &mut Option<Niche>,
                largest_niche_available: &mut u128,
                unsized_field: Option<&F>,
                pack: Option<Align>,
                old!(offsets): &mut IndexVec<FieldIdx, Size>,
                old!(largest_niche): &mut Option<Niche>
            | {
                iter_old.0 == *in_memory_order.at_entry()
                && iter_old.1 == 0
                && !next_offset == !offset.at_entry()
                && !struct_align == !align.at_entry()
                && !offsets == !old!(offsets)
                && (*old!(offsets)).len() == (*fields).len()
                && !largest_niche == !old!(largest_niche)
                && Self::deref_functional::<FieldIdx, VariantIdx, F>()
                && ((*dl).default_address_space_pointer_spec.pointer_size.raw == 2
                    || (*dl).default_address_space_pointer_spec.pointer_size.raw == 4
                    || (*dl).default_address_space_pointer_spec.pointer_size.raw == 8)
                && Self::fields_ok::<FieldIdx, VariantIdx, F>(fields, *dl)
                && Self::order_ok::<FieldIdx>(*in_memory_order.at_entry(), (*fields).len(), kind)
                && forall(|ts: Seq<Int>, k: USize|
                    (0 <= k && k <= (*fields).len()
                        && forall(|x: USize| 0 <= x && x < (*fields).len() ==> ts[x] >= 0))
                    ==> (weight_at::<IndexVec<u32, FieldIdx>>(ts, *in_memory_order.at_entry(), k)
                        <= weight_first(ts, (*fields).len())))
                && (*offsets).len() == (*fields).len()
                && (*next_offset).raw <= 4611686018427387904u64
                && ((*next_offset).raw
                    == placed_at::<F, IndexVec<u32, FieldIdx>>(
                        *fields,
                        *in_memory_order.at_entry(),
                        produced.len(),
                        BitVec::<64, false>::from_int((*offset.at_entry()).raw),
                        pack
                    ))
                && (*struct_align
                    == align_max_at::<F, IndexVec<u32, FieldIdx>>(
                        *fields,
                        *in_memory_order.at_entry(),
                        produced.len(),
                        pack,
                        *align.at_entry()
                    ))
                && niche_ends_by(*largest_niche, *dl, *next_offset)
                && forall(|ts: Seq<Int>, q: USize, q0: USize|
                    !(Self::weights_are::<FieldIdx, VariantIdx, F>(fields, ts)
                        && q == (*struct_align).pow2
                        && q0 == (*align.at_entry()).pow2)
                    || ((*next_offset).raw + pow2(q)
                        <= ((*offset.at_entry()).raw + pow2(q0)
                            + weight_at::<IndexVec<u32, FieldIdx>>(
                                ts,
                                *in_memory_order.at_entry(),
                                produced.len()
                            ))))
                && (*largest_niche != None || *largest_niche_available == 0)
                && (*largest_niche == None
                    || Self::some_field_niche::<FieldIdx, VariantIdx, F>(fields))
                && ((matches!(*niche_bias, NicheBias::End) && *largest_niche == None)
                    ==> forall(|j: USize, i: USize, d: &&LayoutData<FieldIdx, VariantIdx>|
                        (0 <= j && j < produced.len()
                            && i == <FieldIdx as Idx>::index_logic((*in_memory_order.at_entry())[j])
                            && thrust_macros::post!(<F as Deref>::deref(&(*fields)[i]), d))
                        ==> (**d).largest_niche == None))
                && (unsized_field != None
                    || forall(|j: USize, i: USize, d: &&LayoutData<FieldIdx, VariantIdx>|
                        (0 <= j && j < produced.len()
                            && (i
                                == <FieldIdx as Idx>::index_logic((*in_memory_order.at_entry())[j]))
                            && thrust_macros::post!(<F as Deref>::deref(&(*fields)[i]), d))
                        ==> (**d).backend_repr != BackendRepr::Memory { sized: false }))
                && (unsized_field == None
                    || (matches!(kind, StructKind::MaybeUnsized)
                        && produced.len() >= 1
                        && forall(|j: USize, i: USize, d: &&LayoutData<FieldIdx, VariantIdx>|
                            (0 <= j && j < produced.len()
                                && (i
                                    == <FieldIdx as Idx>::index_logic(
                                        (*in_memory_order.at_entry())[j]
                                    ))
                                && thrust_macros::post!(<F as Deref>::deref(&(*fields)[i]), d))
                            ==> ((j + 1 == produced.len())
                                == ((**d).backend_repr == BackendRepr::Memory { sized: false })))
                        && (produced.len() == (*fields).len()
                            || Self::unsized_misplaced::<FieldIdx, VariantIdx, F>(fields, kind))))
            });
            let field = &fields[i];
            if let Some(unsized_field) = unsized_field {
                return Err(LayoutCalculatorError::UnexpectedUnsized(*unsized_field));
            }

            // The unsized check under a block contract (a block cannot `return`, so
            // it gives the check's error and `?` after it returns it). Without it the
            // join of the check's branches is one unknown over the loop body's live variables, and the
            // loop's facts do not reach the call of `place_field` within 300 s; the contract states
            // what the check does with the field's layout (`deref`'s one result, `deref_unique`)
            // and that an unsized field placed before the last one is misplaced.
            let checked = thrust_macros::block_contract!(
                |fields: &'b IndexSlice<FieldIdx, F>, i: FieldIdx, field: &'b F, kind: StructKind, mut unsized_field: Option<&'b F>|
                -> Result<(), LayoutCalculatorError<F>>
                requires(
                    Self::deref_unique::<FieldIdx, VariantIdx, F>()
                    && unsized_field == None
                    && <FieldIdx as Idx>::index_logic(i) < (*fields).len()
                    && *field == (*fields)[<FieldIdx as Idx>::index_logic(i)]
                ),
                ensures(
                    (result == Ok(())
                        || (result == Err(LayoutCalculatorError::UnexpectedUnsized(*field))
                            && !matches!(kind, StructKind::MaybeUnsized)))
                    && (result != Ok(())
                        || unsized_field == None
                        || matches!(kind, StructKind::MaybeUnsized))
                    && forall(|d: &&LayoutData<FieldIdx, VariantIdx>|
                        !thrust_macros::post!(<F as Deref>::deref(field), d)
                        || (((**d).backend_repr == BackendRepr::Memory { sized: false })
                            == (result != Ok(()) || unsized_field != None)))
                    && exists(|d: &&LayoutData<FieldIdx, VariantIdx>|
                        thrust_macros::post!(<F as Deref>::deref(field), d))
                    && (unsized_field == None
                        || <FieldIdx as Idx>::index_logic(i) + 1 == (*fields).len()
                        || Self::unsized_misplaced::<FieldIdx, VariantIdx, F>(fields, kind))
                ),
                {
                    if field.is_unsized() {
                        if let StructKind::MaybeUnsized = kind {
                            unsized_field = Some(field);
                            Ok(())
                        } else {
                            Err(LayoutCalculatorError::UnexpectedUnsized(*field))
                        }
                    } else {
                        Ok(())
                    }
                }
            );
            checked?;

            // The lemmas `place_field`'s `requires` and the invariant's offset bound use, in a block
            // contract, so that the body reaches the call of `place_field` without the joins of their
            // `use_lemma!` branches: the field is `field_wf`, its index is below the offsets' length, the
            // alignments' bytes are positive, the field's weight, size and alignment are its layout's,
            // the weights are non-negative, and `placed_at` and `align_max_at` go one field further as
            // `place_field` does.
            thrust_macros::block_contract!(
                |fields: &IndexSlice<FieldIdx, F>, in_memory_order: &IndexVec<u32, FieldIdx>, pack: Option<Align>, i: FieldIdx,
                 field: &F, dl: &TargetDataLayout, struct_align: &mut Align| -> ()
                requires(
                    Self::deref_functional::<FieldIdx, VariantIdx, F>()
                    && Self::fields_ok::<FieldIdx, VariantIdx, F>(fields, *dl)
                    && <FieldIdx as Idx>::index_logic(i) < (*fields).len()
                    && *field == (*fields)[<FieldIdx as Idx>::index_logic(i)]
                ),
                ensures(
                    forall(|d: &&LayoutData<FieldIdx, VariantIdx>|
                        !thrust_macros::post!(<F as Deref>::deref(field), d)
                        || Self::field_wf::<FieldIdx, VariantIdx>(**d, *dl))
                    && forall(|j: USize| <FieldIdx as Idx>::index_is(i, j) ==> j < (*fields).len())
                    && forall(|q: USize| q != (*struct_align).pow2 || pow2(q) >= 1)
                    && forall(|ts: Seq<Int>, d: &&LayoutData<FieldIdx, VariantIdx>, qf: USize|
                        (Self::weights_are::<FieldIdx, VariantIdx, F>(fields, ts)
                            && thrust_macros::post!(<F as Deref>::deref(field), d)
                            && qf == (**d).align.abi.pow2)
                        ==> ts[<FieldIdx as Idx>::index_logic(i)] == pow2(qf) * 2 + (**d).size.raw)
                    && forall(|d: &&LayoutData<FieldIdx, VariantIdx>, qf: USize|
                        (thrust_macros::post!(<F as Deref>::deref(field), d)
                            && qf == (**d).align.abi.pow2)
                        ==> pow2(qf) >= 1)
                    && forall(|ts: Seq<Int>, x: USize|
                        (Self::weights_are::<FieldIdx, VariantIdx, F>(fields, ts)
                            && 0 <= x && x < (*fields).len())
                        ==> ts[x] >= 0)
                    && forall(|d: &&LayoutData<FieldIdx, VariantIdx>|
                        thrust_macros::post!(<F as Deref>::deref(field), d)
                        ==> (F::size_of(*field) == (**d).size.raw
                            && F::align_of(*field) == (**d).align.abi))
                    && forall(|k: USize, start: BitVec<64, false>|
                        k >= 0
                        ==> (placed_at::<F, IndexVec<u32, FieldIdx>>(
                                *fields,
                                *in_memory_order,
                                k + 1,
                                start,
                                pack
                            )
                            == (align_up(
                                    BitVec::<64, false>::from_int(
                                        placed_at::<F, IndexVec<u32, FieldIdx>>(
                                            *fields,
                                            *in_memory_order,
                                            k,
                                            start,
                                            pack
                                        )
                                    ),
                                    packed(
                                        F::align_of(
                                            (*fields)[<FieldIdx as Idx>::index_logic(
                                                (*in_memory_order)[k]
                                            )]
                                        ),
                                        pack
                                    )
                                )
                                + F::size_of(
                                    (*fields)[<FieldIdx as Idx>::index_logic((*in_memory_order)[k])]
                                ))))
                    && forall(|k: USize, a: Align|
                        (k >= 0 && a.pow2 >= 0)
                        ==> (align_max_at::<F, IndexVec<u32, FieldIdx>>(
                                *fields,
                                *in_memory_order,
                                k + 1,
                                pack,
                                a
                            )
                            == align_max(
                                align_max_at::<F, IndexVec<u32, FieldIdx>>(
                                    *fields,
                                    *in_memory_order,
                                    k,
                                    pack,
                                    a
                                ),
                                packed(
                                    F::align_of(
                                        (*fields)[<FieldIdx as Idx>::index_logic(
                                            (*in_memory_order)[k]
                                        )]
                                    ),
                                    pack
                                )
                            )))
                ),
                {
                    let fields_g = thrust_macros::ghost!(|fields: &IndexSlice<FieldIdx, F>| -> Seq<<F as Model>::Ty> { *fields });
                    let order_g = thrust_macros::ghost!(|in_memory_order: &IndexVec<u32, FieldIdx>| -> IndexVec<u32, FieldIdx> {
                        *in_memory_order
                    });
                    thrust_macros::use_lemma!(placed_at_unfold::<F, IndexVec<u32, FieldIdx>>(fields_g, order_g, pack));
                    thrust_macros::use_lemma!(align_max_at_unfold::<F, IndexVec<u32, FieldIdx>>(fields_g, order_g, pack));
                    thrust_macros::use_lemma!(Self::field_size_align_is::<FieldIdx, VariantIdx, F>(field));
                    thrust_macros::use_lemma!(Self::field_wf_of_fields_ok::<FieldIdx, VariantIdx, F>(
                        fields, i, field, field.largest_niche, dl, dl.address_space_info.len()));
                    thrust_macros::use_lemma!(pow2_pos((*struct_align).pow2 as u64));
                    thrust_macros::use_lemma!(Self::field_weight_is::<FieldIdx, VariantIdx, F>(fields, i, field, fields.len()));
                    thrust_macros::use_lemma!(pow2_pos(field.align.abi.pow2 as u64));
                    thrust_macros::use_lemma!(Self::weights_nonneg::<FieldIdx, VariantIdx, F>(fields, fields.len()));
                }
            );
            // The offset bound with this field's weight added at its position,
            // before the call of `place_field`, which the solver does not derive for the
            // postcondition's `SizeOverflow` conjunct at the call's error return.
            thrust_macros::proof_assert!(|
                fields: &IndexSlice<FieldIdx, F>,
                i: FieldIdx,
                in_memory_order: &IndexVec<u32, FieldIdx>,
                next_offset: &mut Size,
                struct_align: &mut Align,
                old!(offset): &mut Size,
                old!(align): &mut Align,
                produced!('place): Ghost<Seq<&<FieldIdx as Model>::Ty>>
            |
                produced!('place).len() <= (*fields).len()
                && forall(|ts: Seq<Int>, q: USize, q0: USize|
                    !(Self::weights_are::<FieldIdx, VariantIdx, F>(fields, ts)
                        && q == (*struct_align).pow2
                        && q0 == (*old!(align)).pow2)
                    || ((*next_offset).raw + pow2(q) + ts[<FieldIdx as Idx>::index_logic(i)]
                        <= ((*old!(offset)).raw + pow2(q0) + weight_at::<IndexVec<u32, FieldIdx>>(
                            ts,
                            *in_memory_order,
                            produced!('place).len()
                        )))));
            // Rewrite (rewrites.md R18): the rest of the body as `place_field`.
            Self::place_field::<FieldIdx, VariantIdx, F>(
                next_offset,
                struct_align,
                max_repr_align,
                offsets,
                i,
                largest_niche,
                largest_niche_available,
                field,
                pack,
                niche_bias,
                dl,
            )?;
        }
        #[cfg(thrust_place_fields_fail)]
        thrust_macros::proof_assert!(|next_offset: &mut Size, offset_before: Ghost<Size>|
            (*next_offset).raw == offset_before.raw);
        // Every field is placed: none is misplaced unsized, with `End` a field's niche gives one,
        // and the weights are non-negative, which the invariant's sum bound needs. The lemmas are in
        // a block contract, so that the return is reached without the joins of their `use_lemma!`
        // branches; its `requires` is the invariant's history at the last position.
        thrust_macros::block_contract!(
            |fields: &IndexSlice<FieldIdx, F>, in_memory_order: &IndexVec<u32, FieldIdx>, kind: StructKind,
             niche_bias: &NicheBias, unsized_field: Option<&F>, largest_niche: &mut Option<Niche>| -> ()
            requires(
                Self::deref_functional::<FieldIdx, VariantIdx, F>()
                && Self::order_ok::<FieldIdx>(*in_memory_order, (*fields).len(), kind)
                && (unsized_field != None
                    || forall(|j: USize, i: USize, d: &&LayoutData<FieldIdx, VariantIdx>|
                        (0 <= j && j < (*fields).len()
                            && i == <FieldIdx as Idx>::index_logic((*in_memory_order)[j])
                            && thrust_macros::post!(<F as Deref>::deref(&(*fields)[i]), d))
                        ==> (**d).backend_repr != BackendRepr::Memory { sized: false }))
                && (unsized_field == None
                    || (matches!(kind, StructKind::MaybeUnsized)
                        && forall(|j: USize, i: USize, d: &&LayoutData<FieldIdx, VariantIdx>|
                            (0 <= j && j < (*fields).len()
                                && i == <FieldIdx as Idx>::index_logic((*in_memory_order)[j])
                                && thrust_macros::post!(<F as Deref>::deref(&(*fields)[i]), d))
                            ==> ((j + 1 == (*fields).len())
                                == ((**d).backend_repr == BackendRepr::Memory { sized: false })))))
                && (matches!(*niche_bias, NicheBias::End) && *largest_niche == None
                    ==> forall(|j: USize, i: USize, d: &&LayoutData<FieldIdx, VariantIdx>|
                        (0 <= j && j < (*fields).len()
                            && i == <FieldIdx as Idx>::index_logic((*in_memory_order)[j])
                            && thrust_macros::post!(<F as Deref>::deref(&(*fields)[i]), d))
                        ==> (**d).largest_niche == None))
            ),
            ensures(
                !Self::unsized_misplaced::<FieldIdx, VariantIdx, F>(fields, kind)
                && ((matches!(*niche_bias, NicheBias::End)
                    && Self::some_field_niche::<FieldIdx, VariantIdx, F>(fields))
                    ==> *largest_niche != None)
                && forall(|ts: Seq<Int>, x: USize|
                    (Self::weights_are::<FieldIdx, VariantIdx, F>(fields, ts)
                        && 0 <= x && x < (*fields).len())
                    ==> ts[x] >= 0)
            ),
            {
                thrust_macros::use_lemma!(Self::none_misplaced_of_placed::<FieldIdx, VariantIdx, F>(fields, in_memory_order, kind, unsized_field));
                thrust_macros::use_lemma!(Self::end_niche_of_placed::<FieldIdx, VariantIdx, F>(
                    fields, in_memory_order, kind, niche_bias, *largest_niche));
                thrust_macros::use_lemma!(Self::weights_nonneg::<FieldIdx, VariantIdx, F>(fields, fields.len()));
            }
        );
        Ok(unsized_field)
    }
}

// `univariant_biased_finish`'s choice of the order of a scalar pair, with a
// contract that names both outcomes. Checked where `univariant_biased.rs` selects it.
#[requires(
    (<FieldIdx as crate::rustc_index::IntoSliceIdx<FieldIdx, [Size]>>::into_logic(i)
        < (*offsets).len())
    && (<FieldIdx as crate::rustc_index::IntoSliceIdx<FieldIdx, [Size]>>::into_logic(j)
        < (*offsets).len())
)]
#[ensures(result == ((i, a), (j, b)) || result == ((j, b), (i, a)))]
fn order_pair<FieldIdx: Idx + Model>(
    i: FieldIdx,
    a: Scalar,
    j: FieldIdx,
    b: Scalar,
    offsets: &IndexVec<FieldIdx, Size>,
) -> ((FieldIdx, Scalar), (FieldIdx, Scalar)) {
    if offsets[i] < offsets[j] { ((i, a), (j, b)) } else { ((j, b), (i, a)) }
}

// The match on a scalar pair's fields, split out of `univariant_biased` so that its contract names
// what it does: it panics unless the fields are `Arbitrary`, and gives their offsets and memory
// order. It is checked against that contract, where `univariant_biased.rs` selects it; its
// `requires` is the `proof_assert!` after the call of `scalar_pair`.
#[requires(matches!(*fields, FieldsShape::Arbitrary { .. }))]
#[ensures(exists(|
    o: IndexVec<FieldIdx, Size>,
    m: IndexVec<u32, FieldIdx>,
    os: Seq<Size>,
    ms: Seq<<FieldIdx as Model>::Ty>
|
    *fields == FieldsShape::Arbitrary { offsets: o, in_memory_order: m }
    && os == o
    && ms == m
    && *result.0 == os
    && *result.1 == ms))]
fn arbitrary_parts<FieldIdx: Idx + Model>(
    fields: &FieldsShape<FieldIdx>,
) -> (&IndexVec<FieldIdx, Size>, &IndexVec<u32, FieldIdx>) {
    match fields {
        FieldsShape::Arbitrary {
            offsets,
            in_memory_order,
        } => (offsets, in_memory_order),
        FieldsShape::Primitive | FieldsShape::Array { .. } | FieldsShape::Union(..) => {
            panic!("encountered a non-arbitrary layout during enum layout")
        }
    }
}
