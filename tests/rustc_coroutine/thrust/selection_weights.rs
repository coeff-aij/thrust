//! The locals of a selection of an index list, `vf[f[0]], vf[f[1]], ...` (as `counts`'s
//! `selection_of` gives the entries of a variant that are Assigned to it), as an index list of their
//! own, so that `weights::weight_at_le` bounds their weight with that of another list. A selection
//! is not a program value: its users take these lemmas at every selection, by a quantified use
//! (`proof!(forall(|f, m| ...))`).

use crate::thrust_models;
use thrust_models::model::{Array, Int, Seq};
use thrust_models::{forall, Ghost};

use crate::case_study::counts::selects;
use crate::case_study::lemmas::distinct;
use crate::rustc_index::{Idx, IndexVec};
use crate::case_study::USize;

/// The locals at the first `m` positions of the selection, in order.
#[thrust_macros::logic]
#[thrust_macros::variant(m)]
pub fn sel_list<J: Idx + thrust_models::Model, L: Idx + thrust_models::Model>(vf: IndexVec<J, L>, f: Array<Int, Int>, m: USize) -> Seq<<L as thrust_models::Model>::Ty> {
    if m <= 0 { Seq::empty() } else { sel_list::<J, L>(vf, f, m - 1).push(vf[f[m - 1]]) }
}

/// `sel_list` holds `m` entries, the locals at the positions.
#[thrust_macros::lemma]
#[thrust_macros::variant(m)]
#[thrust_macros::ensures(sel_list::<J, L>(vf, f, m).len() == m)]
#[thrust_macros::ensures(forall(|j: Int|
    !(0 <= j && j < m) || sel_list::<J, L>(vf, f, m)[j] == vf[f[j]]))]
pub fn sel_list_nth<J: Idx + thrust_models::Model, L: Idx + thrust_models::Model>(vf: Ghost<IndexVec<J, L>>, f: Ghost<Array<Int, Int>>, m: usize) {
    if m > 0 {
        sel_list_nth(vf, f, m - 1);
    }
}

/// The locals a selection of the entries of class `e` (`selects`) picks from a `vf` that holds no
/// local of that class twice are distinct, of class `e` and entries of `vf`. `mi` is `m` as the
/// `Int` that `selects` takes.
#[thrust_macros::lemma]
#[thrust_macros::requires(mi == m && selects::<J, L, K, T>(vf, a, e, f, mi, vf.len()))]
#[thrust_macros::requires(forall(|p: Int, q: Int|
    !(0 <= p
        && p < vf.len()
        && 0 <= q
        && q < vf.len()
        && L::index_logic(vf[p]) == L::index_logic(vf[q])
        && a[L::index_logic(vf[p])] == e)
        || p == q))]
#[thrust_macros::ensures(distinct::<L>(sel_list::<J, L>(vf, f, m), m))]
#[thrust_macros::ensures(forall(|j: Int|
    !(0 <= j && j < m)
        || (sel_list::<J, L>(vf, f, m)[j] == vf[f[j]]
            && 0 <= f[j]
            && f[j] < vf.len()
            && a[L::index_logic(vf[f[j]])] == e)))]
#[thrust::reveal(selects)]
pub fn sel_list_distinct<J: Idx + thrust_models::Model, L: Idx + thrust_models::Model, K: Idx + thrust_models::Model, T: thrust_models::Model>(
    vf: Ghost<IndexVec<J, L>>,
    f: Ghost<Array<Int, Int>>,
    a: Ghost<IndexVec<K, T>>,
    e: Ghost<T>,
    m: usize,
    mi: Ghost<Int>,
) {
    sel_list_nth(vf, f, m);
}

// The fail twin of the selection_weights root sets this cfg: `sel_list_nth` with its proof unchanged
// and a length one too large, refuted. It states the length only: `sel_list_nth`'s ensures on the
// entries holds, and as a goal of its own the solver gives it no answer, which the twin's test
// would report as an error the twin does not expect.
#[cfg(thrust_selection_weights_fail)]
#[thrust_macros::lemma]
#[thrust_macros::variant(m)]
#[thrust_macros::ensures(sel_list::<J, L>(vf, f, m).len() == m + 1)]
pub fn sel_list_nth_off_by_one<J: Idx + thrust_models::Model, L: Idx + thrust_models::Model>(vf: Ghost<IndexVec<J, L>>, f: Ghost<Array<Int, Int>>, m: usize) {
    if m > 0 {
        sel_list_nth_off_by_one(vf, f, m - 1);
    }
}

// The twin of `sel_list_distinct` whose class holds a local twice: `vf` has the same local at its two
// positions, both selected (`f = [0, 1]`), so the selection is not distinct and the lemma's claim
// fails. `sel_list_distinct`'s call of `sel_list_nth` is replaced by what that lemma ensures at the
// two positions (it holds, `sel_list_nth` verifies): through the call's quantified ensures the
// solver gives the refutation no answer.
#[cfg(thrust_selection_weights_fail)]
#[thrust_macros::lemma]
#[thrust_macros::requires(mi == m && selects::<J, L, K, T>(vf, a, e, f, mi, vf.len()))]
#[thrust_macros::requires(
    m == 2
        && vf.len() == 2
        && f[0] == 0
        && f[1] == 1
        && L::index_logic(vf[0]) == L::index_logic(vf[1])
)]
#[thrust_macros::requires(
    sel_list::<J, L>(vf, f, m).len() == 2
        && sel_list::<J, L>(vf, f, m)[0] == vf[0]
        && sel_list::<J, L>(vf, f, m)[1] == vf[1]
)]
#[thrust_macros::ensures(distinct::<L>(sel_list::<J, L>(vf, f, m), m))]
#[thrust::reveal(selects)]
pub fn sel_list_distinct_duplicate_local<J: Idx + thrust_models::Model, L: Idx + thrust_models::Model, K: Idx + thrust_models::Model, T: thrust_models::Model>(
    vf: Ghost<IndexVec<J, L>>,
    f: Ghost<Array<Int, Int>>,
    a: Ghost<IndexVec<K, T>>,
    e: Ghost<T>,
    m: usize,
    mi: Ghost<Int>,
) {
}
