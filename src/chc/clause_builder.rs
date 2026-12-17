//! A builder for [`Clause`]s.
//!
//! This module provides [`ClauseBuilder`], a helper for constructing [`Clause`]s. It is
//! particularly useful for managing the universally quantified variables of a clause. It can
//! automatically create fresh [`TermVarIdx`] for variables from other domains (e.g.,
//! [`crate::rty::FunctionParamIdx`]), simplifying the generation of clauses from higher-level
//! representations.

use std::any::{Any, TypeId};
use std::collections::HashMap;
use std::fmt::Debug;
use std::hash::Hash;
use std::rc::Rc;

use rustc_index::IndexVec;

use super::debug;
use super::{Atom, Body, Clause, DebugInfo, Sort, TermVarIdx};

thread_local! {
    static SPLIT_EVERY_GOAL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static SPLIT_CONJUNCTS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether every goal made from now on that is a conjunction is one goal per conjunct
/// (`THRUST_SPLIT_GOALS=1`, [`super::passes::Options::split_goals`]); set when the analysis
/// starts.
pub fn split_every_goal(split: bool) {
    SPLIT_EVERY_GOAL.set(split);
}

/// Restores, when dropped, whether the body analyzed before it split its goals' conjunctions.
pub struct SplitConjunctsGuard(bool);

/// Whether the goals of the body about to be analyzed are split per conjunct, as with
/// `THRUST_SPLIT_GOALS=1`: those of a function marked `#[thrust::split_goals]` are, and those of
/// a body analyzed while it is (a callee at an instance) are not unless it is marked too. Holds
/// until the guard is dropped.
pub fn split_conjuncts_in_body(split: bool) -> SplitConjunctsGuard {
    SplitConjunctsGuard(SPLIT_CONJUNCTS.replace(split))
}

impl Drop for SplitConjunctsGuard {
    fn drop(&mut self) {
        SPLIT_CONJUNCTS.set(self.0);
    }
}

/// Whether a goal made now that is a conjunction is one goal per conjunct (see
/// [`ClauseBuilder::head`]). The goals are split when the clause is built: once built, a goal is
/// `body ∧ ¬goal`, simplified, and no longer split back.
fn goals_by_conjunct() -> bool {
    SPLIT_EVERY_GOAL.get() || SPLIT_CONJUNCTS.get()
}

/// A convenience trait to represent constraints on variables used in [`ClauseBuilder`] at once.
pub trait Var: Eq + Ord + Hash + Copy + Debug + Send + Sync + 'static {}
impl<T: Eq + Ord + Hash + Copy + Debug + Send + Sync + 'static> Var for T {}

// https://stackoverflow.com/questions/64838355/how-do-i-create-a-hashmap-with-type-erased-keys
trait Key {
    fn eq(&self, other: &dyn Key) -> bool;
    fn hash(&self) -> u64;
    fn as_any(&self) -> &dyn Any;
}

impl<T: Eq + Hash + 'static> Key for T {
    fn eq(&self, other: &dyn Key) -> bool {
        if let Some(other) = other.as_any().downcast_ref::<T>() {
            return self == other;
        }
        false
    }

    fn hash(&self) -> u64 {
        let mut h = std::hash::DefaultHasher::new();
        // mix the typeid of T into the hash to make distinct types
        // provide distinct hashes
        Hash::hash(&(TypeId::of::<T>(), self), &mut h);
        std::hash::Hasher::finish(&h)
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

impl PartialEq for dyn Key {
    fn eq(&self, other: &Self) -> bool {
        Key::eq(self, other)
    }
}

impl Eq for dyn Key {}

impl Hash for dyn Key {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let key_hash = Key::hash(self);
        std::hash::Hasher::write_u64(state, key_hash);
    }
}

/// A builder for a [`Clause`].
///
/// [`Clause`] contains a list of universally quantified variables, a head atom, and a body formula.
/// When building the head and body, we usually have some formulas that represents variables using
/// something other than [`TermVarIdx`] (e.g. [`crate::rty::FunctionParamIdx`] or [`crate::refine::Var`]).
/// These variables are usually OK to be universally quantified in the clause, so we want to keep
/// the mapping of them to [`TermVarIdx`] and use it to convert the variables in the formulas
/// during the construction of the clause.
///
/// Also see [`crate::rty::ClauseBuilderExt`], which provides a higher-level API on top of this
/// to build clauses from [`crate::rty::Refinement`]s.
#[derive(Clone, Default)]
pub struct ClauseBuilder {
    environment_origin: Vec<debug::origin::Entry>,
    body_origin: Vec<debug::origin::Entry>,
    vars: IndexVec<TermVarIdx, Sort>,
    mapped_var_indices: HashMap<Rc<dyn Key>, TermVarIdx>,
    body: Body<TermVarIdx>,
}

impl ClauseBuilder {
    pub fn add_mapped_var<T>(&mut self, v: T, sort: Sort) -> TermVarIdx
    where
        T: Var,
    {
        let idx = self.add_var(sort);
        self.mapped_var_indices.insert(Rc::new(v), idx);
        idx
    }

    pub fn add_var(&mut self, sort: Sort) -> TermVarIdx {
        self.vars.push(sort)
    }

    pub fn find_mapped_var<T>(&self, v: T) -> Option<TermVarIdx>
    where
        T: Var,
    {
        let k: &dyn Key = &v;
        self.mapped_var_indices.get(k).copied()
    }

    pub fn mapped_var<T>(&self, v: T) -> TermVarIdx
    where
        T: Var + Debug,
    {
        let k: &dyn Key = &v;
        self.mapped_var_indices
            .get(k)
            .copied()
            .unwrap_or_else(|| panic!("unbound var {:?}", v))
    }

    pub fn add_environment_origin(&mut self, origin: debug::origin::Entry) {
        self.environment_origin.push(origin);
    }

    /// Adds constraints to the clause body, recording their origin under the environment.
    pub fn add_environment(&mut self, body: Body<TermVarIdx>, origin: debug::origin::Entry) {
        self.body.push_conj(body);
        self.environment_origin.push(origin);
    }

    /// Adds constraints to the clause body, recording their origin under body.
    pub fn add_body(&mut self, body: Body<TermVarIdx>, origin: debug::origin::Entry) {
        self.body.push_conj(body);
        self.body_origin.push(origin);
    }

    /// The clauses deriving each atom of `head`, and the goal that its formula holds. With
    /// `THRUST_SPLIT_GOALS=1`, or in a function marked `#[thrust::split_goals]` (see
    /// [`split_conjuncts_in_body`]), a formula that is a conjunction is one goal per conjunct, as Why3's
    /// `split_goal` splits a goal: `body ⇒ e1 ∧ e2` holds exactly when `body ⇒ e1` and
    /// `body ⇒ e2` do, and each conjunct then has its own cone.
    pub fn head(&self, head: Body<TermVarIdx>, origin: debug::origin::Entry) -> Vec<Clause> {
        let Body { atoms, formula } = head;
        let mut clauses = atoms
            .into_iter()
            .map(|atom| self.clause(atom, &origin))
            .collect::<Vec<_>>();
        let goals = if goals_by_conjunct() {
            super::conjuncts(&formula)
        } else {
            vec![formula]
        };
        for goal in goals.into_iter().filter(|goal| !goal.is_top()) {
            let mut builder = self.clone();
            builder.body.push_conj(goal.not());
            clauses.push(builder.clause(Atom::bottom(), &origin));
        }
        clauses
    }

    fn clause(&self, head: Atom<TermVarIdx>, head_origin: &debug::origin::Entry) -> Clause {
        let vars = self.vars.clone();
        let mut body = self.body.clone();
        body.simplify();
        Clause {
            vars,
            head,
            body,
            origin: debug::origin::ClauseOrigin {
                environment: self.environment_origin.clone(),
                body: self.body_origin.clone(),
                head: head_origin.clone(),
            },
            debug_info: DebugInfo::from_current_span(),
        }
    }

    // Currently, variables are mapped by rty::Instantiator built from `mapped_var`
    // (see rty::RefinementClauseBuilder)
    // Maybe we should remove chc::ClauseBuilder and integrate it into rty::RefinementClauseBuilder
    //
    // pub fn add_body_mapped<T>(&mut self, atom: Atom<T>) -> &mut Self
    // where
    //     T: Var + Debug,
    // {
    //     self.add_body(atom.map_var(|v| self.mapped_var(v)))
    // }
    //
    // pub fn add_body_formula_mapped<T>(&mut self, formula: Formula<T>) -> &mut Self
    // where
    //     T: Var + Debug,
    // {
    //     self.add_body_formula(formula.map_var(|v| self.mapped_var(v)))
    // }
    //
    // pub fn head_mapped<T>(&self, head: Atom<T>) -> Clause
    // where
    //     T: Var + Debug,
    // {
    //     self.head(head.map_var(|v| self.mapped_var(v)))
    // }
}
