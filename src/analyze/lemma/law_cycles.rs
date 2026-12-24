//! Checks that no law's proof rests on the law itself.
//!
//! The proof of a law at an impl takes laws of the traits its where-clauses give, stated in the query
//! for its function, and through the lemmas it calls those stated for them, which may be the lemma's
//! bound at the very type the law is being proved of. rustc keeps where-clauses well-founded, but
//! a where-clause also gives the trait's supertraits and the bounds of its associated types, which
//! an impl may meet by the impl whose law is being proved (`impl M for X { type Item = Wrap<X>; }` for
//! `trait M { type Item: L; }` and `impl<T: M> L for Wrap<T>`).
//!
//! So for every impl, the laws that come with its trait reference are followed through the impls
//! that prove them, to the where-clauses of the impl the search began at; coming back to a law on
//! the way is an error. The where-clauses end the search: the impls that meet them at a use have
//! been followed on their own. Verus follows the impls themselves, with every bound they have and
//! without the types they are used at (`check_traits` in `vir/src/recursive_types.rs`), and Creusot
//! the bounds of each function called (`validate/terminates.rs`).

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use rustc_middle::ty::{self as mir_ty, TyCtxt, Upcast as _};
use rustc_span::def_id::DefId;

use super::{Call, Calls, Checker};
use crate::analyze;
use crate::analyze::pred_inst::{item_at_impl, selected_impl, SelectedImpl};

/// How many impls the search follows, each reached from the one before.
const DEPTH_LIMIT: usize = 32;

/// The laws of a trait at an impl. The arguments are left out where each is a type of the
/// environment (a type parameter, an associated type of one): a proof at one such type that rests
/// on the proof at another need not end.
type LawNode<'tcx> = (DefId, Option<mir_ty::GenericArgsRef<'tcx>>);

/// A trait reference an impl gives, with that impl and its arguments.
#[derive(Clone, Copy)]
struct Given<'tcx> {
    trait_ref: mir_ty::TraitRef<'tcx>,
    impl_did: DefId,
    args: mir_ty::GenericArgsRef<'tcx>,
}

impl<'tcx> Given<'tcx> {
    fn node(&self) -> LawNode<'tcx> {
        let of_env = |ty: mir_ty::Ty<'_>| matches!(ty.kind(), mir_ty::Param(_) | mir_ty::Alias(..));
        let args = (!self.args.types().all(of_env)).then_some(self.args);
        (self.impl_did, args)
    }
}

/// A trait reference whose laws a proof takes.
#[derive(Clone, Copy)]
struct Use<'tcx> {
    trait_ref: mir_ty::TraitRef<'tcx>,
    /// With the laws of its supertraits and of the bounds of its associated types.
    with_implied: bool,
}

/// The trait references whose laws the query states for a function, or for an impl that inherits
/// a law's proof, in its parameters.
pub type StatedLaws<'a, 'tcx> = &'a dyn Fn(DefId) -> Vec<mir_ty::TraitRef<'tcx>>;

/// Reports the laws whose proof rests on themselves. `calls` are the calls of every proof.
pub fn check_law_cycles<'tcx>(
    tcx: TyCtxt<'tcx>,
    calls: &Calls<'tcx>,
    stated: StatedLaws<'_, 'tcx>,
) {
    let checker = Checker {
        tcx,
        proof_branch: None,
        markers: [None; 2],
        forall_marker: None,
    };
    let gives_laws = RefCell::default();
    let reported = RefCell::default();
    for (_, impls) in tcx.all_local_trait_impls(()) {
        for impl_did in impls {
            let root = impl_did.to_def_id();
            let mut search = Search {
                checker: &checker,
                calls,
                stated,
                gives_laws: &gives_laws,
                reported: &reported,
                root,
                typing_env: mir_ty::TypingEnv::post_analysis(tcx, root),
                type_params: 0,
                path: Vec::new(),
                done: HashSet::new(),
            };
            let own = Use {
                trait_ref: tcx.impl_trait_ref(root).unwrap().instantiate_identity(),
                with_implied: true,
            };
            let laws = search.laws_of(vec![own]);
            search.follow(laws);
        }
    }
    tcx.dcx().abort_if_errors();
}

impl<'tcx> Checker<'tcx> {
    /// The trait references in `clauses`.
    fn trait_refs(
        &self,
        clauses: impl IntoIterator<Item = mir_ty::Clause<'tcx>>,
    ) -> Vec<mir_ty::TraitRef<'tcx>> {
        clauses
            .into_iter()
            .filter_map(|clause| clause.as_trait_clause())
            .map(|clause| self.tcx.instantiate_bound_regions_with_erased(clause))
            .map(|clause| clause.trait_ref)
            .collect()
    }

    fn has_laws(&self, trait_did: DefId) -> bool {
        let items = self.tcx.associated_item_def_ids(trait_did);
        items.iter().any(|item| self.is_law(*item))
    }

    /// Whether a law comes with a reference to the trait: its own, a supertrait's or that of a
    /// bound of an associated type, at any depth.
    fn gives_laws(&self, trait_did: DefId) -> bool {
        let mut seen = HashSet::from([trait_did]);
        let mut open = vec![trait_did];
        while let Some(next) = open.pop() {
            if self.has_laws(next) {
                return true;
            }
            let implied = self.tcx.explicit_implied_predicates_of(next).skip_binder();
            let types = self.tcx.associated_items(next).in_definition_order();
            let bounds = types
                .filter(|item| item.is_type())
                .flat_map(|item| self.tcx.explicit_item_bounds(item.def_id).skip_binder());
            for (clause, _) in implied.iter().chain(bounds) {
                if let Some(clause) = clause.as_trait_clause() {
                    if seen.insert(clause.def_id()) {
                        open.push(clause.def_id());
                    }
                }
            }
        }
        false
    }
}

/// The search from the impl `root`, in its environment.
struct Search<'a, 'tcx> {
    checker: &'a Checker<'tcx>,
    calls: &'a Calls<'tcx>,
    stated: StatedLaws<'a, 'tcx>,
    /// [`Checker::gives_laws`] of the traits met.
    gives_laws: &'a RefCell<HashMap<DefId, bool>>,
    /// The impls an error names.
    reported: &'a RefCell<HashSet<DefId>>,
    root: DefId,
    /// The environment of `root`, with the where-clauses of the generic associated types met.
    typing_env: mir_ty::TypingEnv<'tcx>,
    /// How many parameters of such types the environment has.
    type_params: usize,
    /// The laws whose proofs are being followed, each used by the proof of the one before.
    path: Vec<Given<'tcx>>,
    done: HashSet<LawNode<'tcx>>,
}

impl<'tcx> Search<'_, 'tcx> {
    /// Follows the proofs of `laws`, which the proof of the last law of the path rests on.
    fn follow(&mut self, laws: Vec<Given<'tcx>>) {
        for law in laws {
            let node = law.node();
            if let Some(start) = self.path.iter().position(|given| given.node() == node) {
                self.report_cycle(start);
                continue;
            }
            if !self.done.insert(node) {
                continue;
            }
            if self.path.len() == DEPTH_LIMIT {
                self.report_unknown(law.trait_ref, "is too deep to follow");
                continue;
            }
            self.path.push(law);
            let uses = self.proof_uses(law);
            let laws = self.laws_of(uses);
            self.follow(laws);
            self.path.pop();
        }
    }

    /// What the proofs of the laws of `law` take the laws of; a trusted proof takes none.
    fn proof_uses(&self, law: Given<'tcx>) -> Vec<Use<'tcx>> {
        let tcx = self.checker.tcx;
        let trait_did = law.trait_ref.def_id;
        let mut uses = Vec::new();
        for &item in tcx.associated_item_def_ids(trait_did) {
            if !self.checker.is_law(item) {
                continue;
            }
            let args = mir_ty::GenericArgs::identity_for_item(tcx, item).rebase_onto(
                tcx,
                trait_did,
                law.trait_ref.args,
            );
            let proof = item_at_impl(tcx, self.typing_env, item, args, (law.impl_did, law.args));
            let Some((leaf, args)) = proof else {
                continue;
            };
            let proof = leaf.item.def_id;
            let trusted = analyze::annot::trusted_path();
            if analyze::annot::has_thrust_attr(tcx, proof, &trusted) {
                continue;
            }
            // The trait's default proof is checked at the impl, in the impl's parameters.
            if leaf.defining_node.is_from_trait() {
                uses.extend(self.at(self.own_uses(law.impl_did), law.args));
            } else {
                uses.extend(self.at(self.own_uses(proof), args));
            }
            uses.extend(self.at(self.called_uses(proof, &mut Vec::new()), args));
        }
        uses
    }

    /// What `owner`, a proof or an impl that inherits one, takes the laws of itself. The proofs in the
    /// injected `std.rs` are not analyzed, so there it may be any of the where-clauses.
    fn own_uses(&self, owner: DefId) -> Vec<Use<'tcx>> {
        let tcx = self.checker.tcx;
        let in_std = owner
            .as_local()
            .is_some_and(|local| analyze::is_injected_std(tcx, local));
        let trait_refs = if in_std {
            self.checker
                .trait_refs(tcx.param_env(owner).caller_bounds())
        } else {
            (self.stated)(owner)
        };
        let to_use = |trait_ref| Use {
            trait_ref,
            with_implied: in_std,
        };
        trait_refs.into_iter().map(to_use).collect()
    }

    /// What `proof` takes the laws of by its calls: the laws it calls, and what the lemmas it calls
    /// take themselves, directly or through others.
    fn called_uses(&self, proof: DefId, path: &mut Vec<DefId>) -> Vec<Use<'tcx>> {
        // A cycle among lemmas is reported by `check_acyclic`.
        if path.contains(&proof) {
            return Vec::new();
        }
        let Some(calls) = proof.as_local().and_then(|proof| self.calls.get(&proof)) else {
            return Vec::new();
        };
        let tcx = self.checker.tcx;
        let law_call = |call: &Call<'tcx>| Use {
            trait_ref: mir_ty::TraitRef::from_assoc(tcx, tcx.parent(call.def_id), call.args),
            with_implied: false,
        };
        let mut uses: Vec<_> = calls.laws.iter().map(law_call).collect();
        path.push(proof);
        for call in &calls.lemmas {
            uses.extend(self.at(self.own_uses(call.def_id), call.args));
            uses.extend(self.at(self.called_uses(call.def_id, path), call.args));
        }
        path.pop();
        uses
    }

    /// `uses` at `args`.
    fn at(&self, mut uses: Vec<Use<'tcx>>, args: mir_ty::GenericArgsRef<'tcx>) -> Vec<Use<'tcx>> {
        for used in &mut uses {
            used.trait_ref =
                mir_ty::EarlyBinder::bind(used.trait_ref).instantiate(self.checker.tcx, args);
        }
        uses
    }

    /// The laws `uses` take that an impl proves, in the environment of the search.
    fn laws_of(&mut self, uses: Vec<Use<'tcx>>) -> Vec<Given<'tcx>> {
        let tcx = self.checker.tcx;
        let mut laws = Vec::new();
        let mut seen = HashSet::new();
        let mut open = Vec::new();
        for used in uses {
            if used.with_implied {
                open.extend(self.with_supertraits(used.trait_ref, 0));
            } else {
                open.push((used, 0));
            }
        }
        while let Some((used, depth)) = open.pop() {
            if !self.gives_laws(used.trait_ref.def_id) {
                continue;
            }
            let trait_ref = tcx.erase_regions(used.trait_ref);
            let trait_ref = tcx
                .try_normalize_erasing_regions(self.typing_env, trait_ref)
                .unwrap_or(trait_ref);
            let (impl_did, args) = match selected_impl(tcx, self.typing_env, trait_ref, self.root) {
                SelectedImpl::Impl(impl_did, args) => (impl_did, args),
                SelectedImpl::WhereClause => continue,
                SelectedImpl::Unknown => {
                    self.report_unknown(trait_ref, "is given by no one impl");
                    continue;
                }
            };
            let given = Given {
                trait_ref,
                impl_did,
                args,
            };
            if !seen.insert((given.node(), used.with_implied)) {
                continue;
            }
            if self.checker.has_laws(trait_ref.def_id) {
                laws.push(given);
            }
            if !used.with_implied {
                continue;
            }
            if depth == DEPTH_LIMIT {
                self.report_unknown(trait_ref, "is too deep to follow");
                continue;
            }
            for item in tcx.associated_items(trait_ref.def_id).in_definition_order() {
                if !item.is_type() {
                    continue;
                }
                let args = self.associated_type_args(item.def_id, trait_ref);
                let bounds = tcx.explicit_item_bounds(item.def_id);
                let bounds = bounds.iter_instantiated_copied(tcx, args);
                for bound in self.checker.trait_refs(bounds.map(|(clause, _)| clause)) {
                    open.extend(self.with_supertraits(bound, depth + 1));
                }
            }
        }
        laws
    }

    fn gives_laws(&self, trait_did: DefId) -> bool {
        let known = self.gives_laws.borrow().get(&trait_did).copied();
        known.unwrap_or_else(|| {
            let gives_laws = self.checker.gives_laws(trait_did);
            self.gives_laws.borrow_mut().insert(trait_did, gives_laws);
            gives_laws
        })
    }

    /// The arguments of the associated type `item` of `trait_ref`. Its own parameters stand for any
    /// types that meet its where-clauses, which the environment takes.
    fn associated_type_args(
        &mut self,
        item: DefId,
        trait_ref: mir_ty::TraitRef<'tcx>,
    ) -> mir_ty::GenericArgsRef<'tcx> {
        let tcx = self.checker.tcx;
        let own_params = &tcx.generics_of(item).own_params;
        if own_params.is_empty() {
            return trait_ref.args;
        }
        let first = tcx.generics_of(self.root).count() + self.type_params;
        self.type_params += own_params.len();
        let args = trait_ref.args.extend_to(tcx, item, |param, _| {
            let index = first as u32 + param.index;
            match param.kind {
                mir_ty::GenericParamDefKind::Lifetime => tcx.lifetimes.re_erased.into(),
                mir_ty::GenericParamDefKind::Type { .. } => {
                    mir_ty::Ty::new_param(tcx, index, param.name).into()
                }
                mir_ty::GenericParamDefKind::Const { .. } => {
                    mir_ty::Const::new_param(tcx, mir_ty::ParamConst::new(index, param.name)).into()
                }
            }
        });
        let own = tcx.predicates_of(item).instantiate_own(tcx, args);
        let own = mir_ty::elaborate::elaborate(tcx, own.map(|(clause, _)| clause));
        let bounds = self.typing_env.param_env.caller_bounds().iter().chain(own);
        let bounds = tcx.erase_regions(tcx.mk_clauses_from_iter(bounds));
        self.typing_env.param_env = mir_ty::ParamEnv::new(bounds);
        args
    }

    /// `bound` and what its supertraits give, each to be followed on from `depth`.
    fn with_supertraits(
        &self,
        bound: mir_ty::TraitRef<'tcx>,
        depth: usize,
    ) -> Vec<(Use<'tcx>, usize)> {
        let tcx = self.checker.tcx;
        let clause: mir_ty::Clause<'tcx> = bound.upcast(tcx);
        let to_use = |trait_ref| Use {
            trait_ref,
            with_implied: true,
        };
        self.checker
            .trait_refs(mir_ty::elaborate::elaborate(tcx, [clause]))
            .into_iter()
            .map(|trait_ref| (to_use(trait_ref), depth))
            .collect()
    }

    fn report_cycle(&self, start: usize) {
        let cycle = &self.path[start..];
        if !self.reported.borrow_mut().insert(cycle[0].impl_did) {
            return;
        }
        let tcx = self.checker.tcx;
        let mut err = tcx.dcx().struct_span_err(
            tcx.def_span(cycle[0].impl_did),
            format!(
                "the proof of the laws of `{}` rests on these laws",
                cycle[0].trait_ref
            ),
        );
        for (index, law) in cycle.iter().enumerate() {
            let next = cycle.get(index + 1).unwrap_or(&cycle[0]);
            err.span_note(
                tcx.def_span(law.impl_did),
                format!(
                    "the proof for `{}` takes the laws of `{}`, itself or in a lemma it calls",
                    law.trait_ref, next.trait_ref
                ),
            );
        }
        err.span_note(tcx.def_span(self.root), "found from this impl");
        err.emit();
    }

    fn report_unknown(&self, trait_ref: mir_ty::TraitRef<'tcx>, why: &str) {
        if !self.reported.borrow_mut().insert(self.root) {
            return;
        }
        let tcx = self.checker.tcx;
        tcx.dcx().span_err(
            tcx.def_span(self.root),
            format!(
                "cannot tell whether a law's proof rests on the law itself: `{trait_ref}`, which comes with this impl, {why}"
            ),
        );
    }
}
