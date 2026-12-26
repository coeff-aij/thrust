//! Checks that no law is proved by itself.
//!
//! A law's proof takes the laws its impl's where-clauses give, and calls lemmas and laws. Any of them
//! may take the law being proved: a lemma generic over the trait, called at the impl's own type, or
//! an associated type whose bound the impl meets (`impl M for X { type Item = Wrap<X>; }` with
//! `trait M { type Item: L; }` and `impl<T: M> L for Wrap<T>`).
//!
//! So a cycle is an error in the graph with an edge from every impl and lemma to each impl in
//! rustc's evidence, selected in its own parameters, for
//!
//! - the supertraits of an impl's trait reference and the bounds of its associated types;
//! - the bounds of the lemmas and laws that its proofs call, and to these lemmas;
//! - the where-clauses of the impls it specializes, whose proofs it may take, and to these impls.
//!
//! The evidence for a trait reference without parameters is a finite tree: an impl over the
//! evidence for its where-clauses. A proof at an impl takes laws from a where-clause, at a subtree,
//! or at trees built over the subtrees from the impls its edges lead to. Without a cycle these are
//! smaller trees (the recursive path order of the graph), so all laws hold by induction, at all
//! arguments. The graph leaves these out, as Verus's does (`check_traits` in
//! `vir/src/recursive_types.rs`); Creusot too has an edge for each bound of a function called
//! (`validate/terminates.rs`).
//!
//! The laws are those of the traits of every crate, since a proof here may call each. The nodes are the
//! impls and lemmas of this crate: a proof of another crate was checked there, and what it takes from
//! an impl of this one comes by a where-clause, which the evidence names.
//!
//! That needs the laws of an impl in the evidence to be those of the impl an instance selects, which
//! may specialize it, and no law to come in that nothing names: hence the three other errors.

use std::collections::HashSet;

use rustc_data_structures::fx::{FxIndexMap, FxIndexSet};
use rustc_hir::def::DefKind;
use rustc_middle::traits::specialization_graph::Ancestors;
use rustc_middle::ty::{self as mir_ty, AssocItem, TyCtxt, Upcast as _};
use rustc_span::def_id::DefId;
use rustc_span::Span;

use super::{Calls, Checker};
use crate::analyze::pred_inst::{selected_impl, SelectedImpl};

/// What the proofs of an impl or a lemma rest on, each with the place and the reason.
type Edges = FxIndexMap<DefId, (Span, String)>;

/// Reports the laws whose proof may rest on themselves. `calls` are the calls of every proof. Where
/// an earlier check refuses the program, such as lemmas that call each other, it adds nothing.
pub fn check_law_cycles<'tcx>(tcx: TyCtxt<'tcx>, calls: &Calls<'tcx>) {
    if tcx.dcx().has_errors().is_some() {
        return;
    }
    let checker = Checker::without_markers(tcx);
    let laws = Laws {
        law_traits: tcx
            .all_traits_including_private()
            .filter(|&trait_did| gives_laws(&checker, trait_did, &mut HashSet::new()))
            .collect(),
        checker,
        calls,
    };
    laws.check_associated_types();
    let mut graph = FxIndexMap::default();
    for impl_did in tcx.all_local_trait_impls(()).values().flatten() {
        let impl_did = impl_did.to_def_id();
        graph.insert(impl_did, laws.impl_edges(impl_did));
    }
    for lemma in tcx.mir_keys(()).iter().map(|key| key.to_def_id()) {
        if laws.checker.is_lemma(lemma) {
            let mut edges = Edges::default();
            let args = mir_ty::GenericArgs::identity_for_item(tcx, lemma);
            laws.add_calls(lemma, lemma, args, &mut edges);
            graph.insert(lemma, edges);
        }
    }
    let mut done = HashSet::new();
    for &node in graph.keys() {
        report_cycles(tcx, &graph, node, &mut Vec::new(), &mut done);
    }
    tcx.dcx().abort_if_errors();
}

/// Whether `item` is an associated type that a proof can name, not one an `impl Trait` stands for.
fn is_named_type(item: &AssocItem) -> bool {
    item.is_type() && !item.is_impl_trait_in_trait()
}

/// `trait_ref` as it is written in a bound.
fn bound<'tcx>(tcx: TyCtxt<'tcx>, trait_ref: mir_ty::TraitRef<'tcx>) -> mir_ty::Clause<'tcx> {
    trait_ref.upcast(tcx)
}

/// `impl_did`, the impls it specializes and its trait.
fn ancestors(tcx: TyCtxt<'_>, impl_did: DefId) -> Option<Ancestors<'_>> {
    let trait_def = tcx.trait_def(tcx.trait_id_of_impl(impl_did)?);
    trait_def.ancestors(tcx, impl_did).ok()
}

/// Whether every impl that specializes `impl_did` has the definition of `item` that `impl_did` has.
fn is_final(tcx: TyCtxt<'_>, impl_did: DefId, item: DefId) -> bool {
    let leaf = ancestors(tcx, impl_did).and_then(|nodes| nodes.leaf_def(tcx, item));
    leaf.is_some_and(|leaf| leaf.is_final())
}

/// Whether laws come with `trait_did`: its own, or those of a supertrait or of a bound of an
/// associated type. `seen` are the traits already asked.
fn gives_laws(checker: &Checker<'_>, trait_did: DefId, seen: &mut HashSet<DefId>) -> bool {
    let tcx = checker.tcx;
    if !seen.insert(trait_did) {
        return false;
    }
    let mut bounds = vec![tcx.explicit_implied_predicates_of(trait_did)];
    for item in tcx.associated_items(trait_did).in_definition_order() {
        if checker.is_law(item.def_id) {
            return true;
        }
        if is_named_type(item) {
            bounds.push(tcx.explicit_item_bounds(item.def_id));
        }
    }
    let mut clauses = bounds.iter().flat_map(|bounds| bounds.skip_binder());
    clauses.any(|(clause, _)| {
        let bound = clause.as_trait_clause();
        bound.is_some_and(|bound| gives_laws(checker, bound.def_id(), seen))
    })
}

struct Laws<'a, 'tcx> {
    checker: Checker<'tcx>,
    calls: &'a Calls<'tcx>,
    law_traits: FxIndexSet<DefId>,
}

impl<'tcx> Laws<'_, 'tcx> {
    /// The trait references in `clauses` that laws come with.
    fn law_refs(
        &self,
        clauses: impl IntoIterator<Item = mir_ty::Clause<'tcx>>,
    ) -> Vec<mir_ty::TraitRef<'tcx>> {
        let tcx = self.checker.tcx;
        clauses
            .into_iter()
            .filter_map(|clause| clause.as_trait_clause())
            .filter(|clause| self.law_traits.contains(&clause.def_id()))
            .map(|clause| tcx.instantiate_bound_regions_with_erased(clause).trait_ref)
            .collect()
    }

    /// The bounds of the associated type `item`, read at `args`, that laws come with.
    fn type_law_refs(
        &self,
        item: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
    ) -> Vec<mir_ty::TraitRef<'tcx>> {
        let tcx = self.checker.tcx;
        let bounds = tcx.explicit_item_bounds(item);
        let bounds = bounds.iter_instantiated_copied(tcx, args);
        self.law_refs(mir_ty::elaborate::elaborate(
            tcx,
            bounds.map(|(clause, _)| clause),
        ))
    }

    /// Refuses an associated type with laws both in a bound and in a where-clause of its own
    /// (`type Item<U: L>: L`): a proof that takes those of `T::Item<X>` would rest on those of `X`,
    /// which nothing it calls names.
    fn check_associated_types(&self) {
        let tcx = self.checker.tcx;
        for &trait_did in &self.law_traits {
            let items = tcx.associated_items(trait_did).in_definition_order();
            for item in items.filter(|item| is_named_type(item)) {
                let args = mir_ty::GenericArgs::identity_for_item(tcx, item.def_id);
                let Some(given) = self.type_law_refs(item.def_id, args).pop() else {
                    continue;
                };
                for &(clause, span) in tcx.predicates_of(item.def_id).predicates {
                    if !self.law_refs([clause]).is_empty() {
                        let message = format!(
                            "laws come with the bound `{}` of an associated type and with its \
                             where-clause `{clause}`, which is not supported",
                            bound(tcx, given)
                        );
                        tcx.dcx().span_err(span, message);
                    }
                }
            }
        }
    }

    fn impl_edges(&self, impl_did: DefId) -> Edges {
        let tcx = self.checker.tcx;
        let mut edges = Edges::default();
        let own = tcx.impl_trait_ref(impl_did).unwrap().instantiate_identity();
        if !self.law_traits.contains(&own.def_id) {
            return edges;
        }
        let span = tcx.def_span(impl_did);
        let implied = mir_ty::elaborate::elaborate(tcx, [bound(tcx, own)]);
        let mut supertraits = self.law_refs(implied);
        supertraits.retain(|supertrait| *supertrait != own);
        self.add_evidence(impl_did, span, supertraits, &mut edges);

        let of_impl = tcx.impl_item_implementor_ids(impl_did);
        for item in tcx.associated_items(own.def_id).in_definition_order() {
            // The impl's definition, or the trait's read at the impl.
            let (def, container, env_of) = match of_impl.get(&item.def_id) {
                Some(&def) => (def, impl_did, def),
                None => (item.def_id, own.def_id, impl_did),
            };
            let args = mir_ty::GenericArgs::identity_for_item(tcx, def);
            let trait_args = args.rebase_onto(tcx, container, own.args);
            if is_named_type(item) {
                let bounds = self.type_law_refs(item.def_id, trait_args);
                if !bounds.is_empty() && !is_final(tcx, impl_did, item.def_id) {
                    let message = "an associated type that laws come with cannot be `default`: a \
                                   law may rest on it without saying which impl gives it";
                    tcx.dcx().span_err(tcx.def_span(def), message);
                    continue;
                }
                self.add_evidence(env_of, tcx.def_span(def), bounds, &mut edges);
            } else if self.checker.is_law(item.def_id) {
                let args = if def == env_of { args } else { trait_args };
                self.add_calls(def, env_of, args, &mut edges);
            }
        }
        self.add_specialized(impl_did, &mut edges);
        edges
    }

    fn add_specialized(&self, impl_did: DefId, edges: &mut Edges) {
        use rustc_infer::infer::TyCtxtInferExt as _;

        let tcx = self.checker.tcx;
        let env = mir_ty::TypingEnv::post_analysis(tcx, impl_did);
        let args = mir_ty::GenericArgs::identity_for_item(tcx, impl_did);
        let span = tcx.def_span(impl_did);
        for node in ancestors(tcx, impl_did).into_iter().flatten() {
            if node.is_from_trait() || node.def_id() == impl_did {
                continue;
            }
            let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(env);
            let args = rustc_trait_selection::traits::translate_args(
                &infcx, param_env, impl_did, args, node,
            );
            let reason = || (span, "it specializes that impl".to_owned());
            edges.entry(node.def_id()).or_insert_with(reason);
            let clauses = tcx.predicates_of(node.def_id()).instantiate(tcx, args);
            self.add_evidence(impl_did, span, self.law_refs(clauses.predicates), edges);
        }
    }

    /// The lemmas and laws `proof` calls, with the bounds they are called at. `args` are those of
    /// `proof` in the parameters of `owner`.
    fn add_calls(
        &self,
        proof: DefId,
        owner: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
        edges: &mut Edges,
    ) {
        let tcx = self.checker.tcx;
        let Some(calls) = proof.as_local().and_then(|proof| self.calls.get(&proof)) else {
            return;
        };
        for call in calls.lemmas.iter().chain(&calls.laws) {
            let args = mir_ty::EarlyBinder::bind(call.args).instantiate(tcx, args);
            let bounds = tcx.predicates_of(call.def_id).instantiate(tcx, args);
            self.add_evidence(owner, call.span, self.law_refs(bounds.predicates), edges);
        }
        for call in &calls.lemmas {
            let reason = || (call.span, "a proof calls it".to_owned());
            edges.entry(call.def_id).or_insert_with(reason);
        }
    }

    /// Adds an edge to each impl in rustc's evidence for `trait_refs` in the parameters of `owner`.
    fn add_evidence(
        &self,
        owner: DefId,
        span: Span,
        trait_refs: Vec<mir_ty::TraitRef<'tcx>>,
        edges: &mut Edges,
    ) {
        let tcx = self.checker.tcx;
        let env = mir_ty::TypingEnv::post_analysis(tcx, owner);
        let mut seen = HashSet::new();
        let mut open: Vec<_> = trait_refs.iter().map(|given| (*given, given)).collect();
        while let Some((trait_ref, given)) = open.pop() {
            let trait_ref = tcx.erase_regions(trait_ref);
            let trait_ref = tcx
                .try_normalize_erasing_regions(env, trait_ref)
                .unwrap_or(trait_ref);
            if !seen.insert(trait_ref) {
                continue;
            }
            let default_law = match selected_impl(tcx, env, trait_ref, owner) {
                SelectedImpl::WhereClause => continue,
                SelectedImpl::Impl(impl_did, args) => {
                    let default_law = self.default_law(impl_did);
                    if default_law.is_none() {
                        let reason = || (span, format!("it needs `{}`", bound(tcx, *given)));
                        edges.entry(impl_did).or_insert_with(reason);
                        let clauses = tcx.predicates_of(impl_did).instantiate(tcx, args);
                        let nested = self.law_refs(clauses.predicates);
                        open.extend(nested.into_iter().map(|nested| (nested, given)));
                        continue;
                    }
                    default_law
                }
                SelectedImpl::Unknown => None,
            };
            report_unknown_laws(tcx, span, trait_ref, default_law);
        }
    }

    /// The definition of a law at `impl_did` that an impl specializing it may replace.
    fn default_law(&self, impl_did: DefId) -> Option<DefId> {
        let tcx = self.checker.tcx;
        let trait_did = tcx.trait_id_of_impl(impl_did).unwrap();
        let items = tcx.associated_item_def_ids(trait_did).iter().copied();
        let mut laws = items.filter(|&item| self.checker.is_law(item));
        laws.find_map(|law| {
            let leaf = ancestors(tcx, impl_did).and_then(|nodes| nodes.leaf_def(tcx, law));
            match leaf {
                Some(leaf) if leaf.is_final() => None,
                Some(leaf) => Some(leaf.item.def_id),
                None => Some(law),
            }
        })
    }
}

/// Reports that a proof at `span` takes laws of `trait_ref` that no impl or where-clause settles:
/// none is selected, or the impl selected has the law `default_law`, which another may replace.
fn report_unknown_laws<'tcx>(
    tcx: TyCtxt<'tcx>,
    span: Span,
    trait_ref: mir_ty::TraitRef<'tcx>,
    default_law: Option<DefId>,
) {
    let needed = bound(tcx, trait_ref);
    let message = format!(
        "cannot tell which impl gives the laws of `{needed}`, which a law may rest on here"
    );
    let mut err = tcx.dcx().struct_span_err(span, message);
    let mut help = format!("state the bound `{needed}` on the impl or the lemma this is in");
    if let Some(law) = default_law {
        let note = "this proof is `default`: an impl that specializes this impl may have another";
        err.span_note(tcx.def_span(law), note);
        help += ", or leave `default` out of the law";
    }
    err.help(help);
    err.emit();
}

/// Reports the cycles that a depth-first search from `node` closes.
fn report_cycles(
    tcx: TyCtxt<'_>,
    graph: &FxIndexMap<DefId, Edges>,
    node: DefId,
    path: &mut Vec<DefId>,
    done: &mut HashSet<DefId>,
) {
    if let Some(start) = path.iter().position(|visited| *visited == node) {
        report_cycle(tcx, graph, &path[start..]);
    }
    if !done.insert(node) {
        return;
    }
    path.push(node);
    for &next in graph.get(&node).into_iter().flat_map(|edges| edges.keys()) {
        report_cycles(tcx, graph, next, path, done);
    }
    path.pop();
}

fn report_cycle(tcx: TyCtxt<'_>, graph: &FxIndexMap<DefId, Edges>, cycle: &[DefId]) {
    let name = |node: DefId| match tcx.def_kind(node) {
        DefKind::Impl { .. } => {
            let trait_ref = tcx.impl_trait_ref(node).unwrap().instantiate_identity();
            format!("the impl of `{}`", bound(tcx, trait_ref))
        }
        _ => format!("the lemma `{}`", tcx.item_name(node)),
    };
    let message = format!("a law may be proved by itself, through {}", name(cycle[0]));
    let mut err = tcx.dcx().struct_span_err(tcx.def_span(cycle[0]), message);
    for (index, &node) in cycle.iter().enumerate() {
        let next = cycle[(index + 1) % cycle.len()];
        let (span, reason) = &graph[&node][&next];
        let note = format!("{} rests on {}: {reason}", name(node), name(next));
        err.span_note(*span, note);
    }
    err.help(
        "leave the bound that leads back out of the trait, as a supertrait or on an associated \
         type, and state it where it is used, or prove the law without the lemma",
    );
    err.emit();
}
