//! Emitting a generic item's `#[thrust_macros::predicate]` at a concrete
//! instantiation.
//!
//! A predicate written in a generic impl is read once, with the impl's type
//! parameters standing as forall sorts, and defined as one `define-fun` over
//! those sorts. A forall sort is rigid in the solver's logic — it is one fixed
//! unknown sort, not a sort variable — so that definition cannot be applied
//! anywhere but the generic clauses it was read for. A call site that
//! instantiates the impl speaks of the instance's own sorts and needs its own
//! copy: the sorts become the instance's, the trait predicates reached through a
//! type parameter become the predicates of the impl the parameter was given, and
//! the pre/postcondition of a closure parameter becomes the contract of the
//! closure it was given.
//!
//! The body is the SMT-LIB2 string the source carries, so the rewriting is
//! textual. It splits in two: the predicate substitution happens here, where
//! trait selection can say what each reference resolves to, and the sort
//! substitution is handed to the emitter, which is the first place the datatype
//! naming is settled.

use std::collections::{HashMap, HashSet};

use rustc_middle::ty as mir_ty;
use rustc_span::def_id::DefId;

use crate::analyze;
use crate::chc::{self, ForallSortIdx};
use crate::refine;
use crate::rty;

/// Where a [`chc::ForallPred`] standing for a trait predicate came from, so that
/// an instantiation can resolve it.
#[derive(Debug, Clone, Copy)]
pub struct ForallPredOrigin<'tcx> {
    pub def_id: DefId,
    pub generic_args: mir_ty::GenericArgsRef<'tcx>,
}

/// One use of a trait predicate through a type parameter, whose trait's laws are
/// to be stated for that predicate.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PendingLaw<'tcx> {
    pred: chc::ForallPred,
    trait_def_id: DefId,
    generic_args: mir_ty::GenericArgsRef<'tcx>,
    owner_fn_id: DefId,
}

/// One predicate definition waiting to be emitted at an instantiation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct PendingPredInstance<'tcx> {
    pred_def_id: DefId,
    generic_args: mir_ty::GenericArgsRef<'tcx>,
    owner_fn_id: DefId,
}

impl<'tcx> analyze::Analyzer<'tcx> {
    /// Records that `pred` stands for `def_id` applied at `generic_args`, which
    /// are written in the analyzed item's own parameters.
    pub fn register_forall_pred_origin(
        &self,
        pred: chc::ForallPred,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) {
        // `<Option<U> as Tr>::f()` may be the only place an enum occurs, yet its sort is in the name.
        let type_builder = self.type_builder(self.def_ids(), owner_fn_id);
        self.register_enum_defs(generic_args.types(), type_builder);
        let trait_def_id = self
            .tcx()
            .opt_associated_item(def_id)
            .and_then(|item| item.trait_container(self.tcx()));
        if let Some(trait_def_id) = trait_def_id {
            if self.trait_laws.borrow().contains_key(&trait_def_id)
                && !opaque_by_specialization(self.tcx(), def_id, generic_args, owner_fn_id)
            {
                self.pending_laws.borrow_mut().push(PendingLaw {
                    pred: pred.clone(),
                    trait_def_id,
                    generic_args,
                    owner_fn_id,
                });
            }
        }
        self.forall_pred_origins.borrow_mut().insert(
            pred,
            ForallPredOrigin {
                def_id,
                generic_args,
            },
        );
    }

    /// Records that `law_def_id`, a function of the trait `trait_def_id`, is a
    /// `#[thrust::law]`.
    pub fn register_trait_law(&self, trait_def_id: DefId, law_def_id: DefId) {
        self.trait_laws
            .borrow_mut()
            .entry(trait_def_id)
            .or_default()
            .push(law_def_id);
    }

    /// States the laws of every trait predicate used through a type parameter.
    ///
    /// A law is a trait function without a body whose `requires` and `ensures`
    /// hold of every implementation: each implementation proves them with an
    /// empty body, and here they become premises of the clauses that depend on
    /// the trait's predicates at that type parameter. The law is read at the
    /// use's generic arguments, so its `Self::produces` resolves to the same
    /// forall predicate the clauses use, and closed under a `forall` over its
    /// parameters, so it holds in any clause it is added to.
    pub fn emit_pending_laws(&mut self) {
        let mut seen = HashSet::new();
        loop {
            let pending: Vec<_> = std::mem::take(&mut *self.pending_laws.borrow_mut());
            if pending.is_empty() {
                break;
            }
            for request in pending {
                if !seen.insert(request.clone()) {
                    continue;
                }
                self.emit_laws(request);
            }
        }
    }

    fn emit_laws(&mut self, request: PendingLaw<'tcx>) {
        let PendingLaw {
            pred,
            trait_def_id,
            generic_args,
            owner_fn_id,
        } = request;
        let laws = self
            .trait_laws
            .borrow()
            .get(&trait_def_id)
            .cloned()
            .unwrap_or_default();
        for law_def_id in laws {
            let Some(def_ty) = self.def_ty_with_args(law_def_id, generic_args, owner_fn_id) else {
                tracing::warn!(?law_def_id, ?generic_args, "law has no type at this use");
                continue;
            };
            let Some(fn_ty) = def_ty.ty.as_function() else {
                continue;
            };
            let mut vars: Vec<(chc::UserQuantifiedVarId, chc::Sort)> = fn_ty
                .params
                .iter_enumerated()
                .map(|(idx, param)| {
                    let name = format!("law_{} of {:?}", idx.index(), law_def_id);
                    let v = self.system.borrow_mut().new_named_user_quantified_var(name);
                    (v, param.ty.to_sort())
                })
                .collect();
            let args: Vec<chc::Term<chc::TermVarIdx>> = vars
                .iter()
                .map(|(v, sort)| chc::Term::UserQuantifiedVar(sort.clone(), *v))
                .collect();
            // A law variable ranges over the values its proof assumes of the parameter.
            let mut fresh = || {
                let name = format!("a part of a law parameter of {:?}", law_def_id);
                self.system.borrow_mut().new_named_user_quantified_var(name)
            };
            let mut parts = rty::PartVars {
                defs: &self.enum_defs,
                fresh: &mut fresh,
            };
            let mut pre = fn_ty.precondition_formula(&args, &mut parts);
            for (param, arg) in fn_ty.params.iter().zip(&args) {
                let payload = || {
                    let name = format!("law payload of {:?}", law_def_id);
                    self.system.borrow_mut().new_named_user_quantified_var(name)
                };
                if let Some((payloads, range)) =
                    rty::int_range_type_formula(&param.ty, arg.clone(), payload, &self.enum_defs)
                {
                    vars.extend(payloads);
                    pre = range.and(pre);
                }
            }
            let post = fn_ty.postcondition_formula(&args, chc::Term::tuple(vec![]));
            let mut law = chc::Formula::forall(vars, pre.implies(post));
            law.simplify();
            tracing::debug!(?pred, ?law_def_id, "law stated");
            self.system.borrow_mut().add_law(pred.clone(), law);
        }
    }

    /// The symbol a reference to `pred_def_id` at `generic_args` must use, and,
    /// when that is an instantiation of a generic item, a request to emit the
    /// matching definition.
    pub fn user_defined_pred_at_args(
        &self,
        pred_def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) -> chc::UserDefinedPred {
        let Some(instance) = self.pred_instance_sorts(pred_def_id, generic_args, owner_fn_id)
        else {
            if self.is_derived_predicate(pred_def_id) {
                // Its rules at a generic impl would have to be instantiated with the impl.
                self.tcx().dcx().span_fatal(
                    self.tcx().def_span(owner_fn_id),
                    "a derived predicate left undefined by a generic impl is not supported; \
                     define it in the impl",
                );
            }
            return refine::user_defined_pred(self.tcx(), pred_def_id);
        };
        self.pending_pred_instances
            .borrow_mut()
            .push(PendingPredInstance {
                pred_def_id,
                generic_args,
                owner_fn_id,
            });
        refine::user_defined_pred_at_instance(self.tcx(), pred_def_id, instance)
    }

    /// The sorts that identify this instantiation, or `None` when there is
    /// nothing to instantiate: the predicate is not one this crate defines, the
    /// declaring item takes no type parameters, or the arguments are the generic
    /// template's own.
    fn pred_instance_sorts(
        &self,
        pred_def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) -> Option<Vec<chc::Sort>> {
        use mir_ty::TypeVisitableExt as _;

        if pred_def_id.as_local().is_none() || generic_args.has_param() {
            return None;
        }
        let type_builder = self.type_builder(self.def_ids(), owner_fn_id);
        let sorts: Vec<_> = generic_args
            .types()
            .map(|ty| type_builder.build(ty).to_sort())
            .collect();
        if sorts.is_empty() {
            return None;
        }
        Some(sorts)
    }

    /// The trait items and generic arguments of the predicate instances waiting to be emitted.
    pub fn pending_pred_instance_requests(&self) -> Vec<(DefId, mir_ty::GenericArgsRef<'tcx>)> {
        self.pending_pred_instances
            .borrow()
            .iter()
            .map(|request| (request.pred_def_id, request.generic_args))
            .collect()
    }

    /// Emits every predicate definition requested during analysis, and every one
    /// those definitions request in turn.
    ///
    /// A definition is emitted after every instance its body refers to, since
    /// the solver reads a `define-fun` only against what precedes it: the
    /// requests are drained depth-first and each definition is pushed once its
    /// own requests are. Requests that do not depend on one another keep the
    /// order they were made in.
    pub fn emit_pending_pred_instances(&mut self) {
        let mut seen = HashSet::new();
        let mut in_progress = Vec::new();
        let pending: Vec<_> = std::mem::take(&mut *self.pending_pred_instances.borrow_mut());
        for request in pending {
            self.emit_pred_instance(request, &mut seen, &mut in_progress);
        }
        assert!(self.pending_pred_instances.borrow().is_empty());
    }

    fn emit_pred_instance(
        &mut self,
        request: PendingPredInstance<'tcx>,
        seen: &mut HashSet<PendingPredInstance<'tcx>>,
        in_progress: &mut Vec<chc::UserDefinedPred>,
    ) {
        let PendingPredInstance {
            pred_def_id,
            generic_args,
            owner_fn_id,
        } = request;
        let Some(instance) = self.pred_instance_sorts(pred_def_id, generic_args, owner_fn_id)
        else {
            return;
        };
        let symbol = refine::user_defined_pred_at_instance(self.tcx(), pred_def_id, instance);
        if let Some(start) = in_progress.iter().position(|s| s == &symbol) {
            let cycle: Vec<_> = in_progress[start..].iter().map(|s| s.to_string()).collect();
            panic!(
                "predicate instances refer to each other in a cycle, which no order of \
                 `define-fun`s can state: {} -> {symbol}",
                cycle.join(" -> "),
            );
        }
        if !seen.insert(request) || self.system.borrow().is_pred_defined(&symbol) {
            return;
        }

        let local_def_id = pred_def_id.expect_local();
        let derived = self.is_derived_predicate(pred_def_id);
        let mut analyzer = self.local_def_analyzer(local_def_id);
        analyzer.owner_fn_id(owner_fn_id).generic_args(generic_args);
        if derived {
            let sig = analyzer.predicate_signature();
            drop(analyzer);
            self.declare_derived_pred(symbol, sig, pred_def_id, generic_args, owner_fn_id);
            return;
        }
        let (sig, body) = analyzer.predicate_definition();
        drop(analyzer);

        let sort_subst = self.forall_sort_substitution(pred_def_id, generic_args, owner_fn_id);
        let body = self.substitute_forall_preds(&body, &sort_subst, generic_args, owner_fn_id);

        in_progress.push(symbol.clone());
        let referenced: Vec<_> = std::mem::take(&mut *self.pending_pred_instances.borrow_mut());
        for dependency in referenced {
            self.emit_pred_instance(dependency, seen, in_progress);
        }
        in_progress.pop();

        self.system.borrow_mut().push_pred_define_at_instance(
            symbol,
            sig,
            body,
            sort_subst.into_iter().collect(),
        );
    }

    /// Maps each forall sort the declaring item issued for one of its type
    /// parameters (or for a projection out of one) to the sort the
    /// instantiation gives it.
    fn forall_sort_substitution(
        &self,
        pred_def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) -> HashMap<ForallSortIdx, chc::Sort> {
        let tcx = self.tcx();
        let type_builder = self.type_builder(self.def_ids(), owner_fn_id);
        let args: Vec<_> = generic_args.types().collect();

        // The items whose parameters `pred_def_id` can see: its own and every
        // ancestor's.
        let mut owners = vec![pred_def_id];
        let mut cursor = pred_def_id;
        while let Some(parent) = tcx.opt_parent(cursor) {
            owners.push(parent);
            cursor = parent;
        }

        let entries: Vec<_> = self
            .type_params
            .borrow()
            .iter()
            .map(|(k, v)| (k.clone(), *v))
            .collect();

        let mut subst = HashMap::new();
        for (type_param, idx) in &entries {
            let analyze::TypeParam::GenericType {
                param_def_id,
                local_idx,
            } = type_param
            else {
                continue;
            };
            if !owners.contains(&tcx.parent(*param_def_id)) {
                continue;
            }
            let Some(arg) = args.get(*local_idx as usize) else {
                continue;
            };
            subst.insert(*idx, type_builder.build(*arg).to_sort());
        }
        // A projection's arguments are type parameters of the same item, so the
        // instantiation resolves it by normalizing it at the arguments above.
        for (type_param, idx) in &entries {
            let analyze::TypeParam::AssocType(def_id, alias_args, _) = type_param else {
                continue;
            };
            let mapped: Option<Vec<_>> = alias_args
                .iter()
                .map(|arg| match arg {
                    rty::Type::Param(p) => args.get(usize::from(p.type_param_index())).copied(),
                    _ => None,
                })
                .collect();
            let Some(mapped) = mapped else { continue };
            if mapped.is_empty() {
                continue;
            }
            let projection = mir_ty::Ty::new_projection(
                tcx,
                *def_id,
                tcx.mk_args_from_iter(mapped.into_iter().map(mir_ty::GenericArg::from)),
            );
            let Ok(normalized) = tcx.try_normalize_erasing_regions(
                mir_ty::TypingEnv::fully_monomorphized(),
                projection,
            ) else {
                continue;
            };
            if normalized == projection {
                continue;
            }
            subst.insert(*idx, type_builder.build(normalized).to_sort());
        }
        subst
    }

    /// Rewrites every [`chc::ForallPred`] reference in `body` to the predicate
    /// the instantiation resolves it to.
    fn substitute_forall_preds(
        &mut self,
        body: &str,
        sort_subst: &HashMap<ForallSortIdx, chc::Sort>,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) -> String {
        use crate::chc::format_context::format_forall_pred_name;

        let referenced: Vec<_> = self
            .system
            .borrow()
            .forall_preds()
            .map(|p| (p.clone(), format_forall_pred_name(p)))
            .filter(|(_, name)| body.contains(name.as_str()))
            .collect();

        let mut out = body.to_string();
        for (pred, name) in referenced {
            let target = self
                .resolve_forall_pred(&pred, sort_subst, generic_args, owner_fn_id)
                .unwrap_or_else(|| {
                    panic!(
                        "predicate body refers to {name}, which this instantiation \
                         gives no definition"
                    )
                });
            out = out.replace(name.as_str(), &target);
        }
        out
    }

    /// The function that a call of the predicate or logic function `def_id` at `args` in
    /// `owner_fn_id` stands for, or `None` where any impl's may be meant, as at a type parameter.
    ///
    /// rustc leaves a call open at a blanket impl that covers unsized types, since a `dyn Tr` has an
    /// implementation of `Tr` of its own (`resolve_associated_item` in `rustc_ty_utils`). There is
    /// no `dyn Tr` of a trait with such a function (`check_dyn_trait` in `basic_block`), so the impl
    /// is the one meant, as in Creusot (`TraitResolved::resolve_item`). Taken as open, the
    /// function would have the trait's laws, also in the check of the impl's own.
    pub fn resolve_formula_fn(
        &self,
        def_id: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) -> Option<mir_ty::Instance<'tcx>> {
        let tcx = self.tcx();
        if self.assumed_model_decides(args, owner_fn_id) {
            return None;
        }
        if let Some(instance) = self.resolve_named_fn(def_id, args, owner_fn_id) {
            return Some(instance);
        }
        let trait_def_id = tcx.trait_of_assoc(def_id)?;
        let args = tcx.erase_regions(args);
        let trait_ref = mir_ty::TraitRef::from_assoc(tcx, trait_def_id, args);
        let (typing_env, selected) = self.formula_impl(trait_ref, owner_fn_id);
        let SelectedImpl::Impl(impl_def_id, impl_args) = selected else {
            return None;
        };
        let (leaf, args) = item_at_impl(tcx, typing_env, def_id, args, (impl_def_id, impl_args))?;
        leaf.is_final()
            .then(|| mir_ty::Instance::new_raw(leaf.item.def_id, args))
    }

    /// The function that a formula of `owner_fn_id` names by `def_id` at `args`, as rustc resolves it,
    /// or `None` where it stays open.
    pub fn resolve_named_fn(
        &self,
        def_id: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) -> Option<mir_ty::Instance<'tcx>> {
        let tcx = self.tcx();
        if self.assumed_model_decides(args, owner_fn_id) {
            return None;
        }
        let typing_env = match tcx.trait_of_assoc(def_id) {
            Some(trait_def_id) => {
                let args = tcx.erase_regions(args);
                let trait_ref = mir_ty::TraitRef::from_assoc(tcx, trait_def_id, args);
                self.formula_impl(trait_ref, owner_fn_id).0
            }
            None => analyze::predicate_typing_env(tcx, owner_fn_id, self.def_ids().model_ty()),
        };
        // `<U as P>::Assoc` where only a model gives `U: P`: `try_resolve` would panic.
        tcx.try_normalize_erasing_regions(typing_env, tcx.erase_regions(args))
            .ok()?;
        mir_ty::Instance::try_resolve(tcx, typing_env, def_id, args).ok()?
    }

    /// Whether a type in `args` depends on the models assumed in a formula of `owner_fn_id`.
    fn assumed_model_decides(
        &self,
        args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) -> bool {
        let tcx = self.tcx();
        let owner_env = mir_ty::TypingEnv::post_analysis(tcx, owner_fn_id);
        let model_ty = self.def_ids().model_ty();
        let assuming_model = analyze::predicate_typing_env(tcx, owner_fn_id, model_ty);
        assumption_decides(tcx, args, owner_env, assuming_model)
    }

    /// What gives the items of `trait_ref` in a formula of `owner_fn_id`, with the environment it is
    /// selected in.
    ///
    /// `Model` is assumed of the type parameters, as in a formula's types, only where nothing is
    /// selected without. A type without a model may then have another impl, or give the impl other
    /// arguments, by an associated type of its own (`impl<U: P<Assoc = V>, V> R<U> for S`). So an impl
    /// selected this way is taken only if no other may apply ([`other_impl_may_apply`]) and the
    /// projections in its where-clauses hold without the assumption.
    fn formula_impl(
        &self,
        trait_ref: mir_ty::TraitRef<'tcx>,
        owner_fn_id: DefId,
    ) -> (mir_ty::TypingEnv<'tcx>, SelectedImpl<'tcx>) {
        let tcx = self.tcx();
        let owner_env = mir_ty::TypingEnv::post_analysis(tcx, owner_fn_id);
        let selected = selected_impl(tcx, owner_env, trait_ref, owner_fn_id);
        if !matches!(selected, SelectedImpl::Unknown) {
            return (owner_env, selected);
        }
        let model_ty = self.def_ids().model_ty();
        let assuming_model = analyze::predicate_typing_env(tcx, owner_fn_id, model_ty);
        let assumed = selected_impl(tcx, assuming_model, trait_ref, owner_fn_id);
        let SelectedImpl::Impl(impl_def_id, impl_args) = assumed else {
            return (assuming_model, assumed);
        };
        // A parameter of the impl that its header does not fix is fixed by a projection clause: rustc
        // refuses others (E0207).
        let decided = |clause: mir_ty::Clause<'tcx>| {
            clause.as_projection_clause().is_some_and(|projection| {
                let projection = tcx.instantiate_bound_regions_with_erased(projection);
                let projected = projection.projection_term.to_term(tcx);
                assumption_decides(tcx, projected, owner_env, assuming_model)
            })
        };
        let where_clauses = tcx.predicates_of(impl_def_id).instantiate(tcx, impl_args);
        if where_clauses.predicates.into_iter().any(decided)
            || other_impl_may_apply(tcx, trait_ref, impl_def_id)
        {
            return (owner_env, SelectedImpl::Unknown);
        }
        (assuming_model, assumed)
    }

    fn resolve_forall_pred(
        &mut self,
        pred: &chc::ForallPred,
        sort_subst: &HashMap<ForallSortIdx, chc::Sort>,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) -> Option<String> {
        let origin = self.forall_pred_origins.borrow().get(pred).copied();
        let Some(ForallPredOrigin {
            def_id,
            generic_args: pred_args,
        }) = origin
        else {
            return self.define_closure_contract(pred, sort_subst, generic_args, owner_fn_id);
        };
        let pred_args = mir_ty::EarlyBinder::bind(pred_args).instantiate(self.tcx(), generic_args);
        let instance = self.resolve_formula_fn(def_id, pred_args, owner_fn_id)?;
        Some(
            self.predicate_with_args(instance.def_id(), instance.args, owner_fn_id)
                .to_string(),
        )
    }

    /// Defines the pre/postcondition a closure type parameter stands for as the
    /// contract of the closure the instantiation gives it, and names it.
    fn define_closure_contract(
        &mut self,
        pred: &chc::ForallPred,
        sort_subst: &HashMap<ForallSortIdx, chc::Sort>,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) -> Option<String> {
        let part = if pred.inner().starts_with("q_pre_") {
            ClosureContractPart::Pre
        } else if pred.inner().starts_with("q_post_") {
            ClosureContractPart::Post
        } else if pred.inner().starts_with("q_hist_inv_") {
            ClosureContractPart::HistInv
        } else {
            return None;
        };
        let [chc::Sort::Forall(param_sort)] = pred.type_parameters() else {
            return None;
        };
        let local_idx = self.type_param_local_idx(*param_sort)?;
        let closure_ty = generic_args.types().nth(local_idx)?;
        let mir_ty::TyKind::Closure(closure_def_id, closure_args) = closure_ty.kind() else {
            return None;
        };
        let fn_ty = self.known_function_ty_with_args(
            *closure_def_id,
            self.tcx().mk_args(closure_args.as_closure().parent_args()),
            owner_fn_id,
        )?;

        // The definition takes the forall predicate's parameters read at this
        // instantiation, so it keeps the argument order and the `FnMut` upvars
        // pairing of whatever the body already passes.
        let subst = |idx| sort_subst.get(&idx).cloned();
        let params: Vec<chc::Sort> = pred
            .params()
            .iter()
            .map(|s| s.subst_forall(&subst))
            .collect();
        let symbol = chc::UserDefinedPred::at_instance(pred.inner().to_string(), params.clone());
        let name = symbol.to_string();
        if self.system.borrow().is_pred_defined(&symbol) {
            return Some(name);
        }

        let vars: rustc_index::IndexVec<chc::TermVarIdx, chc::Sort> =
            params.iter().cloned().collect();
        let terms: Vec<chc::Term<chc::TermVarIdx>> = vars.indices().map(chc::Term::var).collect();
        let receiver = |contract: &str| match final_state_sort(&params[0], &fn_ty) {
            Some(sort) => {
                let final_ = self
                    .system
                    .borrow_mut()
                    .new_named_user_quantified_var(format!(
                        "final state of a closure in its {contract}"
                    ));
                let final_term = chc::Term::UserQuantifiedVar(sort.clone(), final_);
                (
                    chc::Term::mut_(terms[0].clone(), final_term),
                    Some((final_, sort)),
                )
            }
            None => {
                let contract_sort = fn_ty.params[rty::FunctionParamIdx::from_usize(0)]
                    .ty
                    .to_sort();
                assert_eq!(
                    params[0], contract_sort,
                    "closure contract reads its upvars in an unexpected shape"
                );
                (terms[0].clone(), None)
            }
        };
        let mut fresh = || {
            self.system
                .borrow_mut()
                .new_named_user_quantified_var(format!("a part of a value in {name}"))
        };
        let mut parts = rty::PartVars {
            defs: &self.enum_defs,
            fresh: &mut fresh,
        };
        let formula = match part {
            ClosureContractPart::HistInv => {
                let [from, to] = terms.as_slice() else {
                    return None;
                };
                self.closure_hist_inv_definition(closure_ty, &params[0], from.clone(), to.clone())
            }
            ClosureContractPart::Post => {
                let (result, args) = terms.get(1..)?.split_last()?;
                let (receiver, final_state) = receiver("postcondition");
                let call_args: Vec<_> = std::iter::once(receiver)
                    .chain(args.iter().cloned())
                    .collect();
                fn_ty.once_postcondition_formula(
                    &call_args,
                    result.clone(),
                    final_state,
                    None,
                    &self
                        .type_builder(self.def_ids(), owner_fn_id)
                        .unresolved_by_drop(closure_ty),
                    &mut parts,
                )
            }
            ClosureContractPart::Pre => {
                let (receiver, final_state) = receiver("precondition");
                let call_args: Vec<_> = std::iter::once(receiver)
                    .chain(terms.get(1..)?.iter().cloned())
                    .collect();
                let pre = fn_ty.precondition_formula(&call_args, &mut parts);
                // The precondition of an `FnMut` closure is a property of its current state
                // (Creusot's `FnMut` precondition takes `self` by value), so it must hold
                // whatever final state the call through the `&mut` ends in.
                match final_state {
                    Some(var) => chc::Formula::forall(vec![var], pre),
                    None => pre,
                }
            }
        };

        tracing::debug!(?symbol, ?params, ?formula, "closure contract instantiated");

        self.system
            .borrow_mut()
            .push_pred_define_formula(symbol, vars, formula);
        Some(name)
    }

    fn type_param_local_idx(&self, sort_idx: ForallSortIdx) -> Option<usize> {
        self.type_params
            .borrow()
            .iter()
            .find_map(|(type_param, idx)| match type_param {
                analyze::TypeParam::GenericType { local_idx, .. } if *idx == sort_idx => {
                    Some(*local_idx as usize)
                }
                _ => None,
            })
    }
}

enum ClosureContractPart {
    Pre,
    Post,
    HistInv,
}

/// The sort of the closure state when the predicate declares the current state alone and the
/// contract takes it through a `&mut`: an `FnMut` precondition is declared over the current
/// state alone (see `pre_upvars_sort` in `refine::template`), and so is a contract at an
/// `FnOnce` bound given an `FnMut` closure.
fn final_state_sort(declared: &chc::Sort, fn_ty: &rty::FunctionType) -> Option<chc::Sort> {
    let contract_sort = fn_ty.params[rty::FunctionParamIdx::from_usize(0)]
        .ty
        .to_sort();
    (contract_sort == chc::Sort::mut_(declared.clone())).then(|| declared.clone())
}

/// The definition of the trait item `item` that the impl `impl_did` has at `impl_args`, its own, that
/// of an impl it specializes or the trait's default, at the arguments that stand for `args`, those
/// of the trait item.
fn item_at_impl<'tcx>(
    tcx: mir_ty::TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    item: DefId,
    args: mir_ty::GenericArgsRef<'tcx>,
    (impl_did, impl_args): (DefId, mir_ty::GenericArgsRef<'tcx>),
) -> Option<(
    rustc_middle::traits::specialization_graph::LeafDef,
    mir_ty::GenericArgsRef<'tcx>,
)> {
    use rustc_infer::infer::TyCtxtInferExt as _;

    let trait_did = tcx.trait_of_assoc(item)?;
    let ancestors = tcx.trait_def(trait_did).ancestors(tcx, impl_did).ok()?;
    let leaf = ancestors.leaf_def(tcx, item)?;
    let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(typing_env);
    let args = rustc_trait_selection::traits::translate_args(
        &infcx,
        param_env,
        impl_did,
        args.rebase_onto(tcx, trait_did, impl_args),
        leaf.defining_node,
    );
    Some((leaf, tcx.erase_regions(args)))
}

/// What gives the items of a trait at a trait reference.
pub enum SelectedImpl<'tcx> {
    /// This impl, at these arguments.
    Impl(DefId, mir_ty::GenericArgsRef<'tcx>),
    /// A where-clause: whichever impl the caller's type has.
    WhereClause,
    /// Neither, as at an ambiguity.
    Unknown,
}

/// What gives the items of `trait_ref` in `owner_fn_id`, whose environment is `typing_env`.
///
/// In a function of an impl, or an impl a law is checked at, the impl's own trait reference is given
/// by that impl. rustc prefers a where-clause, and a bound of the impl can imply the reference
/// (`impl<T: M> L for T` where `M: L`): the items would have the laws that are being proved.
pub fn selected_impl<'tcx>(
    tcx: mir_ty::TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    trait_ref: mir_ty::TraitRef<'tcx>,
    owner_fn_id: DefId,
) -> SelectedImpl<'tcx> {
    use rustc_middle::traits::ImplSource;

    let normalize = |trait_ref| {
        let trait_ref = tcx.erase_regions(trait_ref);
        tcx.try_normalize_erasing_regions(typing_env, trait_ref)
            .unwrap_or(trait_ref)
    };
    let trait_ref = normalize(trait_ref);
    let owner = tcx.typeck_root_def_id(owner_fn_id);
    let own_impl = match tcx.def_kind(owner) {
        rustc_hir::def::DefKind::Impl { .. } => Some(owner),
        _ => tcx.impl_of_assoc(owner),
    };
    if let Some(own_impl) = own_impl {
        let own = tcx.impl_trait_ref(own_impl);
        if own.is_some_and(|own| normalize(own.instantiate_identity()) == trait_ref) {
            let args = mir_ty::GenericArgs::identity_for_item(tcx, own_impl);
            return SelectedImpl::Impl(own_impl, tcx.erase_regions(args));
        }
    }
    match tcx.codegen_select_candidate(typing_env.as_query_input(trait_ref)) {
        Ok(ImplSource::UserDefined(data)) => SelectedImpl::Impl(data.impl_def_id, data.args),
        Ok(ImplSource::Param(_)) => SelectedImpl::WhereClause,
        _ => SelectedImpl::Unknown,
    }
}

/// Whether a type in `value` depends on what `assuming` assumes beyond `env`: `<U as P>::Assoc` where
/// it has a model of `U` and `P` an impl for the types with a model. A type without one may have
/// another impl of `P`.
///
/// rustc normalizes all of `value` in each environment, and "no" needs equal results. So there is no
/// form of type to know here, and none to miss: rustc's folder enters every type, constant and binder
/// (`for<'a> fn(<&'a U as P>::Assoc)`), and what it leaves as written cannot have chosen an impl,
/// since [`selected_impl`] selects at the type that the same normalization gives.
fn assumption_decides<'tcx, T>(
    tcx: mir_ty::TyCtxt<'tcx>,
    value: T,
    env: mir_ty::TypingEnv<'tcx>,
    assuming: mir_ty::TypingEnv<'tcx>,
) -> bool
where
    T: mir_ty::TypeFoldable<mir_ty::TyCtxt<'tcx>> + PartialEq + Copy,
{
    let written = tcx.erase_regions(value);
    // Nothing to compare.
    let Ok(assumed) = tcx.try_normalize_erasing_regions(assuming, written) else {
        return true;
    };
    // Where `env` does not give `U: P`, the type stays as it is written until an instance fills it in.
    let known = tcx.try_normalize_erasing_regions(env, written);
    known.unwrap_or(written) != assumed
}

/// Whether an impl of the trait other than `selected` may be the one of an instance of `trait_ref`,
/// whatever types its parameters and projections stand for: its header unifies, and rustc rules out
/// none of its bounds, as in the coherence check. rustc rules out too much where a type is `default`:
/// it is kept apart from its value until the types are concrete.
fn other_impl_may_apply<'tcx>(
    tcx: mir_ty::TyCtxt<'tcx>,
    trait_ref: mir_ty::TraitRef<'tcx>,
    selected: DefId,
) -> bool {
    use rustc_infer::infer::{DefineOpaqueTypes, TyCtxtInferExt as _};
    use rustc_infer::traits::{Obligation, ObligationCause};
    use rustc_trait_selection::traits::query::evaluate_obligation::InferCtxtExt as _;

    let infcx = tcx.infer_ctxt().build(mir_ty::TypingMode::PostAnalysis);
    let (cause, env) = (ObligationCause::dummy(), mir_ty::ParamEnv::empty());
    let trait_ref = open_types(&infcx, trait_ref);
    let default_type = std::cell::LazyCell::new(|| has_default_type(tcx));
    let may_apply = |impl_def_id: DefId| {
        let args = infcx.fresh_args_for_item(rustc_span::DUMMY_SP, impl_def_id);
        let header = tcx.impl_trait_ref(impl_def_id).unwrap();
        let header = open_types(&infcx, header.instantiate(tcx, args));
        let unified = infcx
            .at(&cause, env)
            .eq(DefineOpaqueTypes::No, trait_ref, header);
        let bounds = tcx.predicates_of(impl_def_id).instantiate(tcx, args);
        unified.is_ok()
            && bounds.predicates.into_iter().all(|bound| {
                let bound = open_types(&infcx, bound);
                infcx.predicate_may_hold(&Obligation::new(tcx, cause.clone(), env, bound))
                    || *default_type
            })
    };
    tcx.all_impls(trait_ref.def_id)
        .filter(|&impl_def_id| impl_def_id != selected)
        .any(|impl_def_id| infcx.probe(|_| may_apply(impl_def_id)))
}

/// Whether an impl of the crate or of one it uses marks an associated type `default` (`specialization`).
fn has_default_type(tcx: mir_ty::TyCtxt<'_>) -> bool {
    let local = tcx.all_local_trait_impls(()).values().flatten();
    let crates = tcx.crates(()).iter();
    let of_crates = crates.flat_map(|krate| tcx.trait_impls_in_crate(*krate));
    let mut impls = local.map(|did| did.to_def_id()).chain(of_crates.copied());
    impls.any(|impl_did| {
        let default_impl = tcx.defaultness(impl_did).is_default();
        let mut items = tcx.associated_items(impl_did).in_definition_order();
        items.any(|item| item.is_type() && (default_impl || item.defaultness(tcx).is_default()))
    })
}

/// `value` with an inference variable for each type and constant in it that says nothing of its
/// instances (a parameter, a projection) or that has a binder.
fn open_types<'tcx, T: mir_ty::TypeFoldable<mir_ty::TyCtxt<'tcx>>>(
    infcx: &rustc_infer::infer::InferCtxt<'tcx>,
    value: T,
) -> T {
    use mir_ty::{ConstKind, TyKind};

    let tcx = infcx.tcx;
    tcx.erase_regions(value)
        .fold_with(&mut mir_ty::BottomUpFolder {
            tcx,
            ty_op: |ty| match ty.kind() {
                TyKind::Param(_)
                | TyKind::Alias(..)
                | TyKind::FnPtr(..)
                | TyKind::UnsafeBinder(_)
                | TyKind::Dynamic(..) => infcx.next_ty_var(rustc_span::DUMMY_SP),
                _ => ty,
            },
            lt_op: |region| region,
            ct_op: |ct| match ct.kind() {
                ConstKind::Value(_) | ConstKind::Infer(_) => ct,
                _ => infcx.next_const_var(rustc_span::DUMMY_SP),
            },
        })
}

/// The associated type `item` at `args` as the impl selected there defines it, not normalized:
/// `(<A as Model>::Ty, <B as Model>::Ty)` for `<(A, B) as Model>::Ty`.
pub fn assoc_ty_in_impl<'tcx>(
    tcx: mir_ty::TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    item: DefId,
    args: mir_ty::GenericArgsRef<'tcx>,
    owner_fn_id: DefId,
) -> Option<mir_ty::Ty<'tcx>> {
    let trait_ref = mir_ty::TraitRef::new_from_args(tcx, tcx.trait_of_assoc(item)?, args);
    let SelectedImpl::Impl(impl_did, impl_args) =
        selected_impl(tcx, typing_env, trait_ref, owner_fn_id)
    else {
        return None;
    };
    let (leaf, args) = item_at_impl(tcx, typing_env, item, args, (impl_did, impl_args))?;
    Some(tcx.type_of(leaf.item.def_id).instantiate(tcx, args))
}

/// Whether the trait item `def_id` stands for no body at `generic_args`, in the parameters of
/// `owner_fn_id`, only because an impl marks it `default` (`specialization`): an impl, not a
/// where-clause, is selected there, and the item it takes is marked `default` in an impl. Such
/// an item takes no laws: the proof of a law over it, which every override takes, is checked at
/// these arguments with the item opaque, so assuming the law there would assume what that proof
/// is to show. Where a where-clause is selected, the item stands for every impl, as at a type
/// parameter, and takes the laws each impl proves.
///
/// For an item some impl marks `default`, and in a lemma or a law's proof for every item, an outcome
/// of selection other than these two (an ambiguity, an impl that may need a model the parameter
/// lacks) also takes no laws. A proof that took them would rest on the law of an impl that nothing
/// it calls or bounds names, which [`analyze::lemma::check_law_cycles`] could not follow.
fn opaque_by_specialization<'tcx>(
    tcx: mir_ty::TyCtxt<'tcx>,
    def_id: DefId,
    generic_args: mir_ty::GenericArgsRef<'tcx>,
    owner_fn_id: DefId,
) -> bool {
    let Some(trait_def_id) = tcx.trait_of_assoc(def_id) else {
        return false;
    };
    let owner = tcx.typeck_root_def_id(owner_fn_id);
    // A law's proof that an impl inherits is checked in the impl itself.
    let of_impl = matches!(tcx.def_kind(owner), rustc_hir::def::DefKind::Impl { .. });
    let in_proof = of_impl || analyze::lemma::is_proof(tcx, owner);
    if !in_proof && !marked_default_in_some_impl(tcx, trait_def_id, def_id) {
        return false;
    }
    let trait_args = generic_args.truncate_to(tcx, tcx.generics_of(trait_def_id));
    let trait_ref = mir_ty::TraitRef::new(tcx, trait_def_id, trait_args);
    let typing_env = mir_ty::TypingEnv::post_analysis(tcx, owner_fn_id);
    let impl_def_id = match selected_impl(tcx, typing_env, trait_ref, owner_fn_id) {
        SelectedImpl::Impl(impl_def_id, _) => impl_def_id,
        SelectedImpl::WhereClause => return false,
        SelectedImpl::Unknown => return true,
    };
    let Ok(ancestors) = tcx.trait_def(trait_def_id).ancestors(tcx, impl_def_id) else {
        return true;
    };
    ancestors
        .leaf_def(tcx, def_id)
        .is_none_or(|leaf| !leaf.defining_node.is_from_trait() && !leaf.is_final())
}

/// Whether an impl of `trait_def_id` marks its definition of the trait item `item` `default`,
/// itself or as an item of a `default impl`.
fn marked_default_in_some_impl(tcx: mir_ty::TyCtxt<'_>, trait_def_id: DefId, item: DefId) -> bool {
    tcx.all_impls(trait_def_id).any(|impl_def_id| {
        tcx.impl_item_implementor_ids(impl_def_id)
            .get(&item)
            .is_some_and(|impl_item| {
                tcx.defaultness(*impl_item).is_default()
                    || tcx.defaultness(impl_def_id).is_default()
            })
    })
}
