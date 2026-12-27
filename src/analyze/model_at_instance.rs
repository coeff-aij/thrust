//! Whether the check of a generic body over its type parameters covers its use at an instance, when
//! a type of its values, or one that a formula names, has another `Model` there: `W<X>` at
//! `X = Number`, when a `Model` is written for `W<Number>` alone. The use takes a value to have what
//! that model states, such as the range of an integer, and the contracts there to speak of it, or of
//! every value of the type.

use std::collections::HashSet;
use std::rc::Rc;

use rustc_hir::lang_items::LangItem;
use rustc_middle::mir::{self, visit::Visitor};
use rustc_middle::ty::{self as mir_ty, TyCtxt};
use rustc_span::def_id::{DefId, LocalDefId};
use rustc_span::sym;

use crate::analyze::{derive, Analyzer, DefTy, Reach};
use crate::refine::TypeBuilder;
use crate::rty;

mod error;
mod formula_tys;
use formula_tys::FormulaTys;

/// A function or a closure at its generic arguments.
type FnAt<'tcx> = (DefId, mir_ty::GenericArgsRef<'tcx>);

/// The type of a value that passes between a generic body and code that has it at the instance.
struct PassedTy<'tcx> {
    ty: mir_ty::Ty<'tcx>,
    /// Whether the body gives the value, so that it owes the facts the code takes of it. A value
    /// it only takes has at least the facts the body knows.
    is_given: bool,
    /// Whether a formula there may speak of the value.
    is_spoken_of: bool,
}

/// What the calls of a generic body pass to code that has it at the instance, and rely on.
#[derive(Default)]
struct Passed<'tcx> {
    tys: Vec<PassedTy<'tcx>>,
    /// The functions whose contracts the body relies on, whatever code they run.
    fns: Vec<FnAt<'tcx>>,
}

/// A type of a generic function with another model at an instance than over its type parameters.
#[derive(Clone, Copy)]
struct OtherModel<'tcx> {
    /// The type over the type parameters.
    ty: mir_ty::Ty<'tcx>,
    /// Whether a formula names it, rather than a value having it.
    is_in_formula: bool,
}

/// Whether `ty` holds or refers to a value of one of `adts`, or a function pointer that takes or
/// gives one.
fn holds_adt<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    ty: mir_ty::Ty<'tcx>,
    adts: &HashSet<DefId>,
) -> bool {
    super::reaches(tcx, typing_env, ty, |ty| {
        let is_found = match ty.kind() {
            mir_ty::TyKind::Adt(adt, _) => adts.contains(&adt.did()),
            mir_ty::TyKind::FnPtr(sig, header) => {
                let sig = tcx.instantiate_bound_regions_with_erased(sig.with(*header));
                let mut tys = sig.inputs_and_output.iter();
                tys.any(|ty| holds_adt(tcx, typing_env, ty, adts))
            }
            _ => false,
        };
        if is_found {
            Reach::Found
        } else {
            Reach::Parts
        }
    })
}

/// Whether a function that takes a value of `ty` may give a value back through it.
fn may_be_written_through<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    ty: mir_ty::Ty<'tcx>,
) -> bool {
    super::reaches(tcx, typing_env, ty, |ty| {
        let is_written = match ty.kind() {
            mir_ty::TyKind::Ref(_, _, mutability) => mutability.is_mut(),
            mir_ty::TyKind::Adt(adt, _) => adt.is_unsafe_cell(),
            kind => matches!(kind, mir_ty::TyKind::RawPtr(..)),
        };
        if is_written {
            Reach::Found
        } else {
            Reach::Parts
        }
    })
}

/// The functions and closures that a body names as values, not to call them there, each at its
/// generic arguments over the body's parameters.
struct FnValues<'tcx>(Vec<FnAt<'tcx>>);

impl<'tcx> FnValues<'tcx> {
    fn of(body: &mir::Body<'tcx>) -> Vec<FnAt<'tcx>> {
        let mut values = FnValues(Vec::new());
        values.visit_body(body);
        values.0
    }
}

impl<'tcx> Visitor<'tcx> for FnValues<'tcx> {
    fn visit_const_operand(&mut self, operand: &mir::ConstOperand<'tcx>, _: mir::Location) {
        if let mir_ty::TyKind::FnDef(def_id, args) | mir_ty::TyKind::Closure(def_id, args) =
            *operand.const_.ty().kind()
        {
            self.0.push((def_id, args));
        }
    }

    fn visit_rvalue(&mut self, rvalue: &mir::Rvalue<'tcx>, location: mir::Location) {
        if let mir::Rvalue::Aggregate(kind, _) = rvalue {
            if let mir::AggregateKind::Closure(def_id, args) = **kind {
                self.0.push((def_id, args));
            }
        }
        self.super_rvalue(rvalue, location);
    }

    fn visit_terminator(&mut self, terminator: &mir::Terminator<'tcx>, location: mir::Location) {
        let mir::TerminatorKind::Call { args, .. } = &terminator.kind else {
            return self.super_terminator(terminator, location);
        };
        for arg in args {
            self.visit_operand(&arg.node, location);
        }
    }
}

impl<'tcx> Analyzer<'tcx> {
    /// Whether the check of the body of the generic `def_id` over its type parameters does not
    /// cover its use at `generic_args`, because a type has another model there: that of a value
    /// that passes between the body and code of the instance, or one that a formula names of the
    /// function's contract or of one its body relies on. That code is
    /// - a user of its contract, which has the values of its signature;
    /// - what a call in the body may run that the instance chooses, with the values of the call
    ///   ([`Self::passed_in_calls`]).
    ///
    /// The types are compared as the logic has them
    /// ([`crate::refine::TypeBuilder::build_at_instance`]). A generic function that the body calls
    /// is asked itself at its instance ([`Self::is_checked_at_instance`]), and so is the trust in a
    /// derived `Default`.
    pub(super) fn has_other_model_at_instance(
        &self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> bool {
        self.other_model_at_instance(def_id, generic_args, caller_def_id)
            .is_some()
    }

    /// The first type for which [`Self::has_other_model_at_instance`] holds.
    fn other_model_at_instance(
        &self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> Option<OtherModel<'tcx>> {
        if !def_id.is_local() || !self.tcx.is_mir_available(def_id) {
            return None;
        }
        let other = |is_in_formula| move |ty| OtherModel { ty, is_in_formula };
        let passed = self.passed_with_other_model(def_id, generic_args, caller_def_id);
        passed.map(other(false)).or_else(|| {
            let named = self.named_with_other_model(def_id, generic_args, caller_def_id);
            named.map(other(true))
        })
    }

    /// Whether [`Self::has_other_model_at_instance`] may hold of a function.
    pub(super) fn may_have_other_model_at_instance(&self) -> bool {
        !self.adts_with_model_of_some_instances().is_empty() || self.has_impl_of_some_instances()
    }

    /// A type that a formula names and that has another model at the instance. A quantifier ranges
    /// over the values of its type, so a model that states more or less is another one, too. The
    /// contract of a trusted function is taken as it is at each instance. No code at the instance
    /// reads a formula over a type that the logic has none for; where it has none for the type as
    /// the body knows it only, the two differ.
    fn named_with_other_model(
        &self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> Option<mir_ty::Ty<'tcx>> {
        if self.is_trusted_body(def_id) {
            return None;
        }
        let checked_at = self.type_builder(self.def_ids(), def_id);
        let used_at = self.type_builder(self.def_ids(), caller_def_id);
        let is_other = |named: &mir_ty::Ty<'tcx>| {
            let ty = used_at.instantiate(*named, generic_args);
            let Some(used) = used_at.build_if_supported(ty) else {
                return false;
            };
            let checked = checked_at.build_at_instance_if_supported(*named, generic_args, &used_at);
            checked.is_none_or(|checked| {
                checked.to_sort() != used.to_sort()
                    || !self.meets_model(&checked, ty, &used, &used_at)
                    || !self.meets_model(&used, ty, &checked, &used_at)
            })
        };
        let tys = self.tys_in_formulas(def_id);
        tys.iter().copied().find(is_other)
    }

    /// The types over the type parameters of `def_id` that the formulas name of its contract and of
    /// those its body relies on, where an impl of `Model` in the crate may apply to them or to a
    /// part, or a part is an associated type that rustc does not resolve there.
    fn tys_in_formulas(&self, def_id: DefId) -> Rc<[mir_ty::Ty<'tcx>]> {
        if !self.has_impl_of_some_instances() {
            return Rc::default();
        }
        if let Some(tys) = self.tys_in_formulas.borrow().get(&def_id) {
            return Rc::clone(tys);
        }
        let tcx = self.tcx;
        let typing_env = mir_ty::TypingEnv::post_analysis(tcx, def_id);
        let identity = mir_ty::GenericArgs::identity_for_item(tcx, def_id);
        let mut fns = self.passed_in_calls((def_id, identity), typing_env).fns;
        fns.push((def_id, identity));
        let tys = FormulaTys::of_contracts(self, def_id, fns);
        let has_model_impl = |ty| {
            super::reaches(tcx, typing_env, ty, |ty| {
                if self.may_have_written_model(ty) {
                    Reach::Found
                } else {
                    Reach::Parts
                }
            })
        };
        let tys: Rc<[_]> = tys.into_iter().filter(|ty| has_model_impl(*ty)).collect();
        let mut known = self.tys_in_formulas.borrow_mut();
        Rc::clone(known.entry(def_id).or_insert(tys))
    }

    /// Whether an impl of `Model` other than those of std.rs may be for `ty`, by its outermost type.
    fn may_have_written_model(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        let mut is_found = false;
        if let Some(model_trait) = self.model_trait() {
            self.tcx
                .for_each_relevant_impl(model_trait, ty, |impl_def_id| {
                    is_found |= !self.is_impl_of_std(impl_def_id);
                });
        }
        is_found
    }

    fn is_impl_of_std(&self, impl_def_id: DefId) -> bool {
        let impl_def_id = impl_def_id.as_local();
        impl_def_id.is_some_and(|impl_def_id| super::is_injected_std(self.tcx, impl_def_id))
    }

    /// Whether an impl of the crate that has an associated type, as those of `Model` have, is for
    /// types with arguments or for a type parameter. Without one, a type over type parameters has
    /// the same model at every instance: the impls of std.rs hold of all.
    fn has_impl_of_some_instances(&self) -> bool {
        let tcx = self.tcx;
        let is_of_some_instances = |impl_def_id: LocalDefId| {
            let items = tcx.associated_items(impl_def_id);
            let header = tcx.impl_trait_ref(impl_def_id);
            let mut tys = header
                .into_iter()
                .flat_map(|header| header.skip_binder().args.types());
            items.in_definition_order().any(|item| item.is_type())
                && tys.any(|ty| {
                    matches!(ty.kind(), mir_ty::TyKind::Param(_)) || ty.walk().nth(1).is_some()
                })
                && !super::is_injected_std(tcx, impl_def_id)
        };
        *self.has_impl_of_some_instances.get_or_init(|| {
            let mut impls = tcx.all_local_trait_impls(()).values().flatten();
            impls.any(|impl_def_id| is_of_some_instances(*impl_def_id))
        })
    }

    /// The type of a value that passes between the body and code of the instance
    /// ([`Self::has_other_model_at_instance`]), if it has another model there. A value the body
    /// gives must meet the model it is taken at ([`Self::meets_model`]). A value of a model of
    /// another form is covered only when no formula speaks of it, as nothing relates it to the
    /// value the body made.
    fn passed_with_other_model(
        &self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> Option<mir_ty::Ty<'tcx>> {
        let tcx = self.tcx;
        let adts = self.adts_with_model_of_some_instances();
        if adts.is_empty() {
            return None;
        }
        let used_at = self.type_builder(self.def_ids(), caller_def_id);
        let derived_trait = derive::derived_trait(tcx, def_id);
        if derived_trait == Some(sym::Default) {
            let derived = tcx.type_of(tcx.parent(def_id)).skip_binder();
            let ty = used_at.instantiate(derived, generic_args);
            let is_given = derive::gives_its_model(self, &used_at, ty, def_id);
            return (!is_given).then_some(derived);
        }
        let checked_at = self.type_builder(self.def_ids(), def_id);
        let typing_env = mir_ty::TypingEnv::post_analysis(tcx, def_id);
        let is_other = |passed: &PassedTy<'tcx>| {
            if !holds_adt(tcx, typing_env, passed.ty, adts) {
                return false;
            }
            let checked = checked_at.build_at_instance(passed.ty, generic_args, &used_at);
            let ty = used_at.instantiate(passed.ty, generic_args);
            let used = used_at.build(ty).ty;
            (passed.is_given && !self.meets_model(&checked, ty, &used, &used_at))
                || (passed.is_spoken_of && checked.to_sort() != used.to_sort())
        };

        let is_trusted = derive::is_trusted(self, &checked_at, def_id);
        // The fields of a derived clone have the models of the original's. A model of their form
        // is made of these; one of another form may depend on more of a field, which the clone has
        // when it is a copy.
        if is_trusted && derived_trait == Some(sym::Clone) {
            let derived = tcx.type_of(tcx.parent(def_id)).skip_binder();
            let checked = checked_at.build_at_instance(derived, generic_args, &used_at);
            let ty = used_at.instantiate(derived, generic_args);
            let is_same_form = checked.to_sort() == used_at.build(ty).ty.to_sort();
            let typing_env = mir_ty::TypingEnv::post_analysis(tcx, caller_def_id);
            let is_other = !is_same_form && !derive::clone_copies(tcx, typing_env, ty);
            return is_other.then_some(derived);
        }
        let identity = mir_ty::GenericArgs::identity_for_item(tcx, def_id);
        let signature = self.tys_of_signature((def_id, identity), typing_env);
        if let Some(passed) = signature.iter().find(|passed| is_other(passed)) {
            return Some(passed.ty);
        }
        // A derived method calls the method of its trait of each field, which is checked at the
        // field's type (`local_def::Analyzer::check_derived_field_impls`).
        if is_trusted {
            return None;
        }
        let passed = self.passed_in_calls((def_id, identity), typing_env).tys;
        let other = passed.iter().find(|passed| is_other(passed));
        other.map(|passed| passed.ty)
    }

    /// [`rty::has_facts_of`] of `got` and `model`, the type of `ty` as `type_builder` builds it.
    pub(super) fn meets_model(
        &self,
        got: &rty::Type<rty::Closed>,
        ty: mir_ty::Ty<'tcx>,
        model: &rty::Type<rty::Closed>,
        type_builder: &TypeBuilder<'tcx>,
    ) -> bool {
        self.register_enum_defs([ty], type_builder.clone());
        rty::has_facts_of(got, model, Some(&self.enum_defs))
    }

    /// The types of the parameters and the result of `function`, which gives its result and what it
    /// writes through a parameter.
    fn tys_of_signature(
        &self,
        (def_id, args): FnAt<'tcx>,
        typing_env: mir_ty::TypingEnv<'tcx>,
    ) -> Vec<PassedTy<'tcx>> {
        let is_spoken_of = self.contract_has_formula(def_id);
        let body = self.tcx.optimized_mir(def_id);
        let locals = body.local_decls.iter_enumerated().take(body.arg_count + 1);
        let passed = locals.map(|(local, decl)| {
            let ty = mir_ty::EarlyBinder::bind(decl.ty).instantiate(self.tcx, args);
            let ty = super::normalize(self.tcx, typing_env, ty);
            let is_given =
                local == mir::RETURN_PLACE || may_be_written_through(self.tcx, typing_env, ty);
            PassedTy {
                ty,
                is_given,
                is_spoken_of,
            }
        });
        passed.collect()
    }

    /// The types, over the parameters `typing_env` is of, of the values that `function` passes in
    /// calls to code the instance may choose, and the functions it calls or uses as a value. What
    /// any of these does may depend on the instance where it is trusted, as the result of
    /// `size_of` does, and the body relies on what its contract says there. The closures and the
    /// functions without a contract that are analyzed as a part of it are looked into, too. A
    /// closure or a function used as a value gives its result to such code. A value moved into any
    /// function may be dropped there, which runs its destructors.
    fn passed_in_calls(
        &self,
        function: FnAt<'tcx>,
        typing_env: mir_ty::TypingEnv<'tcx>,
    ) -> Passed<'tcx> {
        use mir_ty::TypeVisitableExt as _;

        let tcx = self.tcx;
        let mut passed = Passed::default();
        let mut seen = HashSet::from([function]);
        let mut to_visit = vec![function];
        while let Some((def_id, args)) = to_visit.pop() {
            let mut body = tcx.optimized_mir(def_id).clone();
            super::mem_drop::replace_calls(tcx, &mut body);
            let body = &body;
            let at_args = |ty: mir_ty::Ty<'tcx>| {
                let ty = mir_ty::EarlyBinder::bind(ty).instantiate(tcx, args);
                super::normalize(tcx, typing_env, ty)
            };
            let mut visit = |function: FnAt<'tcx>| {
                if function.1.has_param() && seen.insert(function) {
                    to_visit.push(function);
                }
            };
            for (def_id, value_args) in FnValues::of(body) {
                let value_args = mir_ty::EarlyBinder::bind(value_args).instantiate(tcx, args);
                let value_args = super::normalize(tcx, typing_env, value_args);
                passed.fns.push((def_id, value_args));
                if let Some(value) = self.callee_in_body((def_id, value_args), typing_env) {
                    passed.tys.extend(self.tys_of_signature(value, typing_env));
                    visit(value);
                }
            }
            // A callee analyzed as a part of the body is looked into, and passes its values itself.
            let mut may_run_code_of_instance = |callee: FnAt<'tcx>| {
                if let Some(callee) = self.callee_in_body(callee, typing_env) {
                    visit(callee);
                    return false;
                }
                self.has_bound_besides_model(callee.0, callee.1) || self.takes_code(callee)
            };
            let given = |ty, callee: Option<DefId>| PassedTy {
                ty,
                is_given: true,
                // A function pointer that is a value of the body states no contract.
                is_spoken_of: callee.is_some_and(|callee| self.contract_has_formula(callee)),
            };
            for block in body.basic_blocks.iter() {
                let (taken, call) = match &block.terminator().kind {
                    mir::TerminatorKind::Drop { place, .. } => {
                        (vec![at_args(place.ty(body, tcx).ty)], None)
                    }
                    mir::TerminatorKind::Call {
                        func,
                        args,
                        destination,
                        ..
                    } => {
                        let args = args.iter().map(|arg| at_args(arg.node.ty(body, tcx)));
                        (args.collect(), Some((func, destination)))
                    }
                    _ => continue,
                };
                for ty in &taken {
                    for destructor in self.destructors_run(*ty, typing_env) {
                        passed.fns.push(destructor);
                        if may_run_code_of_instance(destructor) {
                            passed.tys.push(given(*ty, Some(destructor.0)));
                        }
                    }
                }
                let Some((func, destination)) = call else {
                    continue;
                };
                let callee = match *at_args(func.ty(body, tcx)).kind() {
                    mir_ty::TyKind::FnDef(def_id, args) => Some((def_id, args)),
                    _ => None,
                };
                passed.fns.extend(callee);
                if callee.is_some_and(|callee| !may_run_code_of_instance(callee)) {
                    continue;
                }
                let callee = callee.map(|(def_id, _)| def_id);
                passed
                    .tys
                    .extend(taken.into_iter().map(|ty| given(ty, callee)));
                let ty = at_args(destination.ty(body, tcx).ty);
                passed.tys.push(PassedTy {
                    is_given: may_be_written_through(tcx, typing_env, ty),
                    ..given(ty, callee)
                });
            }
        }
        passed
    }

    /// The destructors of the crate that a function which takes or drops a value of `ty` may run.
    /// One that borrows a value drops it only where it writes another in its place.
    fn destructors_run(
        &self,
        ty: mir_ty::Ty<'tcx>,
        typing_env: mir_ty::TypingEnv<'tcx>,
    ) -> Vec<FnAt<'tcx>> {
        let mut destructors = Vec::new();
        super::reaches(self.tcx, typing_env, ty, |ty| match ty.kind() {
            mir_ty::TyKind::Ref(_, lent, mir_ty::Mutability::Not)
                if !may_be_written_through(self.tcx, typing_env, *lent) =>
            {
                Reach::Stop
            }
            // A `Drop` impl has the generics of its ADT, so the ADT's arguments instantiate it.
            mir_ty::TyKind::Adt(_, args) => {
                destructors.extend(super::local_destructor(self.tcx, ty).map(|dtor| (dtor, *args)));
                Reach::Parts
            }
            _ => Reach::Parts,
        });
        destructors
    }

    /// The function or closure that a call of `function` runs at every instance, when its body is
    /// analyzed as a part of the functions that call it. The body of a trait method that the
    /// instance may override is none.
    fn callee_in_body(
        &self,
        (def_id, args): FnAt<'tcx>,
        typing_env: mir_ty::TypingEnv<'tcx>,
    ) -> Option<FnAt<'tcx>> {
        let callee = super::resolved_callee(self.tcx, typing_env, def_id, args)?;
        let callee = (callee.def_id(), callee.args);
        self.is_analyzed_in_caller(callee.0).then_some(callee)
    }

    /// Whether `function` takes a function pointer or a trait object that may run code of the
    /// instance on values of the type parameters: one that names a parameter of the function.
    fn takes_code(&self, (def_id, args): FnAt<'tcx>) -> bool {
        use mir_ty::TypeVisitableExt as _;

        let tcx = self.tcx;
        let typing_env = mir_ty::TypingEnv::post_analysis(tcx, def_id);
        let sig = tcx.fn_sig(def_id).instantiate_identity();
        let sig = tcx.instantiate_bound_regions_with_erased(sig);
        args.has_param()
            && sig.inputs().iter().any(|ty| {
                super::reaches(tcx, typing_env, *ty, |ty| match ty.kind() {
                    mir_ty::TyKind::FnPtr(..) | mir_ty::TyKind::Dynamic(..) if ty.has_param() => {
                        Reach::Found
                    }
                    _ => Reach::Parts,
                })
            })
    }

    /// Whether the body of `def_id` is analyzed as a part of the functions that call it: a closure,
    /// and a function whose contract is inferred or taken at each instance.
    fn is_analyzed_in_caller(&self, def_id: DefId) -> bool {
        if !def_id.is_local() || !self.tcx.is_mir_available(def_id) {
            return false;
        }
        if self.tcx.is_closure_like(def_id) {
            return true;
        }
        match self.defs.get(&def_id) {
            Some(DefTy::Generic(generic)) => generic.rty.as_ref().is_none_or(|rty| {
                let reach = self.pred_var_reach(rty);
                reach.found || reach.undefined
            }),
            Some(DefTy::Deferred(specs)) => specs.iter().any(|spec| spec.mode.should_analyze()),
            Some(DefTy::Concrete(..)) | None => false,
        }
    }

    /// Whether the contract of `def_id` over its type parameters states anything. That of a method
    /// without a body is known only where it is `#[thrust::callable]`.
    fn contract_has_formula(&self, def_id: DefId) -> bool {
        let Some(rty) = self.concrete_def_ty(def_id) else {
            let callable = super::annot::callable_path();
            return !super::annot::has_thrust_attr(self.tcx, def_id, &callable);
        };
        let ty = rty.ty.as_function().expect("a function type");
        ty.ret.has_refinement() || ty.params.iter().any(rty::RefinedType::has_refinement)
    }

    fn model_trait(&self) -> Option<DefId> {
        let model_ty = self.def_ids().model_ty()?;
        Some(self.tcx.parent(model_ty))
    }

    /// Whether a bound of `def_id` at `args` says more of a type that names a parameter than that
    /// it has a `Model`.
    fn has_bound_besides_model(&self, def_id: DefId, args: mir_ty::GenericArgsRef<'tcx>) -> bool {
        use mir_ty::TypeVisitableExt as _;

        let tcx = self.tcx;
        let model_trait = self.model_trait();
        let says_no_more = |trait_def_id| {
            Some(trait_def_id) == model_trait
                || matches!(
                    tcx.as_lang_item(trait_def_id),
                    Some(LangItem::Sized | LangItem::MetaSized | LangItem::PointeeSized)
                )
        };
        let bounds = tcx.predicates_of(def_id).instantiate(tcx, args);
        bounds.predicates.into_iter().any(|bound| {
            let trait_bound = bound.as_trait_clause();
            let says_more = trait_bound.map_or(bound.as_projection_clause().is_some(), |bound| {
                !says_no_more(bound.def_id())
            });
            says_more && bound.has_param()
        })
    }

    /// The structs and enums with a `Model` impl that a body over their type parameters may not
    /// know of: its type arguments are not distinct parameters, or it has a bound besides that a
    /// parameter has a `Model`; and the generic ones with a `Model` impl and a derived `Default`,
    /// as whether that gives what the model states may depend on the type arguments. The impls of
    /// std.rs hold of every instance: their bounds are `Model`, and those of `Vec`, `Box` and
    /// `vec::IntoIter` name the allocator only because no other one has a specification.
    pub(super) fn adts_with_model_of_some_instances(&self) -> &HashSet<DefId> {
        use mir_ty::util::CheckRegions;
        use mir_ty::TypeVisitableExt as _;

        let tcx = self.tcx;
        let model_trait = self.model_trait();
        let adt_of_some_instances = |impl_def_id: DefId| {
            // The impl may name its type by an associated type (`impl Model for <A as To>::Out`).
            let typing_env = mir_ty::TypingEnv::post_analysis(tcx, impl_def_id);
            let ty = tcx.type_of(impl_def_id).instantiate_identity();
            let ty = super::normalize(tcx, typing_env, ty);
            // Every type of another kind has the impl of std.rs, or no model of its own in the
            // logic (a trait object).
            let mir_ty::TyKind::Adt(adt, args) = ty.kind() else {
                return None;
            };
            let at_params = tcx
                .uses_unique_generic_params(args, CheckRegions::No)
                .is_ok();
            let identity = mir_ty::GenericArgs::identity_for_item(tcx, impl_def_id);
            let bounds = tcx
                .predicates_of(impl_def_id)
                .instantiate_identity(tcx)
                .predicates;
            let has_model_of_other_ty = bounds.into_iter().any(|bound| {
                bound.as_trait_clause().is_some_and(|bound| {
                    let ty = bound.self_ty().skip_binder();
                    Some(bound.def_id()) == model_trait
                        && !matches!(ty.kind(), mir_ty::TyKind::Param(_))
                })
            });
            let is_of_some = !at_params
                || has_model_of_other_ty
                || (ty.has_param() && derive::derives_default(tcx, ty))
                || self.has_bound_besides_model(impl_def_id, identity);
            (!self.is_impl_of_std(impl_def_id) && is_of_some).then(|| adt.did())
        };
        self.adts_with_model_of_some_instances.get_or_init(|| {
            let impls = model_trait
                .into_iter()
                .flat_map(|model| tcx.all_impls(model));
            impls.filter_map(adt_of_some_instances).collect()
        })
    }
}
