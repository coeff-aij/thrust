//! Locks in code that Thrust does not analyze: std's, and a trusted generic function's.
//!
//! Such code is parametric in the types it is used at. With a value that owns a `MutexGuard` it can
//! only move it, drop it, forget it, or hand it to a function of the crate. Its contract takes only
//! guards that keep the invariant of their mutex ([`super::guard_contract`]), so a guard it
//! releases keeps it, if no function it runs breaks it. [`Analyzer::check_unanalyzed_locks`] checks
//! that of each function it can run, as [`Analyzer::runs`] finds them:
//!
//! - a function or a closure of the crate keeps the invariant of each guard it gives back, in every
//!   type the analysis has of it at the instance that runs. Where that does not cover the run
//!   ([`Analyzer::runs_covered_by_analysis`]), a closure keeps it also in its type over the type
//!   parameters of the function it is written in. A function whose signature does not show the guard
//!   only moves it, so its body tells. What has no written contract to check is an error;
//! - a function that Thrust does not see called, through a function pointer or a trait object, is
//!   given no guard to change;
//! - the value a guard guards is not written by code that does not know the guard.
//!
//! Every mutex has an invariant from the place that makes it, and code Thrust does not analyze
//! makes one without a number. That is enough for an inferred invariant, which holds of any value
//! at [`super::UNKNOWN_MUTEX`]; a written one would be proved by nobody, so it is an error.
//!
//! A `#[thrust::trusted]` function that is not generic knows the types of its guards and mutexes,
//! and its author answers for them.

use std::collections::HashSet;

use rustc_middle::mir::{self, TerminatorKind};
use rustc_middle::ty::{self as mir_ty};
use rustc_span::def_id::DefId;

use super::{GuardTypes, LockDefs};
use crate::analyze::invariant_args::{reached_through, Run, RunBy, Runs};
use crate::analyze::{self, AnalyzedFnTy, Analyzer};
use crate::rty;

/// The parameter and result types of an instance.
struct InstanceSignature<'tcx> {
    inputs: Vec<mir_ty::Ty<'tcx>>,
    output: mir_ty::Ty<'tcx>,
}

impl<'tcx> InstanceSignature<'tcx> {
    /// Whether a function of the signature gives a guard to its caller, which it may have changed:
    /// it returns one, or takes a `&mut` to its owner.
    fn gives_guard(&self, guard_types: &GuardTypes<'tcx>) -> bool {
        guard_types.has_guard(self.output)
            || self.inputs.iter().any(|ty| guard_types.lends_guard(*ty))
    }
}

/// A type of a function that was checked to keep guards: the function, and the `args` and the
/// `analyzed_for` of the type ([`AnalyzedFnTy`]).
pub type CheckedType<'tcx> = (DefId, mir_ty::GenericArgsRef<'tcx>, DefId);

impl<'tcx> Analyzer<'tcx> {
    /// Checks that code Thrust does not analyze keeps the invariants of mutexes, in what the crate
    /// can run ([`Self::runs_covered_by_analysis`]). `checked` are the types that have been checked
    /// to keep the guards they are given, which are not checked again.
    pub fn check_unanalyzed_locks(
        &mut self,
        roots: Vec<mir_ty::Instance<'tcx>>,
        generic_roots: Vec<DefId>,
        analyzed: impl Fn(DefId) -> bool,
        checked: &mut HashSet<CheckedType<'tcx>>,
    ) {
        let typing_env = mir_ty::TypingEnv::fully_monomorphized();
        let (Some(locks), Some(guard_types)) = (self.lock_defs(), self.guard_types(typing_env))
        else {
            return;
        };
        let runs = self.runs_covered_by_analysis(roots, generic_roots, &analyzed);
        for &(run, by) in &runs.bodies {
            if by == RunBy::Unanalyzed {
                self.check_unanalyzed_body(run, &locks, &guard_types, &runs);
            }
        }
        for &(run, by) in &runs.bodies {
            let instance = run.instance;
            let of_crate = matches!(instance.def, mir_ty::InstanceKind::Item(def_id)
                if def_id.is_local() && self.tcx.def_kind(def_id).is_fn_like());
            if run.by != RunBy::Unanalyzed || !of_crate {
                continue;
            }
            let sig = self.instance_signature(instance, typing_env);
            if sig.gives_guard(&guard_types) {
                // The contract of a function that is not analyzed is written.
                let def_id = instance.def_id();
                let covered =
                    by == RunBy::Analyzed || !analyzed(def_id) || self.has_one_type(def_id);
                self.require_kept_guards(run, covered, &sig, &guard_types, &runs, checked);
            }
        }
    }

    /// The invariants of the guards that `instance` is given, as refinements of its parameters,
    /// which hold when code that Thrust does not analyze runs it.
    pub fn guards_given_by_unanalyzed_code(
        &self,
        instance: mir_ty::Instance<'tcx>,
    ) -> Vec<(
        rty::FunctionParamIdx,
        rty::Refinement<rty::FunctionParamIdx>,
    )> {
        if !self.crate_locks_mutexes() {
            return Vec::new();
        }
        let typing_env = mir_ty::TypingEnv::fully_monomorphized();
        let sig = self.instance_signature(instance, typing_env);
        let last = sig.inputs.len().saturating_sub(1);
        let type_builder = self.type_builder(self.def_ids(), instance.def_id());
        self.guards_kept_at_entry(&type_builder, &sig.inputs, |_| true)
            .into_iter()
            .map(|invariant| (last.into(), invariant))
            .collect()
    }

    /// Requires that the function of the crate `run` runs, given guards that keep the invariants of
    /// their mutexes, gives back such guards, in each of its types that is not in `checked`, which
    /// they are added to. `covered` is whether the analysis of the function at the instance covers
    /// the run, and `sig` its signature. Stops if no type of it holds in the run, unless it is a
    /// closure in a trusted function, whose author answers for it.
    fn require_kept_guards(
        &mut self,
        run: Run<'tcx>,
        covered: bool,
        sig: &InstanceSignature<'tcx>,
        guard_types: &GuardTypes<'tcx>,
        runs: &Runs<'tcx>,
        checked: &mut HashSet<CheckedType<'tcx>>,
    ) {
        let instance = run.instance;
        if guard_types.may_give_loan(&sig.inputs, sig.output) {
            let what = "may give a `&mut` to a `MutexGuard`, whose changes nothing checks, to";
            self.stop_at_unanalyzed_lock(run, what, runs);
        }
        let def_id = instance.def_id();
        let is_closure = self.tcx.is_closure_like(def_id);
        let written = !is_closure && self.states_precondition(def_id);
        let entered = if is_closure {
            None
        } else {
            self.entered_fn_ty(instance)
        };
        let entered = entered.map(|ty| AnalyzedFnTy {
            args: instance.args,
            analyzed_for: def_id,
            ty,
        });
        let mut fn_tys: Vec<_> = entered.into_iter().collect();
        if !written {
            fn_tys.extend(self.fn_tys_at(instance));
        }
        for fn_ty in &fn_tys {
            if checked.insert((def_id, fn_ty.args, fn_ty.analyzed_for)) {
                self.relate_to_kept_guards(&fn_ty.ty, sig, def_id);
            }
        }
        if !fn_tys.is_empty() && (covered || written) {
            return;
        }
        let enclosing = self.tcx.typeck_root_def_id(def_id);
        if is_closure && self.is_trusted_body(enclosing) {
            return;
        }
        // A function that does not know the guard moves it as a `T`, and what its body runs is
        // checked at the instance.
        if !is_closure && !self.shows_guard_given(def_id) {
            return;
        }
        let over_parameters = if is_closure && !self.has_hidden_guard(instance, guard_types) {
            self.closure_over_parameters(def_id, enclosing)
        } else {
            None
        };
        let Some((fn_ty, sig)) = over_parameters else {
            let what = "gives a `MutexGuard`, and has no contract to check it against, to";
            self.stop_at_unanalyzed_lock(run, what, runs);
        };
        let params = mir_ty::GenericArgs::identity_for_item(self.tcx, enclosing);
        if checked.insert((def_id, params, enclosing)) {
            self.relate_to_kept_guards(&fn_ty, &sig, enclosing);
        }
    }

    /// Requires that a function of type `fn_ty` and signature `sig`, given guards that keep the
    /// invariants of their mutexes, gives back such guards. The types are over the type parameters
    /// of `owner`.
    fn relate_to_kept_guards(
        &mut self,
        fn_ty: &rty::FunctionType,
        sig: &InstanceSignature<'tcx>,
        owner: DefId,
    ) {
        let type_builder = self.type_builder(self.def_ids(), owner);
        let mut expected = fn_ty.clone();
        for invariant in self.guards_kept_at_entry(&type_builder, &sig.inputs, |_| true) {
            let last = rty::FunctionParamIdx::from_usize(expected.params.len() - 1);
            expected.params[last].extend_refinement(invariant);
        }
        for invariant in self.guards_kept_at_exit(&type_builder, &sig.inputs, sig.output, |_| true)
        {
            expected.ret.extend_refinement(invariant);
        }
        let clauses = rty::relate_refining_function_type(fn_ty, &expected, Some(&self.enum_defs));
        self.extend_clauses(clauses);
    }

    /// The type and the signature of the closure `def_id` over the type parameters of `enclosing`,
    /// the function it is written in. They hold where code Thrust does not analyze runs `enclosing`
    /// at types that Thrust does not analyze it at, since its body is checked against its contract
    /// for every type. None if its precondition is inferred, which only the calls that Thrust
    /// analyzes give a meaning.
    fn closure_over_parameters(
        &mut self,
        def_id: DefId,
        enclosing: DefId,
    ) -> Option<(rty::FunctionType, InstanceSignature<'tcx>)> {
        let contract = self.concrete_def_ty(enclosing)?.ty.as_function()?;
        if self.infers_precondition(contract) {
            return None;
        }
        let params = mir_ty::GenericArgs::identity_for_item(self.tcx, enclosing);
        let params = self.tcx.erase_regions(params);
        let ty = self.def_ty_with_args(def_id, params, enclosing)?;
        let fn_ty = ty.ty.as_function()?.clone();
        if !analyze::fn_mut_bounded_params(self.tcx, enclosing).is_empty() {
            self.record_fn_mut_generic_reused(enclosing);
        }
        let typing_env = mir_ty::TypingEnv::post_analysis(self.tcx, enclosing);
        let sig = self.signature_over_parameters(def_id, enclosing);
        // Where an associated type is not known, what it stands for may lend a guard.
        let may_give_loan = self
            .guard_types(typing_env)?
            .may_give_loan(&sig.inputs, sig.output);
        (!may_give_loan).then_some((fn_ty, sig))
    }

    /// Whether the signature of `def_id` over its type parameters shows a guard that it gives to its
    /// caller.
    fn shows_guard_given(&self, def_id: DefId) -> bool {
        let typing_env = mir_ty::TypingEnv::post_analysis(self.tcx, def_id);
        let sig = self.signature_over_parameters(def_id, def_id);
        self.guard_types(typing_env)
            .is_some_and(|guard_types| sig.gives_guard(&guard_types))
    }

    /// Whether the closure `instance` is given or gives a guard that its signature does not show:
    /// one in what a type parameter or an associated type stands for.
    fn has_hidden_guard(
        &self,
        instance: mir_ty::Instance<'tcx>,
        guard_types: &GuardTypes<'tcx>,
    ) -> bool {
        let in_signature = mir_ty::TypingEnv::post_analysis(self.tcx, instance.def_id());
        let body = self.tcx.instance_mir(instance.def);
        body.args_iter()
            .map(|arg| body.local_decls[arg].ty)
            .chain([body.return_ty()])
            .any(|written| guard_types.stands_for_guard(written, in_signature, instance.args))
    }

    /// Checks the body of `run`, which Thrust does not analyze: it makes no mutex with a written
    /// invariant, and lets nothing Thrust does not see change a guard.
    fn check_unanalyzed_body(
        &self,
        run: Run<'tcx>,
        locks: &LockDefs<'tcx>,
        guard_types: &GuardTypes<'tcx>,
        runs: &Runs<'tcx>,
    ) {
        let tcx = self.tcx;
        let instance = run.instance;
        let typing_env = mir_ty::TypingEnv::fully_monomorphized();
        let at_instance = |ty: mir_ty::Ty<'tcx>| {
            instance.instantiate_mir_and_normalize_erasing_regions(
                tcx,
                typing_env,
                mir_ty::EarlyBinder::bind(ty),
            )
        };
        let body = tcx.instance_mir(instance.def);
        // A call of `Mutex::new` in an analyzed body proves the invariant.
        let made_by_analyzed = run.by == RunBy::Analyzed && instance.def_id() == locks.mutex_new;
        for block in body.basic_blocks.iter() {
            for statement in &block.statements {
                let mir::StatementKind::Assign(assign) = &statement.kind else {
                    continue;
                };
                let (place, mir::Rvalue::Aggregate(..)) = &**assign else {
                    continue;
                };
                let made = at_instance(place.ty(body, tcx).ty);
                let written = locks
                    .locked_payload(made)
                    .is_some_and(|payload| self.writes_lock_invariant(payload));
                if written && !made_by_analyzed {
                    let what = "makes a mutex, whose `LockInvariant` nothing proves of the value \
                                it holds (make it with `Mutex::new(value)` instead), for";
                    self.stop_at_unanalyzed_lock(run, what, runs);
                }
            }
            let func = match &block.terminator().kind {
                TerminatorKind::Call { func, .. } | TerminatorKind::TailCall { func, .. } => func,
                _ => continue,
            };
            let written_ty = func.ty(body, tcx);
            let func_ty = at_instance(written_ty);
            if !func_ty.is_fn() {
                continue;
            }
            let callee = match *func_ty.kind() {
                mir_ty::TyKind::FnDef(def_id, args) => {
                    mir_ty::Instance::try_resolve(tcx, typing_env, def_id, args)
                        .ok()
                        .flatten()
                }
                _ => None,
            };
            let sees_no_callee = match callee.map(|callee| callee.def) {
                Some(mir_ty::InstanceKind::Virtual(method, _)) => {
                    !method.is_local() || !self.trait_method_contract_written(method)
                }
                Some(_) => false,
                None => true,
            };
            let sig = tcx.instantiate_bound_regions_with_erased(func_ty.fn_sig(tcx));
            let sig = analyze::normalize(tcx, typing_env, sig);
            let sig = InstanceSignature {
                inputs: sig.inputs().to_vec(),
                output: sig.output(),
            };
            if sees_no_callee && sig.gives_guard(guard_types) {
                let what = "gives a `MutexGuard` to a function that Thrust does not see called in";
                self.stop_at_unanalyzed_lock(run, what, runs);
            }
            let names_guard = matches!(instance.def, mir_ty::InstanceKind::Item(_))
                && names_receiver(locks, written_ty);
            if !names_guard && callee.is_some_and(|callee| self.lends_payload(locks, callee)) {
                let what = "may write what a `MutexGuard` guards, without a check of what the \
                            mutex then holds, in";
                self.stop_at_unanalyzed_lock(run, what, runs);
            }
        }
    }

    fn writes_lock_invariant(&self, payload: mir_ty::Ty<'tcx>) -> bool {
        let owner = self
            .def_ids
            .mutex_new_at()
            .expect("std_threads.rs has locks");
        let type_builder = self.type_builder(self.def_ids(), owner);
        self.written_lock_invariant(&type_builder, payload)
            .is_some()
    }

    /// Whether `callee` is a method of the guard that gives a `&mut` to what it guards.
    fn lends_payload(&self, locks: &LockDefs<'tcx>, callee: mir_ty::Instance<'tcx>) -> bool {
        let tcx = self.tcx;
        let def_id = callee.def_id();
        let of_guard = tcx.impl_of_assoc(def_id).is_some_and(|impl_def_id| {
            let self_ty = tcx.type_of(impl_def_id).instantiate_identity();
            locks.guarded_payload(self_ty).is_some()
        });
        of_guard
            && tcx
                .fn_sig(def_id)
                .instantiate_identity()
                .output()
                .skip_binder()
                .is_mutable_ptr()
    }

    /// The types of `def_id`, as its body has them over the type parameters of `enclosing`: itself,
    /// or the function that the closure `def_id` is written in.
    fn signature_over_parameters(
        &self,
        def_id: DefId,
        enclosing: DefId,
    ) -> InstanceSignature<'tcx> {
        let params = mir_ty::GenericArgs::identity_for_item(self.tcx, enclosing);
        let params = self.tcx.erase_regions(params);
        let args = analyze::body_args(self.tcx, def_id, params);
        let typing_env = mir_ty::TypingEnv::post_analysis(self.tcx, enclosing);
        self.instance_signature(mir_ty::Instance::new_raw(def_id, args), typing_env)
    }

    /// The types of `instance`, a function of the crate, as its body has them.
    fn instance_signature(
        &self,
        instance: mir_ty::Instance<'tcx>,
        typing_env: mir_ty::TypingEnv<'tcx>,
    ) -> InstanceSignature<'tcx> {
        let body = self.tcx.instance_mir(instance.def);
        let at_instance = |ty: mir_ty::Ty<'tcx>| {
            instance.instantiate_mir_and_normalize_erasing_regions(
                self.tcx,
                typing_env,
                mir_ty::EarlyBinder::bind(ty),
            )
        };
        InstanceSignature {
            inputs: body
                .args_iter()
                .map(|arg| at_instance(body.local_decls[arg].ty))
                .collect(),
            output: at_instance(body.return_ty()),
        }
    }

    /// Stops at `run`, which `what` says the fault of: "`instance` `what` code Thrust does not
    /// analyze".
    fn stop_at_unanalyzed_lock(&self, run: Run<'tcx>, what: &str, runs: &Runs<'tcx>) -> ! {
        let path = runs.path_to(run);
        // The function of the crate from which the code Thrust does not analyze is reached.
        let from = path
            .iter()
            .rev()
            .map(|instance| instance.def_id())
            .find(|def_id| def_id.is_local())
            .unwrap_or_else(|| run.instance.def_id());
        self.tcx
            .dcx()
            .struct_span_fatal(
                self.tcx.def_span(from),
                format!(
                    "`{}` {what} code that Thrust does not analyze",
                    run.instance
                ),
            )
            .with_note(reached_through(&path))
            .emit()
    }
}

/// Whether `func`, the function a body calls, is written there as one of a `MutexGuard`.
fn names_receiver<'tcx>(locks: &LockDefs<'tcx>, func: mir_ty::Ty<'tcx>) -> bool {
    let mir_ty::TyKind::FnDef(_, args) = func.kind() else {
        return false;
    };
    args.types()
        .next()
        .is_some_and(|ty| locks.guarded_payload(ty).is_some())
}
