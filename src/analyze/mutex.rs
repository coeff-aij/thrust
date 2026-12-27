//! `std::sync::Mutex`: what a mutex holds while nobody has it locked.
//!
//! As in RustHornBelt, the value a mutex protects satisfies an invariant whenever the mutex is not
//! locked. Here the model of a mutex is the number of the place in the program that made it
//! ([`Analyzer::number_mutex_new_calls`]), and `lock_invariant::<T>(mutex, value)` of std_threads.rs says
//! which values a mutex of that number may hold. It is one unknown per payload type, which the
//! solver finds, or the predicate that the payload type's `LockInvariant` impl writes
//! ([`Analyzer::lock_invariant`]). These are the lock sorts of Gotsman et al., "Local Reasoning for
//! Storable Locks and Threads", with one sort per place that makes a mutex.
//!
//! `lock` assumes the invariant of the value it gives access to, and the release of the guard
//! requires it ([`crate::analyze::basic_block::Analyzer::release_guards`]). A body analyzed at
//! concrete types sees every guard it releases, so in a crate with locks every generic body is
//! analyzed at each instance ([`Analyzer::per_instance_generics`]). Two rules cover the rest, code
//! that has a guard under another name:
//!
//! - a written contract cannot speak of a guard that its signature does not show, so there it has
//!   the invariant of the guard ([`guard_contract`]);
//! - code that Thrust does not analyze gets and gives back only guards that keep the invariant, and
//!   makes no mutex with a written one ([`unanalyzed_locks`]).

mod guard_contract;
mod held_guard;
mod unanalyzed_locks;

use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use rustc_middle::mir::{self, Body, TerminatorKind};
use rustc_middle::ty::{self as mir_ty, TyCtxt, TypeVisitableExt as _};
use rustc_span::def_id::{DefId, LocalDefId};

use crate::analyze::{self, Analyzer, Reach};
use crate::chc;
use crate::refine::{self, TypeBuilder};

pub use guard_contract::{ContractSignature, SignaturePosition};
pub use held_guard::{called_closure_kind, stop_at_unfollowed_guard, GuardPlaces, GuardTypes};

/// The number of a mutex whose making Thrust did not see, or whose value was written without a
/// guard (`get_mut`): nothing is known of what it holds.
const UNKNOWN_MUTEX: i64 = 0;

/// The unknown invariants of the mutexes of the program.
#[derive(Clone, Default)]
pub(super) struct MutexInvariants<'tcx> {
    /// The unknown of each payload type without type parameters, regions erased.
    inferred: Rc<RefCell<HashMap<mir_ty::Ty<'tcx>, chc::PredVarId>>>,
    /// The last number given to a place that makes a mutex.
    last_mutex: Rc<Cell<i64>>,
    /// See [`Analyzer::lock_defs`].
    lock_defs: Rc<OnceCell<Option<LockDefs<'tcx>>>>,
    /// See [`Analyzer::crate_locks_mutexes`].
    crate_locks: Rc<OnceCell<bool>>,
}

/// The items of std the rules on locks look at, as std_threads.rs marks them.
#[derive(Clone, Copy)]
pub struct LockDefs<'tcx> {
    tcx: TyCtxt<'tcx>,
    /// `Mutex`, which `mutex_new_at` returns.
    mutex: DefId,
    /// `Mutex::new`, which `mutex_new_at` stands for.
    mutex_new: DefId,
    /// `MutexGuard`, whose model std_threads.rs marks as a lock guard's.
    guard: DefId,
}

impl<'tcx> LockDefs<'tcx> {
    /// The type a value of `ty` guards, when it is a `MutexGuard`.
    pub fn guarded_payload(&self, ty: mir_ty::Ty<'tcx>) -> Option<mir_ty::Ty<'tcx>> {
        payload_of(self.guard, ty)
    }

    /// The type of what a value of `ty` protects, when it is a `Mutex`.
    pub fn locked_payload(&self, ty: mir_ty::Ty<'tcx>) -> Option<mir_ty::Ty<'tcx>> {
        payload_of(self.mutex, ty)
    }

    fn payload(&self, ty: mir_ty::Ty<'tcx>) -> Option<mir_ty::Ty<'tcx>> {
        self.locked_payload(ty).or_else(|| self.guarded_payload(ty))
    }
}

/// The type argument of `ty`, when it is the ADT `adt`.
fn payload_of(adt: DefId, ty: mir_ty::Ty<'_>) -> Option<mir_ty::Ty<'_>> {
    match ty.kind() {
        mir_ty::TyKind::Adt(def, args) if def.did() == adt => args.types().next(),
        _ => None,
    }
}

impl<'tcx> Analyzer<'tcx> {
    /// The items of std the rules on locks look at; `None` without std_threads.rs.
    pub fn lock_defs(&self) -> Option<LockDefs<'tcx>> {
        *self.mutex_invariants.lock_defs.get_or_init(|| {
            let tcx = self.tcx;
            let new_at = self.def_ids.mutex_new_at()?;
            let ret_ty = tcx
                .fn_sig(new_at)
                .instantiate_identity()
                .output()
                .skip_binder();
            let new_at_body = tcx.optimized_mir(new_at);
            let (mutex_new, _) = analyze::local_def::extern_spec_fn_target_def_id_impl(
                &tcx,
                &new_at.expect_local(),
                new_at_body,
            );
            let guard_model = self.def_ids.lock_guard_model()?;
            let guard = tcx.type_of(guard_model).instantiate_identity();
            Some(LockDefs {
                tcx,
                mutex: ret_ty.ty_adt_def()?.did(),
                mutex_new,
                guard: guard.ty_adt_def()?.did(),
            })
        })
    }

    /// Replaces each call `Mutex::new(value)` in `body` by `mutex_new_at(value, place)` of std_threads.rs,
    /// with a number of its own for each call.
    pub fn number_mutex_new_calls(&self, body: &mut Body<'tcx>) {
        let tcx = self.tcx;
        let (Some(new_at), Some(locks)) = (self.def_ids.mutex_new_at(), self.lock_defs()) else {
            return;
        };
        for block in body.basic_blocks.indices() {
            let TerminatorKind::Call { func, .. } = &body.basic_blocks[block].terminator().kind
            else {
                continue;
            };
            let Some((callee, generic_args)) = func.const_fn_def() else {
                continue;
            };
            if callee != locks.mutex_new {
                continue;
            }
            let number = self.mutex_invariants.last_mutex.get() + 1;
            self.mutex_invariants.last_mutex.set(number);
            let terminator = body.basic_blocks.as_mut()[block].terminator_mut();
            let span = terminator.source_info.span;
            let TerminatorKind::Call { func, args, .. } = &mut terminator.kind else {
                unreachable!("a call of `Mutex::new`");
            };
            *func = analyze::fn_operand(tcx, new_at, generic_args, span);
            let place = mir::Operand::Constant(Box::new(mir::ConstOperand {
                span,
                user_ty: None,
                const_: mir::Const::Val(
                    mir::ConstValue::Scalar(mir::interpret::Scalar::from_i64(number)),
                    tcx.types.i64,
                ),
            }));
            let place = rustc_span::source_map::Spanned { node: place, span };
            *args = args.iter().cloned().chain([place]).collect();
        }
    }

    /// `lock_invariant::<payload>(mutex, value)` of std_threads.rs: whether the mutex numbered `mutex` may
    /// hold `value` while nobody has it locked.
    pub fn lock_invariant<V: chc::Var>(
        &self,
        type_builder: &TypeBuilder<'tcx>,
        payload: mir_ty::Ty<'tcx>,
        mutex: chc::Term<V>,
        value: chc::Term<V>,
    ) -> chc::Formula<V> {
        let tcx = self.tcx;
        let owner = type_builder.owner_fn_id();
        let typing_env = mir_ty::TypingEnv::post_analysis(tcx, owner);
        let payload = analyze::normalize(tcx, typing_env, payload);
        // A coercion to a `Mutex` of an unsized type leaves the invariant of the type before it.
        if !payload.is_sized(tcx, typing_env) {
            tcx.dcx().span_fatal(
                tcx.def_span(owner),
                format!("a `Mutex` of the unsized type `{payload}` is not supported"),
            );
        }
        if let Some(pred) = self.written_lock_invariant(type_builder, payload) {
            return chc::Atom::new(pred, vec![value]).into();
        }
        let sort = type_builder.build(payload).to_sort();
        let pred = if payload.has_param() {
            self.lock_invariant_at_parameter(type_builder, payload, sort)
                .into()
        } else {
            self.inferred_lock_invariant(payload, sort).into()
        };
        chc::Atom::new(pred, vec![mutex, value]).into()
    }

    /// The predicate of `payload`'s `LockInvariant` impl; at a type parameter bounded by the trait,
    /// the universal predicate for every impl's.
    fn written_lock_invariant(
        &self,
        type_builder: &TypeBuilder<'tcx>,
        payload: mir_ty::Ty<'tcx>,
    ) -> Option<chc::Pred> {
        let tcx = self.tcx;
        let trait_did = self.def_ids.written_lock_invariant()?;
        let item = tcx.associated_item_def_ids(trait_did).first().copied()?;
        let owner = type_builder.owner_fn_id();
        let typing_env = analyze::predicate_typing_env(tcx, owner, self.def_ids.model_ty());
        let args = tcx.mk_args(&[payload.into()]);
        let instance = mir_ty::Instance::try_resolve(tcx, typing_env, item, args)
            .ok()
            .flatten()
            .filter(|instance| instance.def_id() != item);
        if let Some(instance) = instance {
            let pred = self.predicate_with_args(instance.def_id(), instance.args, owner);
            return Some(pred.into());
        }
        let is_bound = typing_env.param_env.caller_bounds().iter().any(|clause| {
            clause.as_trait_clause().is_some_and(|bound| {
                bound.def_id() == trait_did && bound.self_ty().skip_binder() == payload
            })
        });
        if !is_bound {
            return None;
        }
        let sort = type_builder.build(payload).to_sort();
        let pred = refine::trait_forall_pred(
            tcx,
            item,
            "q",
            owner,
            type_builder.generic_args_symbol(args),
            vec![sort.clone()],
            vec![sort],
        );
        self.system.borrow_mut().register_forall_pred(pred.clone());
        self.register_forall_pred_origin(pred.clone(), item, args, owner);
        Some(pred.into())
    }

    /// The invariant at a payload type that names a type parameter: any relation, since an
    /// instance has the unknown or the written predicate of its own type.
    fn lock_invariant_at_parameter(
        &self,
        type_builder: &TypeBuilder<'tcx>,
        payload: mir_ty::Ty<'tcx>,
        sort: chc::Sort,
    ) -> chc::ForallPred {
        let args = self.tcx.mk_args(&[payload.into()]);
        let pred = chc::ForallPred::new(
            "q_lock_inv".to_owned(),
            type_builder.generic_args_symbol(args),
            vec![sort.clone()],
            vec![chc::Sort::int(), sort],
        );
        self.system.borrow_mut().register_forall_pred(pred.clone());
        pred
    }

    /// The unknown invariant of the mutexes of `payload`, made on first use. A mutex numbered
    /// [`UNKNOWN_MUTEX`] may hold any value.
    fn inferred_lock_invariant(
        &self,
        payload: mir_ty::Ty<'tcx>,
        sort: chc::Sort,
    ) -> chc::PredVarId {
        if let Some(invariant) = self.mutex_invariants.inferred.borrow().get(&payload) {
            return *invariant;
        }
        let mut system = self.system.borrow_mut();
        let invariant = system.new_pred_var(
            vec![chc::Sort::int(), sort.clone()],
            chc::DebugInfo::from_current_span(),
        );
        let mut builder = chc::ClauseBuilder::default();
        let value = chc::Term::var(builder.add_var(sort));
        let unknown = chc::Term::int(UNKNOWN_MUTEX);
        let origin = chc::debug::origin::Entry::described(format!(
            "a mutex of `{payload}` made where Thrust does not see it"
        ));
        let holds_anything = chc::Atom::new(invariant.into(), vec![unknown, value]);
        for clause in builder.head(holds_anything.into(), origin) {
            system.push_clause(clause);
        }
        drop(system);
        self.mutex_invariants
            .inferred
            .borrow_mut()
            .insert(payload, invariant);
        invariant
    }

    /// Whether `def_id`, or a closure in it, has a mutex or a guard whose invariant is inferred.
    /// What its body leaves in the mutex, or hands to a function that does, is part of what the
    /// invariant is inferred from, whatever its contract says.
    pub fn uses_inferred_lock_invariant(&self, def_id: LocalDefId) -> bool {
        let tcx = self.tcx;
        let Some(locks) = self.lock_defs() else {
            return false;
        };
        let typing_env = mir_ty::TypingEnv::post_analysis(tcx, def_id);
        let type_builder = self.type_builder(self.def_ids(), def_id.to_def_id());
        let is_inferred = |payload: mir_ty::Ty<'tcx>| {
            self.written_lock_invariant(&type_builder, tcx.erase_regions(payload))
                .is_none()
        };
        let has_inferred = |ty: mir_ty::Ty<'tcx>| {
            analyze::reaches(tcx, typing_env, ty, |ty| match locks.payload(ty) {
                Some(payload) if is_inferred(payload) => Reach::Found,
                _ => Reach::Parts,
            })
        };
        tcx.mir_keys(())
            .iter()
            .filter(|body| tcx.typeck_root_def_id(body.to_def_id()) == def_id.to_def_id())
            .any(|body| {
                let body = tcx.optimized_mir(body.to_def_id());
                body.local_decls.iter().any(|decl| has_inferred(decl.ty))
            })
    }

    /// Whether a variable or a field of the crate, std_threads.rs left out, may hold a `Mutex` or a
    /// `MutexGuard`, also in the fields of a type of another crate. The rules on guards look at
    /// every call and analyze every generic body at each instance, which a crate without locks is
    /// spared.
    pub fn crate_locks_mutexes(&self) -> bool {
        *self.mutex_invariants.crate_locks.get_or_init(|| {
            let tcx = self.tcx;
            let Some(locks) = self.lock_defs() else {
                return false;
            };
            let may_hold_lock = |owner: LocalDefId, ty: mir_ty::Ty<'tcx>| {
                let typing_env = mir_ty::TypingEnv::post_analysis(tcx, owner);
                analyze::reaches(tcx, typing_env, ty, |ty| match locks.payload(ty) {
                    Some(_) => Reach::Found,
                    None => Reach::Parts,
                })
            };
            let in_field = tcx
                .hir_crate_items(())
                .definitions()
                .filter(|def_id| tcx.def_kind(*def_id).is_adt())
                .filter(|def_id| !analyze::is_injected_std(tcx, *def_id))
                .any(|def_id| {
                    tcx.adt_def(def_id).all_fields().any(|field| {
                        may_hold_lock(def_id, tcx.type_of(field.did).instantiate_identity())
                    })
                });
            in_field
                || tcx
                    .mir_keys(())
                    .iter()
                    .filter(|def_id| tcx.def_kind(**def_id).is_fn_like())
                    .filter(|def_id| !analyze::is_injected_std(tcx, **def_id))
                    .any(|def_id| {
                        let body = tcx.optimized_mir(def_id.to_def_id());
                        let tys: HashSet<_> = body.local_decls.iter().map(|decl| decl.ty).collect();
                        tys.into_iter().any(|ty| may_hold_lock(*def_id, ty))
                    })
        })
    }
}
