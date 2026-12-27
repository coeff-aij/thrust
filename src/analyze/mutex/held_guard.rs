//! The `MutexGuard`s that a value owns or lends.

use std::collections::HashSet;

use rustc_middle::mir::{self, visit::Visitor as _};
use rustc_middle::ty::{self as mir_ty, TyCtxt};
use rustc_span::Span;

use super::LockDefs;
use crate::analyze::{self, Analyzer, Reach};
use crate::chc;
use crate::refine::TypeBuilder;
use crate::rty;

/// Which types have a `MutexGuard`, in the environment `typing_env`.
#[derive(Clone, Copy)]
pub struct GuardTypes<'tcx> {
    locks: LockDefs<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
}

impl<'tcx> GuardTypes<'tcx> {
    /// Whether a value of `ty` may own a guard, which dropping the value then releases.
    pub fn owns_guard(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        self.reaches(ty, |ty| match ty.kind() {
            _ if self.locks.guarded_payload(ty).is_some() => Reach::Found,
            mir_ty::TyKind::Ref(..) | mir_ty::TyKind::RawPtr(..) => Reach::Stop,
            mir_ty::TyKind::Adt(adt, _) if adt.is_phantom_data() => Reach::Stop,
            _ => Reach::Parts,
        })
    }

    /// Whether a value of `ty` may have a `&mut` to a value that owns a guard, which whoever has
    /// the value may write. What a closure captures is written by its own body only.
    pub fn lends_guard(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        self.has_mut_ref_to(ty, |pointee| self.owns_guard(pointee))
    }

    /// Whether a value of `ty` may own a guard or lend one.
    pub fn has_guard(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        self.owns_guard(ty) || self.lends_guard(ty)
    }

    /// Whether a value of `ty` may have a `&mut` to a value that lends a guard, in which a
    /// function that is given it may leave such a borrow.
    pub(super) fn may_be_given_loan(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        self.has_mut_ref_to(ty, |pointee| self.lends_guard(pointee))
    }

    /// Whether a value of `written`, a type of a signature in the environment `in_signature`, may
    /// have a guard in what a type parameter or an associated type stands for at `generic_args`.
    pub(super) fn stands_for_guard(
        &self,
        written: mir_ty::Ty<'tcx>,
        in_signature: mir_ty::TypingEnv<'tcx>,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
    ) -> bool {
        let tcx = self.locks.tcx;
        analyze::reaches(tcx, in_signature, written, |ty| match ty.kind() {
            mir_ty::TyKind::Param(_) | mir_ty::TyKind::Alias(..) => {
                let ty = mir_ty::EarlyBinder::bind(ty).instantiate(tcx, generic_args);
                let ty = analyze::normalize(tcx, self.typing_env, ty);
                if self.has_guard(ty) {
                    Reach::Found
                } else {
                    Reach::Stop
                }
            }
            mir_ty::TyKind::Ref(_, _, mir_ty::Mutability::Not) | mir_ty::TyKind::RawPtr(..) => {
                Reach::Stop
            }
            _ => Reach::Parts,
        })
    }

    fn has_mut_ref_to(
        &self,
        ty: mir_ty::Ty<'tcx>,
        found: impl Fn(mir_ty::Ty<'tcx>) -> bool,
    ) -> bool {
        self.reaches(ty, |ty| match ty.kind() {
            mir_ty::TyKind::Ref(_, pointee, mir_ty::Mutability::Mut) if found(*pointee) => {
                Reach::Found
            }
            mir_ty::TyKind::Ref(_, _, mir_ty::Mutability::Not)
            | mir_ty::TyKind::RawPtr(..)
            | mir_ty::TyKind::Closure(..) => Reach::Stop,
            _ => Reach::Parts,
        })
    }

    fn reaches(
        &self,
        ty: mir_ty::Ty<'tcx>,
        visit: impl FnMut(mir_ty::Ty<'tcx>) -> Reach<'tcx>,
    ) -> bool {
        analyze::reaches(self.locks.tcx, self.typing_env, ty, visit)
    }
}

/// A guard that a value owns or lends, and the condition on the value for it to have one there:
/// the variants of the enums around it.
pub struct HeldGuard<'tcx, V> {
    pub condition: chc::Formula<V>,
    pub guard: chc::Term<V>,
    pub payload: mir_ty::Ty<'tcx>,
}

/// Which of the guards that a value has to look for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GuardPlaces {
    /// Those the value owns.
    Owned,
    /// Those the value owns, and those it lends as they are now.
    OwnedAndLent,
    /// Those the value lends, as they are when the borrow ends.
    LentAtEnd,
}

impl<V: chc::Var> HeldGuard<'_, V> {
    /// The mutex of the guard, and the value it guards.
    fn mutex_and_value(&self) -> (chc::Term<V>, chc::Term<V>) {
        // elaboration: all fields are boxed
        let field = |idx| self.guard.clone().tuple_proj(idx).box_current();
        (field(0), field(1).box_current())
    }
}

/// Stops at a value of `ty` that may own a guard where the logic does not follow it.
pub fn stop_at_unfollowed_guard<'tcx>(tcx: TyCtxt<'tcx>, span: Span, ty: mir_ty::Ty<'tcx>) -> ! {
    tcx.dcx().span_fatal(
        span,
        format!(
            "`{ty}` may own a `MutexGuard`, whose release Thrust would not see: keep a guard in a \
             variable, a tuple, a closure, a `Box`, or a struct or an enum with `type Ty = Self` \
             as its `Model`"
        ),
    )
}

/// The kind of `ty`, if it is a closure.
pub fn called_closure_kind(ty: mir_ty::Ty<'_>) -> Option<mir_ty::ClosureKind> {
    match ty.kind() {
        mir_ty::TyKind::Closure(_, args) => Some(args.as_closure().kind()),
        _ => None,
    }
}

impl<'tcx> Analyzer<'tcx> {
    /// Which types have a guard; `None` in a crate without locks.
    pub fn guard_types(&self, typing_env: mir_ty::TypingEnv<'tcx>) -> Option<GuardTypes<'tcx>> {
        if !self.crate_locks_mutexes() {
            return None;
        }
        self.lock_defs()
            .map(|locks| GuardTypes { locks, typing_env })
    }

    /// Stops if one of `locals`, or what a reference among them points to, may own a guard where
    /// the logic does not follow it.
    pub fn reject_unfollowed_guards<'a>(
        &self,
        locals: impl IntoIterator<Item = &'a mir::LocalDecl<'tcx>>,
        type_builder: &TypeBuilder<'tcx>,
    ) where
        'tcx: 'a,
    {
        let mut checked = HashSet::new();
        for decl in locals {
            let ty = decl.ty.peel_refs();
            let value = chc::Term::var(rty::FunctionParamIdx::from_usize(0));
            if !checked.insert(ty) {
                continue;
            }
            let held = self.held_guards(type_builder, ty, value, GuardPlaces::Owned);
            if let Err(unfollowed) = held {
                stop_at_unfollowed_guard(self.tcx, decl.source_info.span, unfollowed);
            }
        }
    }

    /// Stops if `body` reads a field of a `MutexGuard`, which its model does not have: with
    /// `THRUST_OPTIMIZED_MIR` rustc splits a guard that is never released into its fields.
    pub fn reject_split_guards(&self, body: &mir::Body<'tcx>) {
        let (true, Some(locks)) = (self.crate_locks_mutexes(), self.lock_defs()) else {
            return;
        };
        let mut split = SplitGuard {
            tcx: self.tcx,
            locks,
            body,
            found: None,
        };
        split.visit_body(body);
        if let Some(span) = split.found {
            self.tcx.dcx().span_fatal(
                span,
                "a `MutexGuard` is split into its fields here by the optimizations that \
                 `THRUST_OPTIMIZED_MIR` keeps, and Thrust does not follow it there: analyze this \
                 program without `THRUST_OPTIMIZED_MIR`",
            );
        }
    }

    /// The invariant of the mutex of `guard`, of the value it guards.
    pub fn guard_invariant<V: chc::Var>(
        &self,
        type_builder: &TypeBuilder<'tcx>,
        guard: &HeldGuard<'tcx, V>,
    ) -> chc::Formula<V> {
        let (mutex, value) = guard.mutex_and_value();
        self.lock_invariant(type_builder, guard.payload, mutex, value)
    }

    /// The guards that `value`, of type `ty`, has at `places`. The error is the type of a part that
    /// may own one where the logic does not follow it, such as a `Vec` or another mutex.
    pub fn held_guards<V: chc::Var>(
        &self,
        type_builder: &TypeBuilder<'tcx>,
        ty: mir_ty::Ty<'tcx>,
        value: chc::Term<V>,
        places: GuardPlaces,
    ) -> Result<Vec<HeldGuard<'tcx, V>>, mir_ty::Ty<'tcx>> {
        let typing_env = mir_ty::TypingEnv::post_analysis(self.tcx, type_builder.owner_fn_id());
        let Some(guard_types) = self.guard_types(typing_env) else {
            return Ok(Vec::new());
        };
        let mut search = GuardSearch {
            analyzer: self,
            type_builder,
            guard_types,
            enclosing: Vec::new(),
            held: Vec::new(),
        };
        search.visit(ty, value, chc::Formula::top(), places)?;
        Ok(search.held)
    }
}

/// The walk of [`Analyzer::held_guards`].
struct GuardSearch<'a, 'tcx, V> {
    analyzer: &'a Analyzer<'tcx>,
    type_builder: &'a TypeBuilder<'tcx>,
    guard_types: GuardTypes<'tcx>,
    /// The enums whose payloads enclose the part looked at.
    enclosing: Vec<mir_ty::Ty<'tcx>>,
    held: Vec<HeldGuard<'tcx, V>>,
}

impl<'tcx, V: chc::Var> GuardSearch<'_, 'tcx, V> {
    fn visit(
        &mut self,
        ty: mir_ty::Ty<'tcx>,
        value: chc::Term<V>,
        condition: chc::Formula<V>,
        places: GuardPlaces,
    ) -> Result<(), mir_ty::Ty<'tcx>> {
        let tcx = self.analyzer.tcx;
        let GuardTypes { locks, typing_env } = self.guard_types;
        let sought = match places {
            GuardPlaces::Owned => self.guard_types.owns_guard(ty),
            GuardPlaces::OwnedAndLent => self.guard_types.has_guard(ty),
            GuardPlaces::LentAtEnd => self.guard_types.lends_guard(ty),
        };
        if !sought {
            return Ok(());
        }
        if let Some(payload) = locks.guarded_payload(ty) {
            if self.guard_types.has_guard(payload) {
                return Err(ty);
            }
            self.held.push(HeldGuard {
                condition,
                guard: value,
                payload,
            });
            return Ok(());
        }
        if let mir_ty::TyKind::Ref(_, pointee, _) = ty.kind() {
            return match places {
                GuardPlaces::LentAtEnd => {
                    self.visit(*pointee, value.mut_final(), condition, GuardPlaces::Owned)
                }
                _ => self.visit(*pointee, value.mut_current(), condition, places),
            };
        }
        if let Some(content) = ty.boxed_ty() {
            return self.visit(content, value.box_current(), condition, places);
        }
        if let mir_ty::TyKind::Adt(adt, args) = ty.kind() {
            let drops_otherwise = tcx
                .adt_destructor(adt.did())
                .is_some_and(|destructor| !destructor.did.is_local());
            if drops_otherwise || adt.is_manually_drop() {
                return Err(ty);
            }
            if adt.is_enum() {
                return self.visit_variants(ty, *adt, args, value, condition, places);
            }
        }
        if let Some(idx) = self.type_builder.transparent_field(ty) {
            let fields = analyze::field_tys(tcx, typing_env, ty).expect("a struct");
            return self.visit(fields[idx], value, condition, places);
        }
        let parts = self.type_builder.resolved_part_tys(ty).ok_or(ty)?;
        // Only its own body writes what a closure borrows.
        let places = if ty.is_closure() {
            GuardPlaces::Owned
        } else {
            places
        };
        for (idx, part) in parts.into_iter().enumerate() {
            // elaboration: all fields are boxed
            let part_value = value.clone().tuple_proj(idx).box_current();
            self.visit(part, part_value, condition.clone(), places)?;
        }
        Ok(())
    }

    fn visit_variants(
        &mut self,
        ty: mir_ty::Ty<'tcx>,
        adt: mir_ty::AdtDef<'tcx>,
        args: mir_ty::GenericArgsRef<'tcx>,
        value: chc::Term<V>,
        condition: chc::Formula<V>,
        places: GuardPlaces,
    ) -> Result<(), mir_ty::Ty<'tcx>> {
        if rty::stops_at_enum(&self.enclosing, &ty) {
            return Err(ty);
        }
        let rty::Type::Enum(enum_ty) = self.type_builder.build(ty).ty else {
            return Err(ty);
        };
        let tcx = self.analyzer.tcx;
        let def = self.analyzer.get_or_register_enum_def(adt.did());
        // An enum modelled by another one does not show its variants.
        if enum_ty.symbol != def.name {
            return Err(ty);
        }
        let sort = chc::DatatypeSort::new(enum_ty.symbol.clone(), enum_ty.arg_sorts());
        self.enclosing.push(ty);
        for (variant, variant_def) in adt.variants().iter().zip(&def.variants) {
            let is_variant = chc::Atom::new(
                chc::Pred::Tester(variant_def.name.clone()),
                vec![value.clone()],
            );
            let condition = condition.clone().and(chc::Formula::Atom(is_variant));
            for (idx, field) in variant.fields.iter().enumerate() {
                let field_ty =
                    analyze::normalize(tcx, self.guard_types.typing_env, field.ty(tcx, args));
                let field_value = chc::Term::datatype_selector(
                    sort.clone(),
                    variant_def.name.clone(),
                    idx,
                    self.type_builder.build(field_ty).to_sort(),
                    value.clone(),
                );
                self.visit(field_ty, field_value, condition.clone(), places)?;
            }
        }
        self.enclosing.pop();
        Ok(())
    }
}

/// The first place of `body` that is a field of a guard.
struct SplitGuard<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    locks: LockDefs<'tcx>,
    body: &'a mir::Body<'tcx>,
    found: Option<Span>,
}

impl<'tcx> mir::visit::Visitor<'tcx> for SplitGuard<'_, 'tcx> {
    fn visit_projection_elem(
        &mut self,
        base: mir::PlaceRef<'tcx>,
        elem: mir::PlaceElem<'tcx>,
        _context: mir::visit::PlaceContext,
        location: mir::Location,
    ) {
        let base_ty = base.ty(&self.body.local_decls, self.tcx).ty;
        if matches!(elem, mir::ProjectionElem::Field(..))
            && self.locks.guarded_payload(base_ty).is_some()
        {
            self.found
                .get_or_insert(self.body.source_info(location).span);
        }
    }
}
