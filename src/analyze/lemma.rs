//! Checks that let a lemma's contract be assumed where `use_lemma!` does not run it: a lemma
//! terminates and changes nothing, and `use_lemma!` calls only lemmas.
//!
//! As in Verus's proof mode and Creusot's ghost code, a lemma calls only what is known to
//! terminate without effects: other lemmas without a cycle, itself through the companion
//! `#[thrust_macros::variant]` makes (the analysis proves at each such call that the variant is
//! non-negative at the parameters' values on entry and smaller at the call's arguments), logic
//! functions and predicates, and the model operations of the injected `thrust_models`.
//! The operations MIR has as statements (arithmetic, comparisons, field and index access) need
//! no call. A lemma has no loop and no unsafe code, and takes no `&mut`, so that what it
//! assigns stays its own. A law is stated for every value of its parameters, so it takes no
//! `&mut` it could write through either (see [`Checker::check_law_signatures`]).

mod law_cycles;

use std::collections::HashMap;

use rustc_middle::mir::visit::Visitor;
use rustc_middle::mir::{self, TerminatorKind};
use rustc_middle::ty::{self as mir_ty, TyCtxt};
use rustc_span::def_id::{DefId, LocalDefId};

use crate::analyze;

pub use law_cycles::check_law_cycles;

/// Checks every lemma of the crate; the errors are reported with those of
/// [`check_proof_branches`]. Returns the calls of every proof, for [`check_law_cycles`].
pub fn check_lemmas<'tcx>(
    tcx: TyCtxt<'tcx>,
    proof_branch: Option<DefId>,
    markers: [Option<DefId>; 2],
    forall_marker: Option<DefId>,
) -> Calls<'tcx> {
    let checker = Checker {
        tcx,
        proof_branch,
        markers,
        forall_marker,
    };
    // A law's proof, an impl's definition of a law or a trait's default body for one, is a
    // lemma too: what it proves is assumed wherever the trait is used through a type parameter,
    // so a proof that does not return would prove anything.
    let lemmas: Vec<LocalDefId> = tcx
        .mir_keys(())
        .iter()
        .copied()
        .filter(|def_id| {
            checker.is_lemma(def_id.to_def_id()) || checker.is_law_proof(def_id.to_def_id())
        })
        .collect();
    checker.check_impl_lemmas();
    checker.check_law_signatures();
    let mut calls = HashMap::new();
    for &lemma in &lemmas {
        // A law's signature is checked at each impl by `check_law_signatures`.
        if checker.is_lemma(lemma.to_def_id()) {
            checker.check_signature(lemma);
        }
        checker.check_safe(lemma);
        calls.insert(lemma, checker.proof_calls(lemma));
    }
    checker.check_acyclic(&lemmas, &calls);
    checker.check_law_uses(&lemmas, &calls);
    calls
}

/// Whether `def_id` is a lemma or a law's proof, whose contract is assumed where it does not run.
pub fn is_proof(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    let checker = Checker::without_markers(tcx);
    checker.is_lemma(def_id) || checker.is_lemma_rec(def_id) || checker.is_law_proof(def_id)
}

/// Whether `callee` is the companion of the lemma `caller`, which a lemma's recursive call
/// reaches.
pub fn is_own_companion(tcx: TyCtxt<'_>, caller: LocalDefId, callee: DefId) -> bool {
    let checker = Checker::without_markers(tcx);
    callee
        .as_local()
        .is_some_and(|local| checker.is_lemma_rec(callee) && checker.rec_target(local) == caller)
}

/// Checks the `use_lemma!` branches of the functions whose bodies the analysis reads
/// (`analyzes_body`), where a branch it takes and the program does not must change nothing.
pub fn check_proof_branches(
    tcx: TyCtxt<'_>,
    proof_branch: Option<DefId>,
    forall_marker: Option<DefId>,
    analyzes_body: impl Fn(LocalDefId) -> bool,
) {
    if let Some(proof_branch) = proof_branch {
        let checker = Checker {
            tcx,
            proof_branch: Some(proof_branch),
            markers: [None; 2],
            forall_marker,
        };
        for &def_id in tcx.mir_keys(()) {
            let id = def_id.to_def_id();
            if tcx.def_kind(id).is_fn_like() && analyzes_body(def_id) && tcx.is_mir_available(id) {
                checker.check_proof_branches(def_id, proof_branch);
            }
        }
    }
    tcx.dcx().abort_if_errors();
}

struct Checker<'tcx> {
    tcx: TyCtxt<'tcx>,
    proof_branch: Option<DefId>,
    /// The `ghost!` and `choose!` markers, as the crate's definition cache resolves them.
    markers: [Option<DefId>; 2],
    /// The marker of `use_lemma!(forall(..))` ([`QuantifiedUse`]).
    forall_marker: Option<DefId>,
}

/// A call a lemma or a law's proof makes, at generic arguments in the caller's own parameters.
#[derive(Clone, Copy)]
pub struct Call<'tcx> {
    def_id: DefId,
    args: mir_ty::GenericArgsRef<'tcx>,
    span: rustc_span::Span,
}

/// The calls a proof rests on: the lemmas it calls, other than itself under its variant, and
/// the laws it calls at a type parameter.
#[derive(Default)]
pub struct ProofCalls<'tcx> {
    lemmas: Vec<Call<'tcx>>,
    laws: Vec<Call<'tcx>>,
}

pub type Calls<'tcx> = HashMap<LocalDefId, ProofCalls<'tcx>>;

impl<'tcx> Checker<'tcx> {
    /// A checker that reads only what the items say of themselves, not the bodies' markers.
    fn without_markers(tcx: TyCtxt<'tcx>) -> Self {
        Checker {
            tcx,
            proof_branch: None,
            markers: [None; 2],
            forall_marker: None,
        }
    }

    fn is_lemma(&self, def_id: DefId) -> bool {
        analyze::annot::has_thrust_attr(self.tcx, def_id, &analyze::annot::lemma_path())
    }

    fn is_lemma_rec(&self, def_id: DefId) -> bool {
        analyze::annot::has_thrust_attr(self.tcx, def_id, &analyze::annot::lemma_rec_path())
    }

    fn is_law(&self, def_id: DefId) -> bool {
        analyze::annot::has_thrust_attr(self.tcx, def_id, &analyze::annot::law_path())
    }

    /// Whether `def_id` is a trait law with a default body or an impl's definition of one.
    fn is_law_proof(&self, def_id: DefId) -> bool {
        self.is_law(def_id)
            || self
                .tcx
                .opt_associated_item(def_id)
                .and_then(|item| item.trait_item_def_id)
                .is_some_and(|trait_item| self.is_law(trait_item))
    }

    /// Whether a call of `def_id` at `args` is of a law at a type parameter other than `Self`,
    /// whose proof is another impl's or, in a law's proof, has to be (see
    /// [`Self::check_law_uses`]). A law used at `Self` or at a concrete type could be the one
    /// being proved.
    fn is_law_at_type_param(&self, def_id: DefId, args: mir_ty::GenericArgsRef<'tcx>) -> bool {
        if !self.is_law(def_id) {
            return false;
        }
        let ty = args.type_at(0);
        matches!(ty.kind(), mir_ty::Param(param) if param.name != rustc_span::symbol::kw::SelfUpper)
    }

    /// The types a value of `ty` is made of: the types `ty` names and, through the fields of
    /// each struct, enum or union among them, the types of the values it holds.
    fn contained_types(&self, ty: mir_ty::Ty<'tcx>) -> Vec<mir_ty::Ty<'tcx>> {
        let mut seen = Vec::new();
        let mut pending = vec![ty];
        while let Some(ty) = pending.pop() {
            for ty in ty.walk().filter_map(|arg| arg.as_type()) {
                if seen.contains(&ty) {
                    continue;
                }
                seen.push(ty);
                if let mir_ty::Adt(adt, args) = ty.kind() {
                    pending.extend(adt.all_fields().map(|field| field.ty(self.tcx, args)));
                }
            }
        }
        seen
    }

    /// A lemma takes nothing it could change the program's state through, so that not running
    /// it changes nothing. A type parameter may stand for a type that holds a `&mut`: the body
    /// cannot write through it, and the analysis resolves nothing at its drop.
    fn check_signature(&self, lemma: LocalDefId) {
        let sig = self.tcx.fn_sig(lemma).instantiate_identity().skip_binder();
        let takes_mut = sig.inputs().iter().any(|ty| {
            self.contained_types(*ty)
                .iter()
                .any(|ty| matches!(ty.kind(), mir_ty::Ref(_, _, mir_ty::Mutability::Mut)))
        });
        if takes_mut {
            self.tcx.dcx().span_err(
                self.tcx.def_span(lemma),
                "a lemma cannot take a `&mut`, or a value holding one",
            );
        }
    }

    /// Whether a value of `ty` holds a `&mut` the holder could write through. A `&mut` behind a
    /// shared reference is read only, so its final value is no more than a value the body
    /// cannot change.
    fn holds_writable_mut(&self, ty: mir_ty::Ty<'tcx>, seen: &mut Vec<mir_ty::Ty<'tcx>>) -> bool {
        if seen.contains(&ty) {
            return false;
        }
        seen.push(ty);
        match ty.kind() {
            mir_ty::Ref(_, _, mir_ty::Mutability::Mut) => true,
            // The generic arguments too: `Box<&mut T>` keeps its `T` behind a raw pointer.
            mir_ty::Adt(adt, args) => {
                args.types().any(|ty| self.holds_writable_mut(ty, seen))
                    || adt
                        .all_fields()
                        .any(|field| self.holds_writable_mut(field.ty(self.tcx, args), seen))
            }
            mir_ty::Tuple(tys) => tys.iter().any(|ty| self.holds_writable_mut(ty, seen)),
            mir_ty::Array(elem, _) | mir_ty::Slice(elem) => self.holds_writable_mut(*elem, seen),
            mir_ty::Closure(_, args) => args
                .as_closure()
                .upvar_tys()
                .iter()
                .any(|ty| self.holds_writable_mut(ty, seen)),
            _ => false,
        }
    }

    /// A law is assumed for every value of its parameters, both components of a `&mut`
    /// included, while its proof is checked for the final value its body leaves, so a law whose
    /// parameters or result hold a `&mut` it could write through would be assumed for final
    /// values it never proved (as Creusot's `#[law]` functions are logic and Verus's
    /// broadcast lemmas are proof functions, a law has no mutable reference). A `&mut` can come
    /// through `Self` or a trait argument, so each law is read at every impl of its trait.
    fn check_law_signatures(&self) {
        let tcx = self.tcx;
        for impls in tcx.all_local_trait_impls(()).values() {
            for &impl_def_id in impls {
                let Some(trait_ref) = tcx.impl_trait_ref(impl_def_id) else {
                    continue;
                };
                let trait_ref = trait_ref.instantiate_identity();
                for item in tcx.associated_items(trait_ref.def_id).in_definition_order() {
                    if self.is_law(item.def_id) {
                        // The law's definition in the impl, when it has one, else the impl.
                        let span = tcx
                            .associated_items(impl_def_id)
                            .in_definition_order()
                            .find(|own| own.trait_item_def_id == Some(item.def_id))
                            .map_or_else(
                                || tcx.def_span(impl_def_id),
                                |own| tcx.def_span(own.def_id),
                            );
                        self.check_law_at_impl(impl_def_id, trait_ref.args, item.def_id, span);
                    }
                }
            }
        }
        for item_id in tcx.hir_crate_items(()).trait_items() {
            let def_id = item_id.owner_id.def_id;
            if self.is_law(def_id.to_def_id()) {
                let args = mir_ty::GenericArgs::identity_for_item(tcx, def_id);
                let owner = tcx.local_parent(def_id);
                self.check_law_at_impl(owner, args, def_id.to_def_id(), tcx.def_span(def_id));
            }
        }
    }

    /// Checks `law` read at `trait_args`, as `owner` (an impl, or the trait) has them, and
    /// reports at `span`.
    fn check_law_at_impl(
        &self,
        owner: LocalDefId,
        trait_args: mir_ty::GenericArgsRef<'tcx>,
        law: DefId,
        span: rustc_span::Span,
    ) {
        let tcx = self.tcx;
        let args = mir_ty::GenericArgs::for_item(tcx, law, |param, _| {
            trait_args
                .get(param.index as usize)
                .copied()
                .unwrap_or_else(|| tcx.mk_param_from_def(param))
        });
        let sig = tcx.fn_sig(law).instantiate(tcx, args).skip_binder();
        let typing_env = mir_ty::TypingEnv::post_analysis(tcx, owner);
        let holds_mut = sig.inputs_and_output.iter().any(|ty| {
            let ty = tcx.erase_regions(ty);
            let ty = tcx
                .try_normalize_erasing_regions(typing_env, ty)
                .unwrap_or(ty);
            self.holds_writable_mut(ty, &mut Vec::new())
        });
        if holds_mut {
            tcx.dcx().span_err(
                span,
                "a law cannot take or return a `&mut`, or a value holding one, that it could \
                 write through, as `Self` or a type argument included",
            );
        }
    }

    /// A lemma has no unsafe code, as in Verus's proof mode: it is not an `unsafe fn` and has
    /// no `unsafe` block, so it cannot write through a raw pointer, and it takes no raw pointer
    /// (`&raw`) either.
    fn check_safe(&self, lemma: LocalDefId) {
        if self.tcx.fn_sig(lemma).skip_binder().safety().is_unsafe() {
            self.tcx
                .dcx()
                .span_err(self.tcx.def_span(lemma), "a lemma cannot be unsafe");
        }
        let mut finder = UnsafeFinder { spans: Vec::new() };
        rustc_hir::intravisit::Visitor::visit_body(&mut finder, self.tcx.hir_body_owned_by(lemma));
        for span in finder.spans {
            self.tcx.dcx().span_err(
                span,
                "a lemma cannot contain an `unsafe` block or a raw pointer",
            );
        }
    }

    /// Whether `def_id` is a function a lemma may call besides lemmas: a logic function or
    /// predicate, or a model operation of the injected `thrust_models`, which has no effect and
    /// is never run.
    fn is_ghost_fn(&self, def_id: DefId) -> bool {
        let spec = [
            analyze::annot::logic_path(),
            analyze::annot::predicate_path(),
            analyze::annot::formula_fn_path(),
        ];
        let injected_std = def_id
            .as_local()
            .is_some_and(|local| analyze::is_injected_std(self.tcx, local));
        // The branch `use_lemma!` takes and the markers `ghost!` and `choose!` expand to are model
        // operations wherever they are defined: `std.rs` compiled as a source file
        // (THRUST_NO_INJECT_STD) defines its own, which its laws' proofs use.
        let model_operation = (injected_std
            && analyze::annot::has_thrust_attr(
                self.tcx,
                def_id,
                &analyze::annot::model_operation_path(),
            ))
            || Some(def_id) == self.proof_branch;
        let marker = self.markers.contains(&Some(def_id));
        spec.iter()
            .any(|path| analyze::annot::has_thrust_attr(self.tcx, def_id, path))
            || marker
            || model_operation
    }

    /// The lemmas and the laws `lemma` calls, after checking that it calls nothing else that
    /// could fail to terminate.
    fn proof_calls(&self, lemma: LocalDefId) -> ProofCalls<'tcx> {
        let body = self.tcx.optimized_mir(lemma);
        let dcx = self.tcx.dcx();
        if rustc_data_structures::graph::is_cyclic(&body.basic_blocks) {
            dcx.span_err(
                loop_span(body),
                "a lemma or a law's proof cannot contain a loop",
            );
        }
        let mut calls = ProofCalls::default();
        for data in body.basic_blocks.iter() {
            let terminator = data.terminator();
            match &terminator.kind {
                TerminatorKind::Call { func, fn_span, .. } => {
                    self.add_call(&mut calls, lemma, func, *fn_span)
                }
                TerminatorKind::Drop { place, .. } => {
                    self.check_drop(place.ty(body, self.tcx).ty, terminator.source_info.span)
                }
                _ => {}
            }
        }
        calls
    }

    /// Adds a call in `lemma` to `calls`, after checking that the callee is one a lemma may
    /// call.
    fn add_call(
        &self,
        calls: &mut ProofCalls<'tcx>,
        lemma: LocalDefId,
        func: &mir::Operand<'tcx>,
        span: rustc_span::Span,
    ) {
        let dcx = self.tcx.dcx();
        let Some((def_id, args)) = func.const_fn_def() else {
            dcx.span_err(span, CALLEE_ERROR);
            return;
        };
        if let Some((closure, closure_args)) = quantified_use_closure(func, self.forall_marker) {
            self.add_quantified_use(calls, lemma, closure, closure_args, span);
            return;
        }
        if self.is_ghost_fn(def_id) {
            return;
        }
        if self.is_law_at_type_param(def_id, args) {
            calls.laws.push(Call { def_id, args, span });
            return;
        }
        let Some((def_id, args)) = self.resolve_trait_lemma(lemma, def_id, args, span) else {
            return;
        };
        let Some(local) = def_id
            .as_local()
            .filter(|_| self.is_lemma(def_id) || self.is_lemma_rec(def_id))
        else {
            dcx.span_err(span, CALLEE_ERROR);
            return;
        };
        if self.is_lemma(def_id) {
            if local == lemma {
                dcx.span_err(
                    span,
                    "a lemma calling itself needs #[thrust_macros::variant(..)]",
                );
                return;
            }
            calls.lemmas.push(Call { def_id, args, span });
            return;
        }
        // The companion has the lemma's generics and calls it at its own arguments.
        let target = self.rec_target(local);
        if target != lemma {
            calls.lemmas.push(Call {
                def_id: target.to_def_id(),
                args,
                span,
            });
            return;
        }
        // The variant's decrease is proved at every call of the companion in the lemma's body,
        // whoever wrote it (`analyze::basic_block`); the plain call reads as the lemma's own.
        if !callee_span(func).from_expansion() {
            dcx.span_warn(
                span,
                "a lemma's recursive call names the companion of the lemma; write the plain \
                 call of the lemma itself, which #[thrust_macros::variant(..)] redirects to it",
            );
        }
        // A recursive call at other arguments could use a law at a larger type at each step.
        let identity = mir_ty::GenericArgs::identity_for_item(self.tcx, lemma);
        if self.tcx.erase_regions(args) != self.tcx.erase_regions(identity) {
            dcx.span_err(
                span,
                "a lemma's recursive call is at the lemma's own generic arguments",
            );
        }
    }

    /// Adds the lemma a quantified use in `lemma` makes (`use_lemma!(forall(..))`) to `calls`, as a
    /// call of it: the lemma's proof rests on it at every value of the binders. The lemma itself
    /// is not one, since no variant is checked at the values a quantified use takes.
    fn add_quantified_use(
        &self,
        calls: &mut ProofCalls<'tcx>,
        lemma: LocalDefId,
        closure: DefId,
        closure_args: mir_ty::GenericArgsRef<'tcx>,
        span: rustc_span::Span,
    ) {
        let typing_env = mir_ty::TypingEnv::post_analysis(self.tcx, lemma);
        let quantified = match quantified_use(self.tcx, typing_env, closure, closure_args) {
            Ok(quantified) => quantified,
            Err((span, msg)) => {
                self.tcx.dcx().span_err(span, msg);
                return;
            }
        };
        let Some((def_id, args)) =
            self.resolve_trait_lemma(lemma, quantified.lemma, quantified.generic_args, span)
        else {
            return;
        };
        let Some(local) = def_id.as_local().filter(|_| self.is_lemma(def_id)) else {
            self.tcx.dcx().span_err(span, CALLEE_ERROR);
            return;
        };
        if local == lemma {
            self.tcx.dcx().span_err(
                span,
                "a lemma cannot use itself in `use_lemma!(forall(..))`: no variant is checked at the \
                 values it quantifies over",
            );
            return;
        }
        calls.lemmas.push(Call { def_id, args, span });
    }

    /// Whether `func` is the marker of a quantified use (`use_lemma!(forall(..))`), after reporting
    /// what makes the use wrong. A wrong one still stands for the branch's lemma call, so that
    /// the branch is not reported too.
    fn is_checked_quantified_use(&self, func: &mir::Operand<'tcx>) -> bool {
        let Some((closure, closure_args)) = quantified_use_closure(func, self.forall_marker) else {
            return false;
        };
        let typing_env = mir_ty::TypingEnv::post_analysis(self.tcx, closure);
        if let Err((span, msg)) = quantified_use(self.tcx, typing_env, closure, closure_args) {
            self.tcx.dcx().span_err(span, msg);
        }
        true
    }

    /// The function a call of a trait's lemma runs: the impl's lemma, or the trait's default body
    /// at the impl's arguments. A call that resolves to no impl, at a type parameter, could run
    /// any impl's, which [`Self::check_acyclic`] and [`Self::check_law_uses`] cannot follow, and is
    /// rejected. A call of a free function is its own.
    fn resolve_trait_lemma(
        &self,
        caller: LocalDefId,
        def_id: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
        span: rustc_span::Span,
    ) -> Option<(DefId, mir_ty::GenericArgsRef<'tcx>)> {
        if self.tcx.trait_of_assoc(def_id).is_none() || !self.is_lemma(def_id) {
            return Some((def_id, args));
        }
        let typing_env = mir_ty::TypingEnv::post_analysis(self.tcx, caller);
        if let Ok(Some(instance)) =
            mir_ty::Instance::try_resolve(self.tcx, typing_env, def_id, args)
        {
            return Some((instance.def_id(), instance.args));
        }
        self.tcx.dcx().span_err(
            span,
            "a lemma or a law's proof calls a trait's lemma only at a type that selects its impl",
        );
        None
    }

    /// An impl's definition of a trait's lemma is a lemma too, as Creusot and Verus require an
    /// impl item to have its trait item's mode: a call of the trait's lemma runs it, and its
    /// contract is assumed where it does not run.
    fn check_impl_lemmas(&self) {
        for &def_id in self.tcx.mir_keys(()) {
            let trait_item = self
                .tcx
                .opt_associated_item(def_id.to_def_id())
                .and_then(|item| item.trait_item_def_id);
            let Some(trait_item) = trait_item else {
                continue;
            };
            if self.is_lemma(trait_item) && !self.is_lemma(def_id.to_def_id()) {
                self.tcx.dcx().span_err(
                    self.tcx.def_span(def_id),
                    "an impl's definition of a trait's lemma is a `#[thrust_macros::lemma]` too",
                );
            }
        }
    }

    fn check_drop(&self, ty: mir_ty::Ty<'tcx>, span: rustc_span::Span) {
        let runs_local_code = self
            .contained_types(ty)
            .into_iter()
            .any(|ty| match ty.kind() {
                mir_ty::Adt(adt, _) => self
                    .tcx
                    .adt_destructor(adt.did())
                    .is_some_and(|dtor| dtor.did.is_local()),
                _ => false,
            });
        if runs_local_code {
            self.tcx.dcx().span_err(
                span,
                "a lemma cannot drop a value whose destructor is in the crate",
            );
        }
    }

    /// The lemma a `#[thrust::lemma_rec]` companion calls. The checks of a proof's calls go on from
    /// that lemma, so the companion has to be what `#[thrust_macros::variant]` writes, one call of
    /// it: one written by hand could loop or call something else unseen.
    fn rec_target(&self, rec: LocalDefId) -> LocalDefId {
        let body = self.tcx.optimized_mir(rec);
        let callees: Vec<_> = body
            .basic_blocks
            .iter()
            .filter_map(|data| match &data.terminator().kind {
                TerminatorKind::Call { func, .. } => Some(func.const_fn_def()),
                _ => None,
            })
            .collect();
        match callees[..] {
            [Some((lemma, _))]
                if self.is_lemma(lemma)
                    && !rustc_data_structures::graph::is_cyclic(&body.basic_blocks) =>
            {
                lemma.expect_local()
            }
            _ => self.tcx.dcx().span_fatal(
                self.tcx.def_span(rec),
                "`#[thrust::lemma_rec]` marks the companion that `#[thrust_macros::variant(..)]` \
                 writes, which only calls its lemma",
            ),
        }
    }

    fn check_acyclic(&self, lemmas: &[LocalDefId], calls: &Calls<'tcx>) {
        let mut done = Vec::new();
        for &lemma in lemmas {
            self.visit(lemma, calls, &mut Vec::new(), &mut done);
        }
    }

    fn visit(
        &self,
        lemma: LocalDefId,
        calls: &Calls<'tcx>,
        path: &mut Vec<LocalDefId>,
        done: &mut Vec<LocalDefId>,
    ) {
        if done.contains(&lemma) {
            return;
        }
        path.push(lemma);
        for call in calls.get(&lemma).into_iter().flat_map(|c| &c.lemmas) {
            let callee = call.def_id.expect_local();
            if path.contains(&callee) {
                self.tcx.dcx().span_err(
                    call.span,
                    "mutual recursion between lemmas is not supported",
                );
                continue;
            }
            self.visit(callee, calls, path, done);
        }
        path.pop();
        done.push(lemma);
    }

    /// A law's proof uses a law only at a type parameter strictly inside the impl's self type
    /// (`T` of `Wrap<T>`), directly or through the lemmas it calls, at the arguments it calls
    /// them at. The proof of a law at a type then rests only on laws at smaller types, so the
    /// proofs are well-founded. A trait's default body is checked at each impl that inherits it,
    /// with the impl's arguments; a law at one of the law's own type parameters could be the
    /// law at the impl's self type, and is rejected.
    fn check_law_uses(&self, lemmas: &[LocalDefId], calls: &Calls<'tcx>) {
        let mut memo = HashMap::new();
        for &proof in lemmas {
            if !self.is_law_proof(proof.to_def_id()) {
                continue;
            }
            let uses = self.proof_law_uses(proof, calls, &mut memo);
            match self.tcx.impl_of_assoc(proof.to_def_id()) {
                Some(impl_did) => {
                    let identity = mir_ty::GenericArgs::identity_for_item(self.tcx, proof);
                    self.check_law_uses_at_impl(proof, impl_did, identity, &uses);
                }
                None => {
                    for (impl_did, args) in self.inheriting_impls(proof.to_def_id()) {
                        self.check_law_uses_at_impl(proof, impl_did, args, &uses);
                    }
                }
            }
        }
    }

    /// The laws `proof` uses, at arguments in its own parameters, each with the span of the
    /// call in `proof` that uses it: its own calls of laws, and those of the lemmas it calls.
    fn proof_law_uses(
        &self,
        proof: LocalDefId,
        calls: &Calls<'tcx>,
        memo: &mut HashMap<LocalDefId, Vec<Call<'tcx>>>,
    ) -> Vec<(Call<'tcx>, Option<DefId>)> {
        let Some(proof_calls) = calls.get(&proof) else {
            return Vec::new();
        };
        let direct = proof_calls.laws.iter().map(|call| (*call, None));
        let through_lemmas = proof_calls.lemmas.iter().flat_map(|call| {
            let uses = self.lemma_law_uses(call.def_id.expect_local(), calls, memo);
            uses.into_iter().map(move |law| {
                let args = mir_ty::EarlyBinder::bind(law.args).instantiate(self.tcx, call.args);
                let law = Call {
                    def_id: law.def_id,
                    args,
                    span: call.span,
                };
                (law, Some(call.def_id))
            })
        });
        direct.chain(through_lemmas).collect()
    }

    /// The laws `lemma` uses, directly or through the lemmas it calls, at arguments in its own
    /// parameters. A cycle among lemmas is reported by [`Self::check_acyclic`] and adds nothing.
    fn lemma_law_uses(
        &self,
        lemma: LocalDefId,
        calls: &Calls<'tcx>,
        memo: &mut HashMap<LocalDefId, Vec<Call<'tcx>>>,
    ) -> Vec<Call<'tcx>> {
        if let Some(uses) = memo.get(&lemma) {
            return uses.clone();
        }
        memo.insert(lemma, Vec::new());
        let uses: Vec<_> = self
            .proof_law_uses(lemma, calls, memo)
            .into_iter()
            .map(|(law, _)| law)
            .collect();
        memo.insert(lemma, uses.clone());
        uses
    }

    /// The local impls that inherit the trait's default body `law` (not the body of an impl they
    /// specialize), each with the arguments that body is checked at there: the impl's trait
    /// arguments, and the law's own parameters.
    fn inheriting_impls(&self, law: DefId) -> Vec<(DefId, mir_ty::GenericArgsRef<'tcx>)> {
        let Some(trait_did) = self.tcx.trait_of_assoc(law) else {
            return Vec::new();
        };
        let impls = self.tcx.all_local_trait_impls(()).get(&trait_did);
        impls
            .into_iter()
            .flatten()
            .map(|impl_local| impl_local.to_def_id())
            .filter(|impl_did| {
                !self
                    .tcx
                    .impl_item_implementor_ids(*impl_did)
                    .contains_key(&law)
                    && !analyze::crate_::defined_by_parent_impl(self.tcx, *impl_did, law)
            })
            .map(|impl_did| {
                let trait_ref = self
                    .tcx
                    .impl_trait_ref(impl_did)
                    .unwrap()
                    .instantiate_identity();
                let args = mir_ty::GenericArgs::identity_for_item(self.tcx, law).rebase_onto(
                    self.tcx,
                    trait_did,
                    trait_ref.args,
                );
                (impl_did, args)
            })
            .collect()
    }

    /// Checks the law uses of `proof`, read at `args`, against the self type of `impl_did`.
    fn check_law_uses_at_impl(
        &self,
        proof: LocalDefId,
        impl_did: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
        uses: &[(Call<'tcx>, Option<DefId>)],
    ) {
        let self_ty = self.tcx.type_of(impl_did).instantiate_identity();
        let own_params = self.tcx.generics_of(proof).parent_count;
        for (law, lemma) in uses {
            let at_own_param = matches!(
                law.args.type_at(0).kind(),
                mir_ty::Param(param) if param.index as usize >= own_params
            );
            let law_args = mir_ty::EarlyBinder::bind(law.args).instantiate(self.tcx, args);
            let ty = law_args.type_at(0);
            let inside = matches!(ty.kind(), mir_ty::Param(_))
                && self_ty != ty
                && self_ty.walk().any(|arg| arg.as_type() == Some(ty));
            if inside && !at_own_param {
                continue;
            }
            let through = lemma
                .map(|lemma| format!(" through `{}`", self.tcx.def_path_str(lemma)))
                .unwrap_or_default();
            self.tcx
                .dcx()
                .struct_span_err(
                    law.span,
                    format!(
                        "a law's proof uses a law only at a type parameter strictly inside the \
                         impl's self type `{self_ty}`, but this one uses `{}`{through}",
                        self.tcx.def_path_str_with_args(law.def_id, law_args),
                    ),
                )
                .with_span_note(self.tcx.def_span(impl_did), "in the proof for this impl")
                .emit();
        }
    }

    /// Each use of `__proof_branch` in `def_id` is the condition of a `use_lemma!` branch: the
    /// branch taken on it makes one lemma call and nothing else the program after it can see,
    /// so that not running it leaves the program as the analysis describes it.
    fn check_proof_branches(&self, def_id: LocalDefId, proof_branch: DefId) {
        let body = self.tcx.optimized_mir(def_id);
        let mut uses = Uses {
            proof_branch,
            local_blocks: HashMap::new(),
            proof_branch_constants: 0,
        };
        uses.visit_body(body);
        let mut calls = 0;
        for (block, data) in body.basic_blocks.iter_enumerated() {
            let TerminatorKind::Call {
                func,
                destination,
                target,
                fn_span,
                ..
            } = &data.terminator().kind
            else {
                continue;
            };
            if func.const_fn_def().map(|(def_id, _)| def_id) != Some(proof_branch) {
                continue;
            }
            calls += 1;
            if !self.is_proof_branch(body, &uses, block, *destination, *target) {
                self.tcx.dcx().span_err(
                    *fn_span,
                    "`__proof_branch()` is only the condition of a `use_lemma!`, which makes one lemma call",
                );
            }
        }
        if uses.proof_branch_constants != calls {
            self.tcx.dcx().span_err(
                body.span,
                "`__proof_branch` is only called, by `use_lemma!`",
            );
        }
    }

    fn is_proof_branch(
        &self,
        body: &mir::Body<'tcx>,
        uses: &Uses,
        call: mir::BasicBlock,
        destination: mir::Place<'tcx>,
        target: Option<mir::BasicBlock>,
    ) -> bool {
        let (Some(switch), Some(cond)) = (target, destination.as_local()) else {
            return false;
        };
        let data = &body.basic_blocks[switch];
        if !data.statements.iter().all(|stmt| is_marker(&stmt.kind)) {
            return false;
        }
        let TerminatorKind::SwitchInt { discr, targets } = &data.terminator().kind else {
            return false;
        };
        if discr.place().and_then(|place| place.as_local()) != Some(cond) {
            return false;
        }
        let [(0, join)] = targets.iter().collect::<Vec<_>>()[..] else {
            return false;
        };
        if !uses.only_in(cond, &[call, switch]) {
            return false;
        }
        let Some((path, assigned)) = self.lemma_call_path(body, switch, targets.otherwise(), join)
        else {
            return false;
        };
        assigned.into_iter().all(|local| uses.only_in(local, &path))
    }

    /// The blocks from `then` to `join`, and the locals they assign, when the blocks form a
    /// straight path entered only from `switch` and do nothing but assign locals and make one
    /// call, of a lemma.
    fn lemma_call_path(
        &self,
        body: &mir::Body<'tcx>,
        switch: mir::BasicBlock,
        then: mir::BasicBlock,
        join: mir::BasicBlock,
    ) -> Option<(Vec<mir::BasicBlock>, Vec<mir::Local>)> {
        let predecessors = body.basic_blocks.predecessors();
        let mut path = Vec::new();
        let mut assigned = Vec::new();
        let mut lemma_calls = 0;
        let (mut prev, mut block) = (switch, then);
        while block != join {
            if path.contains(&block) || predecessors[block].as_slice() != [prev] {
                return None;
            }
            let data = &body.basic_blocks[block];
            for stmt in &data.statements {
                match &stmt.kind {
                    mir::StatementKind::Assign(assign) => assigned.push(assign.0.as_local()?),
                    kind if is_marker(kind) => {}
                    _ => return None,
                }
            }
            let next = match &data.terminator().kind {
                TerminatorKind::Goto { target } => *target,
                TerminatorKind::Call {
                    func,
                    destination,
                    target: Some(target),
                    ..
                } if func
                    .const_fn_def()
                    .is_some_and(|(def_id, _)| self.is_lemma(def_id))
                    || self.is_checked_quantified_use(func) =>
                {
                    lemma_calls += 1;
                    assigned.push(destination.as_local()?);
                    *target
                }
                _ => return None,
            };
            path.push(block);
            prev = block;
            block = next;
        }
        (lemma_calls == 1).then_some((path, assigned))
    }
}

/// A quantified use of a lemma, `use_lemma!(forall(|xs| lemma(args)))`: the closure
/// `thrust_macros` passes to the marker `__lemma_forall_marker`, as its HIR reads.
///
/// The closure takes the binders as one tuple of plain bindings, and its body calls the lemma by
/// path with arguments that are each a binder or a value the closure captures by value, at the
/// type of the lemma's parameter. The use stands for the lemma's contract at every value of the
/// binders, as Dafny's `forall x | P(x) ensures Q(x) { Lemma(x); }`, Verus's
/// `assert forall|x| P(x) implies Q(x) by { lemma(x); }` and Creusot's lemmas, which it emits as
/// Why3 axioms quantified over their parameters (`spec_axioms` in
/// `creusot/src/backend/logic.rs`), state it.
pub struct QuantifiedUse<'tcx> {
    /// The lemma the closure calls, as the call names it.
    pub lemma: DefId,
    /// The lemma's generic arguments, at the closure's arguments.
    pub generic_args: mir_ty::GenericArgsRef<'tcx>,
    /// What each argument of the call is.
    pub args: Vec<QuantifiedArg>,
    /// The number of binders.
    pub binders: usize,
}

/// An argument of the lemma call of a [`QuantifiedUse`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuantifiedArg {
    /// The binder of this index.
    Bound(usize),
    /// The capture of this index of the closure: a value evaluated before the use.
    Captured(usize),
}

/// The closure a call of `func` passes to the marker of a quantified use, when `func` is that
/// marker (`forall_marker`).
pub fn quantified_use_closure<'tcx>(
    func: &mir::Operand<'tcx>,
    forall_marker: Option<DefId>,
) -> Option<(DefId, mir_ty::GenericArgsRef<'tcx>)> {
    let (def_id, args) = func.const_fn_def()?;
    if Some(def_id) != forall_marker {
        return None;
    }
    match *args.type_at(1).kind() {
        mir_ty::TyKind::Closure(closure, closure_args) => Some((closure, closure_args)),
        _ => None,
    }
}

/// Whether `closure` is the closure of a quantified use: the argument of a call of the marker
/// `forall_marker`. Its body is not analyzed: the analysis reads it as the statement it stands
/// for ([`quantified_use`]).
pub fn is_quantified_use_closure(
    tcx: TyCtxt<'_>,
    closure: LocalDefId,
    forall_marker: Option<DefId>,
) -> bool {
    if forall_marker.is_none() || !tcx.is_closure_like(closure.to_def_id()) {
        return false;
    }
    let hir_id = tcx.local_def_id_to_hir_id(closure);
    let rustc_hir::Node::Expr(call) = tcx.parent_hir_node(hir_id) else {
        return false;
    };
    let rustc_hir::ExprKind::Call(func, [arg]) = call.kind else {
        return false;
    };
    if arg.hir_id != hir_id {
        return false;
    }
    let func_ty = tcx.typeck(closure).node_type(func.hir_id);
    matches!(*func_ty.kind(), mir_ty::TyKind::FnDef(def_id, _) if Some(def_id) == forall_marker)
}

/// The quantified use the closure `closure` at `closure_args` stands for, or the span and the
/// message of what makes it not one.
pub fn quantified_use<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    closure: DefId,
    closure_args: mir_ty::GenericArgsRef<'tcx>,
) -> Result<QuantifiedUse<'tcx>, (rustc_span::Span, String)> {
    let local = closure
        .as_local()
        .ok_or_else(|| (tcx.def_span(closure), FORALL_FORM_ERROR.to_owned()))?;
    let body = tcx.hir_body_owned_by(local);
    let binders = quantified_binders(body)?;
    let call = peel_closure_body(body.value);
    let rustc_hir::ExprKind::Call(func, call_args) = call.kind else {
        return Err((call.span, FORALL_FORM_ERROR.to_owned()));
    };
    let typeck = tcx.typeck(local);
    let func_ty = tcx.instantiate_and_normalize_erasing_regions(
        closure_args,
        typing_env,
        mir_ty::EarlyBinder::bind(typeck.node_type(func.hir_id)),
    );
    let mir_ty::TyKind::FnDef(lemma, generic_args) = *func_ty.kind() else {
        return Err((
            func.span,
            "`use_lemma!(forall(..))` calls a lemma named by its path".to_owned(),
        ));
    };
    if !analyze::annot::has_thrust_attr(tcx, lemma, &analyze::annot::lemma_path()) {
        return Err((
            func.span,
            format!(
                "`use_lemma!(forall(..))` uses a lemma, and `{}` is not one: declare it with \
                 `#[thrust_macros::lemma]`",
                tcx.def_path_str(lemma)
            ),
        ));
    }
    let captures = tcx.closure_captures(local);
    let args = call_args
        .iter()
        .map(|arg| quantified_arg(typeck, &binders, captures, arg))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(QuantifiedUse {
        lemma,
        generic_args,
        args,
        binders: binders.len(),
    })
}

const FORALL_FORM_ERROR: &str =
    "`__lemma_forall_marker` takes the closure `use_lemma!(forall(|xs| lemma(args)))` makes";

/// The bindings of the binders, from the closure's one tuple parameter.
fn quantified_binders(
    body: &rustc_hir::Body<'_>,
) -> Result<Vec<rustc_hir::HirId>, (rustc_span::Span, String)> {
    let form_error = || (body.value.span, FORALL_FORM_ERROR.to_owned());
    let [param] = body.params else {
        return Err(form_error());
    };
    let rustc_hir::PatKind::Tuple(pats, dotdot) = param.pat.kind else {
        return Err(form_error());
    };
    if dotdot.as_opt_usize().is_some() {
        return Err(form_error());
    }
    pats.iter()
        .map(|pat| match pat.kind {
            rustc_hir::PatKind::Binding(rustc_hir::BindingMode::NONE, hir_id, _, None) => {
                Ok(hir_id)
            }
            _ => Err((pat.span, FORALL_FORM_ERROR.to_owned())),
        })
        .collect()
}

/// The expression a closure's body is, out of the block and the temporaries scope rustc may wrap
/// it in.
fn peel_closure_body<'hir>(mut expr: &'hir rustc_hir::Expr<'hir>) -> &'hir rustc_hir::Expr<'hir> {
    loop {
        expr = match expr.kind {
            rustc_hir::ExprKind::DropTemps(inner) => inner,
            rustc_hir::ExprKind::Block(
                rustc_hir::Block {
                    stmts: [],
                    expr: Some(inner),
                    ..
                },
                None,
            ) => inner,
            _ => return expr,
        };
    }
}

/// What the argument `arg` of a quantified use's call is: a binder, or a capture by value of a
/// whole variable, passed at its own type.
fn quantified_arg<'tcx>(
    typeck: &mir_ty::TypeckResults<'tcx>,
    binders: &[rustc_hir::HirId],
    captures: &[&mir_ty::CapturedPlace<'tcx>],
    arg: &rustc_hir::Expr<'_>,
) -> Result<QuantifiedArg, (rustc_span::Span, String)> {
    if !typeck.expr_adjustments(arg).is_empty() {
        return Err((
            arg.span,
            format!(
                "`use_lemma!(forall(..))` passes this argument at `{}`, another type than its own \
                 (`{}`): convert it before the use",
                typeck.expr_ty_adjusted(arg),
                typeck.expr_ty(arg)
            ),
        ));
    }
    let arg_error = || {
        (
            arg.span,
            "an argument of the lemma in `use_lemma!(forall(..))` is a quantified value or a value \
             evaluated before the use"
                .to_owned(),
        )
    };
    let rustc_hir::ExprKind::Path(rustc_hir::QPath::Resolved(None, path)) = arg.kind else {
        return Err(arg_error());
    };
    let rustc_hir::def::Res::Local(hir_id) = path.res else {
        return Err(arg_error());
    };
    if let Some(index) = binders.iter().position(|binder| *binder == hir_id) {
        return Ok(QuantifiedArg::Bound(index));
    }
    captures
        .iter()
        .position(|capture| {
            capture.get_root_variable() == hir_id
                && capture.place.projections.is_empty()
                && matches!(capture.info.capture_kind, mir_ty::UpvarCapture::ByValue)
        })
        .map(QuantifiedArg::Captured)
        .ok_or_else(arg_error)
}

const CALLEE_ERROR: &str = "a lemma or a law's proof calls only lemmas, logic functions, \
     predicates, model operations and laws at a type parameter";

/// The `unsafe` blocks written in a body, and the raw pointers it takes (`&raw`).
struct UnsafeFinder {
    spans: Vec<rustc_span::Span>,
}

impl<'tcx> rustc_hir::intravisit::Visitor<'tcx> for UnsafeFinder {
    fn visit_block(&mut self, block: &'tcx rustc_hir::Block<'tcx>) {
        if let rustc_hir::BlockCheckMode::UnsafeBlock(rustc_hir::UnsafeSource::UserProvided) =
            block.rules
        {
            self.spans.push(block.span);
        }
        rustc_hir::intravisit::walk_block(self, block);
    }

    fn visit_expr(&mut self, expr: &'tcx rustc_hir::Expr<'tcx>) {
        if let rustc_hir::ExprKind::AddrOf(rustc_hir::BorrowKind::Raw, _, _) = expr.kind {
            self.spans.push(expr.span);
        }
        rustc_hir::intravisit::walk_expr(self, expr);
    }
}

/// The span of the callee a call names.
fn callee_span(func: &mir::Operand<'_>) -> rustc_span::Span {
    match func {
        mir::Operand::Constant(constant) => constant.span,
        mir::Operand::Copy(_) | mir::Operand::Move(_) => rustc_span::DUMMY_SP,
    }
}

fn is_marker(kind: &mir::StatementKind<'_>) -> bool {
    matches!(
        kind,
        mir::StatementKind::StorageLive(_)
            | mir::StatementKind::StorageDead(_)
            | mir::StatementKind::Nop
    )
}

/// The blocks each local is mentioned in, and how often `__proof_branch` appears as a value.
struct Uses {
    proof_branch: DefId,
    local_blocks: HashMap<mir::Local, Vec<mir::BasicBlock>>,
    proof_branch_constants: usize,
}

impl Uses {
    fn only_in(&self, local: mir::Local, blocks: &[mir::BasicBlock]) -> bool {
        self.local_blocks
            .get(&local)
            .into_iter()
            .flatten()
            .all(|block| blocks.contains(block))
    }
}

impl<'tcx> Visitor<'tcx> for Uses {
    fn visit_local(
        &mut self,
        local: mir::Local,
        _context: mir::visit::PlaceContext,
        location: mir::Location,
    ) {
        self.local_blocks
            .entry(local)
            .or_default()
            .push(location.block);
    }

    fn visit_var_debug_info(&mut self, _var_debug_info: &mir::VarDebugInfo<'tcx>) {}

    fn visit_const_operand(
        &mut self,
        constant: &mir::ConstOperand<'tcx>,
        _location: mir::Location,
    ) {
        if let mir_ty::FnDef(def_id, _) = constant.const_.ty().kind() {
            if *def_id == self.proof_branch {
                self.proof_branch_constants += 1;
            }
        }
    }
}

/// The span of a jump back to a loop header in `body`.
fn loop_span(body: &mir::Body<'_>) -> rustc_span::Span {
    let dominators = body.basic_blocks.dominators();
    body.basic_blocks
        .iter_enumerated()
        .find_map(|(block, data)| {
            let terminator = data.terminator();
            terminator
                .successors()
                .any(|succ| dominators.dominates(succ, block))
                .then_some(terminator.source_info.span)
        })
        .unwrap_or(body.span)
}
