//! Where a type with an invariant (std.rs's `Invariant`) meets code that does not check it.
//!
//! The invariant is conjoined to a contract at the positions where the signature has the type
//! (`local_def::Analyzer::conjoin_type_invariants`), read on the signature at the instance. A
//! contract established over type parameters has no conjunct where it has a type parameter. In a
//! crate with an `Invariant` impl every generic body is therefore analyzed at each instance
//! ([`analyze::Analyzer::per_instance_generics`]). What is left is code Thrust does not analyze:
//! its contract may not promise an invariant at an instance
//! ([`analyze::Analyzer::stop_promised_invariant`]), and what it runs may not assume one
//! ([`analyze::Analyzer::stop_invariant_assumed_unanalyzed`]).

use std::collections::{HashMap, HashSet};

use rustc_middle::ty::{self as mir_ty, TyCtxt};
use rustc_span::def_id::DefId;

use crate::analyze;

impl<'tcx> analyze::Analyzer<'tcx> {
    /// The impl item of std.rs's `Invariant::invariant` at `ty` in `owner_fn_id`'s environment:
    /// `ty`'s invariant, which contracts conjoin. `None` when no impl resolves, and for a type
    /// whose values have one model (a singleton sort), whose invariant is left out.
    pub fn type_invariant_instance(
        &self,
        ty: mir_ty::Ty<'tcx>,
        owner_fn_id: DefId,
    ) -> Option<mir_ty::Instance<'tcx>> {
        use mir_ty::TypeVisitableExt as _;
        let inv_did = self.crate_type_invariant()?;
        if ty.has_escaping_bound_vars() {
            return None;
        }
        let typing_env =
            analyze::predicate_typing_env(self.tcx, owner_fn_id, self.def_ids().model_ty());
        let args = self.tcx.mk_args(&[ty.into()]);
        let instance = mir_ty::Instance::try_resolve(self.tcx, typing_env, inv_did, args)
            .ok()
            .flatten()
            .filter(|instance| instance.def_id() != inv_did)?;
        let singleton = self
            .type_builder(self.def_ids(), owner_fn_id)
            .build(ty)
            .to_sort()
            .is_singleton();
        (!singleton).then_some(instance)
    }

    /// The `invariant` predicate of std.rs's `Invariant`, when an impl of it exists in the crate.
    pub(super) fn crate_type_invariant(&self) -> Option<DefId> {
        let trait_did = self.def_ids().type_invariant()?;
        self.tcx.all_impls(trait_did).next()?;
        invariant_pred(self.tcx, trait_did)
    }

    /// A type with an invariant ([`Self::type_invariant_instance`]) that `roots` hold once
    /// normalized (which reveals opaque types): one of them, or a type among their generic
    /// arguments, references, tuples, arrays, slices, function pointers, and the signatures of
    /// function items and closures, whose results reach a trait method through
    /// `FnOnce::Output`. A closure's captures and an ADT's fields are not looked into.
    fn invariant_type_in(
        &self,
        roots: impl IntoIterator<Item = mir_ty::Ty<'tcx>>,
        owner_fn_id: DefId,
    ) -> Option<mir_ty::Ty<'tcx>> {
        let tcx = self.tcx;
        self.crate_type_invariant()?;
        let typing_env = analyze::predicate_typing_env(tcx, owner_fn_id, self.def_ids().model_ty());
        let normalize = |ty: mir_ty::Ty<'tcx>| {
            let ty = tcx.erase_regions(ty);
            tcx.try_normalize_erasing_regions(typing_env, ty)
                .unwrap_or(ty)
        };
        let mut pending: Vec<_> = roots.into_iter().map(normalize).collect();
        let mut seen = HashSet::new();
        while let Some(root) = pending.pop() {
            let mut walker = root.walk();
            while let Some(arg) = walker.next() {
                let Some(ty) = arg.as_type() else {
                    continue;
                };
                if !seen.insert(ty) {
                    walker.skip_current_subtree();
                    continue;
                }
                if self.type_invariant_instance(ty, owner_fn_id).is_some() {
                    return Some(ty);
                }
                match ty.kind() {
                    mir_ty::TyKind::Closure(_, closure_args) => {
                        walker.skip_current_subtree();
                        let closure = closure_args.as_closure();
                        pending.extend(closure.parent_args().iter().filter_map(|a| a.as_type()));
                        pending.push(normalize(closure.sig_as_fn_ptr_ty()));
                    }
                    mir_ty::TyKind::FnDef(def_id, fn_args) => {
                        let sig = tcx.fn_sig(*def_id).instantiate(tcx, fn_args);
                        let sig = tcx.instantiate_bound_regions_with_erased(sig);
                        pending.extend(sig.inputs_and_output.iter().map(normalize));
                    }
                    _ => {}
                }
            }
        }
        None
    }

    /// Stops when the contract of `local_def_id` (the def `def_id`'s contract comes from) at
    /// `generic_args`, used by `caller_def_id` without a body analyzed there (std code, a trusted
    /// function, a derived method), promises a type's invariant: of its result, or of a `&mut`
    /// parameter's final value. The contract was established over type parameters, where it has
    /// no such conjunct. `call_args` are the call's arguments of `def_id`, which the error names.
    pub fn stop_promised_invariant(
        &mut self,
        def_id: DefId,
        call_args: mir_ty::GenericArgsRef<'tcx>,
        local_def_id: rustc_span::def_id::LocalDefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) {
        if self.crate_type_invariant().is_none()
            || generic_args.types().next().is_none()
            || self.is_derived_clone(def_id)
        {
            return;
        }
        let own_trusted = self.is_own_trusted_fn(def_id);
        let promised = {
            let mut analyzer = self.local_def_analyzer(local_def_id);
            analyzer
                .owner_fn_id(caller_def_id)
                .generic_args(generic_args);
            if own_trusted {
                analyzer.invariant_promised_over_parameters()
            } else {
                analyzer.invariant_in_contract(false)
            }
        };
        let Some(ty) = promised else {
            return;
        };
        self.tcx.dcx().fatal(format!(
            "`{}`, which Thrust does not analyze, would promise the invariant of `{ty}` in `{}`; \
             its contract was written over type parameters, which have none: use it at types \
             without one, or through a function of the crate whose contract states what it keeps",
            self.tcx.def_path_str_with_args(def_id, call_args),
            self.tcx.def_path_str(caller_def_id),
        ))
    }

    /// Whether `def_id` is a function of the crate (not of the injected `std.rs`) marked `#[thrust::trusted]`, whose contract the
    /// crate states itself: unlike a std function's extern spec or a derived method, it names the
    /// positions that carry a type parameter.
    fn is_own_trusted_fn(&self, def_id: DefId) -> bool {
        def_id
            .as_local()
            .is_some_and(|local| !analyze::is_injected_std(self.tcx, local))
            && analyze::is_trusted(self.tcx, def_id)
    }

    /// Whether `def_id` is the `clone` of a derived `Clone`, which keeps the invariant: its
    /// contract makes the result's model that of `*self`, whose invariant it requires.
    pub(super) fn is_derived_clone(&self, def_id: DefId) -> bool {
        let Some(impl_def_id) = self.tcx.impl_of_assoc(def_id) else {
            return false;
        };
        self.tcx.is_automatically_derived(impl_def_id)
            && self.tcx.trait_id_of_impl(impl_def_id) == self.tcx.lang_items().clone_trait()
    }

    /// Stops when code Thrust does not analyze runs crate code that relies on a type's invariant
    /// nobody checked there: a function whose contract requires the invariant (std's
    /// `Option::<C>::clone` running `C::clone`, a derived `PartialEq` of a struct running its field's
    /// `eq`, a trusted function calling one), or a generic destructor, checked once over its type
    /// parameters, at an instance that holds a type with an invariant (std's `unwrap_or` dropping a
    /// `W<C>`), whose calls at a type parameter run impls that assume it. `roots`,
    /// `generic_roots` and `analyzed` are those of [`Self::runs`].
    pub fn stop_invariant_assumed_unanalyzed(
        &mut self,
        roots: Vec<mir_ty::Instance<'tcx>>,
        generic_roots: Vec<DefId>,
        analyzed: impl Fn(DefId) -> bool,
    ) {
        if self.crate_type_invariant().is_none() {
            return;
        }
        let runs = self.runs(roots, generic_roots, analyzed);
        for &run in &runs.found {
            if run.by == RunBy::Analyzed {
                continue;
            }
            if let Some(message) = self.assumed_invariant(run.instance) {
                self.stop_with_path(run, &message, &runs);
            }
        }
    }

    /// What the crate can run, and what runs it. From the roots ([`Self::walk_roots`]) it follows
    /// the calls, trait methods, vtables, drop glue, function pointers and closures each instance
    /// uses, as rustc's monomorphization collector does (`items_of_instance`), static initializers
    /// excepted.
    pub(super) fn runs(
        &self,
        roots: Vec<mir_ty::Instance<'tcx>>,
        generic_roots: Vec<DefId>,
        analyzed: impl Fn(DefId) -> bool,
    ) -> Runs<'tcx> {
        let roots = self.walk_roots(roots, generic_roots, |_| true);
        self.runs_from(&roots, &analyzed, &self.analyzed_instance_set())
    }

    /// [`Self::runs`], where a body is analyzed at an instance only if that covers every run of the
    /// instance. The analysis of a function with an inferred precondition covers the calls it was
    /// made for. A function analyzed only over its type parameters makes its calls over these, so
    /// they are not among them. A closure is covered where the function it is written in is.
    pub(super) fn runs_covered_by_analysis(
        &self,
        roots: Vec<mir_ty::Instance<'tcx>>,
        generic_roots: Vec<DefId>,
        analyzed: impl Fn(DefId) -> bool,
    ) -> Runs<'tcx> {
        let roots = self.walk_roots(roots, generic_roots, |_| true);
        let mut analyzed_at = self.analyzed_instance_set();
        loop {
            let runs = self.runs_from(&roots, &analyzed, &analyzed_at);
            let before = analyzed_at.len();
            self.retain_covered(&mut analyzed_at, &runs, &analyzed);
            if analyzed_at.len() == before {
                return runs;
            }
        }
    }

    /// Removes from `analyzed_at` what a function that `runs` has analyzed only over its type
    /// parameters runs beyond its own analysis: the functions with an inferred precondition that it
    /// names over them, and the closures written in it.
    fn retain_covered(
        &self,
        analyzed_at: &mut HashSet<mir_ty::Instance<'tcx>>,
        runs: &Runs<'tcx>,
        analyzed: &impl Fn(DefId) -> bool,
    ) {
        let over_parameters: HashSet<_> = runs
            .bodies
            .iter()
            .filter(|(run, by)| {
                *by != RunBy::Analyzed
                    && matches!(run.instance.def, mir_ty::InstanceKind::Item(def_id) if analyzed(def_id))
            })
            .map(|(run, _)| run.instance)
            .collect();
        let named: HashSet<_> = over_parameters
            .iter()
            .flat_map(|instance| self.named_over_parameters(*instance))
            .collect();
        analyzed_at.retain(|instance| {
            let def_id = instance.def_id();
            if self.tcx.is_closure_like(def_id) {
                return !over_parameters.contains(&self.enclosing_instance(*instance));
            }
            self.states_precondition(def_id) || !named.contains(instance)
        });
    }

    /// What the body of `instance` runs by a name that mentions its type parameters: the callees
    /// and the drop glue, what a shim among them forwards to, and the functions among their generic
    /// arguments, which they may run.
    fn named_over_parameters(
        &self,
        instance: mir_ty::Instance<'tcx>,
    ) -> HashSet<mir_ty::Instance<'tcx>> {
        use mir_ty::TypeVisitableExt as _;
        use rustc_middle::mir::MentionedItem;

        let typing_env = mir_ty::TypingEnv::fully_monomorphized();
        let resolve = |ty: mir_ty::Ty<'tcx>| {
            let mir_ty::TyKind::FnDef(def_id, args) = *ty.kind() else {
                return None;
            };
            mir_ty::Instance::try_resolve(self.tcx, typing_env, def_id, args)
                .ok()
                .flatten()
        };
        let at_instance = |ty: mir_ty::Ty<'tcx>| {
            instance.instantiate_mir_and_normalize_erasing_regions(
                self.tcx,
                typing_env,
                mir_ty::EarlyBinder::bind(ty),
            )
        };
        let body = self.tcx.instance_mir(instance.def);
        let mentioned = body.mentioned_items().iter();
        let mut pending: Vec<_> = mentioned
            .filter_map(|item| match item.node {
                MentionedItem::Fn(ty) if ty.has_param() => resolve(at_instance(ty)),
                MentionedItem::Drop(ty) if ty.has_param() => Some(
                    mir_ty::Instance::resolve_drop_in_place(self.tcx, at_instance(ty)),
                ),
                _ => None,
            })
            .collect();
        let mut named = HashSet::new();
        while let Some(callee) = pending.pop() {
            if !named.insert(callee) {
                continue;
            }
            if forwards(callee) {
                pending.extend(self.callees(callee));
            }
            let given = callee.args.iter().flat_map(|arg| arg.walk());
            pending.extend(given.filter_map(|arg| resolve(arg.as_type()?)));
        }
        named
    }

    /// The instance of the function that the closure `instance` is written in.
    fn enclosing_instance(&self, instance: mir_ty::Instance<'tcx>) -> mir_ty::Instance<'tcx> {
        let enclosing = self.tcx.typeck_root_def_id(instance.def_id());
        let count = self.tcx.generics_of(enclosing).count();
        let args = self.tcx.mk_args(&instance.args[..count]);
        mir_ty::Instance::new_raw(enclosing, args)
    }

    /// The walk of [`Self::runs`] from the instances `roots`. `analyzed_at` are the instances of
    /// generic defs that count as analyzed.
    fn runs_from(
        &self,
        roots: &[mir_ty::Instance<'tcx>],
        analyzed: &impl Fn(DefId) -> bool,
        analyzed_at: &HashSet<mir_ty::Instance<'tcx>>,
    ) -> Runs<'tcx> {
        let mut runs = Runs::default();
        let mut pending = std::collections::VecDeque::new();
        for &instance in roots {
            let root = Run {
                instance,
                by: RunBy::Analyzed,
            };
            if runs.caller.insert(root, None).is_none() {
                pending.push_back(root);
            }
        }
        while let Some(run) = pending.pop_front() {
            runs.found.push(run);
            if !self.runs_body(run.instance) {
                continue;
            }
            let by = self.body_run_by(run, analyzed, analyzed_at);
            for callee in self.callees(run.instance) {
                let next = Run {
                    instance: callee,
                    by,
                };
                if let std::collections::hash_map::Entry::Vacant(entry) = runs.caller.entry(next) {
                    entry.insert(Some(run));
                    pending.push_back(next);
                }
            }
            runs.bodies.push((run, by));
        }
        runs
    }

    /// What the code in the body of `run` is. A body is analyzed when `analyzed` says so of its
    /// def and, for a generic def, when the instance is in `analyzed_at`; at another instance it is
    /// not analyzed, whoever runs it. Drop glue or a shim that forwards a call (to a function
    /// pointer, a closure, a vtable entry) runs its callees on behalf of whoever runs it. The
    /// `clone` of a tuple or an array is a shim that Thrust does not analyze.
    fn body_run_by(
        &self,
        run: Run<'tcx>,
        analyzed: &impl Fn(DefId) -> bool,
        analyzed_at: &HashSet<mir_ty::Instance<'tcx>>,
    ) -> RunBy {
        let instance = run.instance;
        if forwards(instance) {
            return run.by;
        }
        if let mir_ty::InstanceKind::Item(def_id) = instance.def {
            let is_generic = self.is_generic(instance);
            if analyzed(def_id) {
                // One checked only over its type parameters is not analyzed at this instance, but
                // its body is not a trusted author's either.
                return if !is_generic || analyzed_at.contains(&instance) {
                    RunBy::Analyzed
                } else {
                    RunBy::Unanalyzed
                };
            }
            if !is_generic && self.is_trusted_body(def_id) {
                return RunBy::Trusted;
            }
        }
        match run.by {
            RunBy::Trusted => RunBy::Trusted,
            RunBy::Analyzed | RunBy::Unanalyzed => RunBy::Unanalyzed,
        }
    }

    /// The instances of generic defs whose bodies were analyzed at concrete arguments. A
    /// generic body verified over its type parameters lacks the invariant's conjuncts there, so
    /// at another instance it counts as not analyzed.
    fn analyzed_instance_set(&self) -> HashSet<mir_ty::Instance<'tcx>> {
        use mir_ty::TypeVisitableExt as _;
        let typing_env = mir_ty::TypingEnv::fully_monomorphized();
        self.analyzed_instances
            .borrow()
            .iter()
            .filter(|(_, args)| !args.has_param())
            .filter_map(|&(def_id, args)| {
                let args = analyze::body_args(self.tcx, def_id, args);
                mir_ty::Instance::try_resolve(self.tcx, typing_env, def_id, args)
                    .ok()
                    .flatten()
            })
            .collect()
    }

    /// What `instance`, a function of the crate, relies on of a type's invariant when code Thrust
    /// does not analyze runs it, as the error to report.
    fn assumed_invariant(&mut self, instance: mir_ty::Instance<'tcx>) -> Option<String> {
        let mir_ty::InstanceKind::Item(def_id) = instance.def else {
            return None;
        };
        let local_def_id = def_id.as_local()?;
        if !self.tcx.def_kind(def_id).is_fn_like() || self.tcx.is_closure_like(def_id) {
            return None;
        }
        if is_destructor(self.tcx, def_id) {
            let ty = self.invariant_type_in(instance.args.types(), def_id)?;
            return Some(format!(
                "the destructor `{instance}` is checked once over its type parameters, and here it \
                 runs at `{ty}`, which has an invariant that the impls it calls may assume"
            ));
        }
        let ty = {
            let mut analyzer = self.local_def_analyzer(local_def_id);
            analyzer.generic_args(instance.args);
            analyzer.invariant_in_contract(true)
        }?;
        Some(format!("`{instance}` assumes the invariant of `{ty}`"))
    }

    fn stop_with_path(&self, run: Run<'tcx>, message: &str, runs: &Runs<'tcx>) -> ! {
        let instance = run.instance;
        let path = runs.path_to(run);
        let caller = path
            .iter()
            .rev()
            .skip(1)
            .copied()
            .find(|instance| !forwards(*instance));
        let packing = caller.and_then(|caller| packing_coercion(self.tcx, caller, instance));
        let caller = caller.map(|caller| caller.to_string()).unwrap_or_default();
        let reason = match packing {
            Some((source, target)) => format!(
                "`{caller}`, which Thrust does not analyze, coerces `{source}` to `{target}`, \
                 whose vtable holds it, so nothing checks the invariant of the value it packs"
            ),
            None => format!(
                "`{caller}`, which Thrust does not analyze, runs it, so nothing checks the \
                 invariant there"
            ),
        };
        self.tcx
            .dcx()
            .struct_span_fatal(
                self.tcx.def_span(instance.def_id()),
                format!("{message}, but {reason}"),
            )
            .with_note(reached_through(&path))
            .emit()
    }
}

/// An instance the crate can run, and what runs it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct Run<'tcx> {
    pub instance: mir_ty::Instance<'tcx>,
    pub by: RunBy,
}

/// The code that runs an instance.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum RunBy {
    /// Code Thrust analyzes.
    Analyzed,
    /// Code Thrust does not analyze: std's, a generic trusted function's, or a function's that
    /// Thrust analyzes, at an instance it does not analyze it at, also when trusted code runs it.
    Unanalyzed,
    /// A `#[thrust::trusted]` function of the crate at the types its author wrote, or code that
    /// it runs and that Thrust analyzes at no instance: std's or a generic trusted function's.
    Trusted,
}

/// What the crate can run ([`analyze::Analyzer::runs`]).
#[derive(Default)]
pub(super) struct Runs<'tcx> {
    /// Each run, a caller before what it runs.
    pub found: Vec<Run<'tcx>>,
    /// The runs whose bodies are followed, with what the code in each is.
    pub bodies: Vec<(Run<'tcx>, RunBy)>,
    caller: HashMap<Run<'tcx>, Option<Run<'tcx>>>,
}

impl<'tcx> Runs<'tcx> {
    /// The instances from a root to `run`.
    pub fn path_to(&self, run: Run<'tcx>) -> Vec<mir_ty::Instance<'tcx>> {
        let mut path = Vec::new();
        let mut cursor = Some(run);
        while let Some(current) = cursor {
            path.push(current.instance);
            cursor = self.caller.get(&current).copied().flatten();
        }
        path.reverse();
        path
    }
}

/// The note that names the instances on `path`.
pub(super) fn reached_through(path: &[mir_ty::Instance<'_>]) -> String {
    let path: Vec<_> = path.iter().map(|instance| instance.to_string()).collect();
    format!("reached through {}", path.join(" -> "))
}

/// Whether `instance` is drop glue or a shim that forwards a call (to a function pointer, a
/// closure, a vtable entry), which runs its callees on behalf of whoever entered it.
fn forwards(instance: mir_ty::Instance<'_>) -> bool {
    matches!(
        instance.def,
        mir_ty::InstanceKind::DropGlue(..)
            | mir_ty::InstanceKind::FnPtrShim(..)
            | mir_ty::InstanceKind::ReifyShim(..)
            | mir_ty::InstanceKind::ClosureOnceShim { .. }
            | mir_ty::InstanceKind::VTableShim(..)
    )
}

/// The unsize coercion in `caller`'s body, as its source and target types, that puts `callee`, a
/// method of a type's trait impl, into a vtable: one from a type holding that type to one holding
/// a trait object of the trait or a subtrait, where `caller` does not call `callee` itself.
fn packing_coercion<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: mir_ty::Instance<'tcx>,
    callee: mir_ty::Instance<'tcx>,
) -> Option<(mir_ty::Ty<'tcx>, mir_ty::Ty<'tcx>)> {
    use rustc_middle::mir::MentionedItem;

    let (mir_ty::InstanceKind::Item(caller_def_id), mir_ty::InstanceKind::Item(callee_def_id)) =
        (caller.def, callee.def)
    else {
        return None;
    };
    let trait_ref = match tcx.trait_of_assoc(callee_def_id) {
        Some(trait_def_id) => mir_ty::TraitRef::from_assoc(tcx, trait_def_id, callee.args),
        None => tcx
            .impl_trait_ref(tcx.impl_of_assoc(callee_def_id)?)?
            .instantiate(tcx, callee.args),
    };
    let typing_env = mir_ty::TypingEnv::fully_monomorphized();
    let instantiate = |ty: mir_ty::Ty<'tcx>| {
        caller.instantiate_mir_and_normalize_erasing_regions(
            tcx,
            typing_env,
            mir_ty::EarlyBinder::bind(ty),
        )
    };
    let holds_dyn_of_trait = |ty: mir_ty::Ty<'tcx>| {
        ty.walk()
            .filter_map(|arg| arg.as_type())
            .filter_map(|ty| match ty.kind() {
                mir_ty::TyKind::Dynamic(preds, ..) => preds.principal_def_id(),
                _ => None,
            })
            .any(|principal| {
                rustc_trait_selection::traits::supertrait_def_ids(tcx, principal)
                    .any(|def_id| def_id == trait_ref.def_id)
            })
    };
    let mut coercion = None;
    for item in tcx.optimized_mir(caller_def_id).mentioned_items() {
        match item.node {
            MentionedItem::Fn(ty) => {
                let mir_ty::FnDef(def_id, args) = *instantiate(ty).kind() else {
                    continue;
                };
                let resolved = mir_ty::Instance::try_resolve(tcx, typing_env, def_id, args);
                if resolved.ok().flatten() == Some(callee) {
                    return None;
                }
            }
            MentionedItem::UnsizeCast {
                source_ty,
                target_ty,
            } => {
                let (source, target) = (instantiate(source_ty), instantiate(target_ty));
                let holds_self = source
                    .walk()
                    .any(|arg| arg.as_type() == Some(trait_ref.self_ty()));
                if coercion.is_none() && holds_self && holds_dyn_of_trait(target) {
                    coercion = Some((source, target));
                }
            }
            _ => {}
        }
    }
    coercion
}

fn is_destructor(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    tcx.impl_of_assoc(def_id).is_some_and(|impl_def_id| {
        tcx.trait_id_of_impl(impl_def_id) == tcx.lang_items().drop_trait()
    })
}

fn invariant_pred(tcx: TyCtxt<'_>, trait_did: DefId) -> Option<DefId> {
    Some(
        tcx.associated_items(trait_did)
            .filter_by_name_unhygienic(rustc_span::Symbol::intern("invariant"))
            .next()?
            .def_id,
    )
}
