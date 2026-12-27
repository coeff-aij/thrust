//! Analyze a local crate.

use std::collections::HashSet;

use rustc_hir::def_id::CRATE_DEF_ID;
use rustc_middle::ty::{self as mir_ty, TyCtxt};
use rustc_span::def_id::{DefId, LocalDefId};

use crate::analyze;
use crate::analyze::selection::ItemPath;
use crate::chc;
use crate::chc::debug;
use crate::pretty::PrettyDisplayExt as _;
use crate::rty;
use crate::rty::ClauseBuilderExt as _;

/// An implementation of local crate analysis.
///
/// The entry point is [`Analyzer::run`], which performs the following steps in order:
///
/// 1. Register enum definitions found in the crate.
/// 2. Give initial refinement types to local function definitions based on their signatures and
///    annotations. This generates template refinement types with predicate variables for parameters and
///    return types that are not known via annotations.
/// 3. Type local function definition bodies via [`super::local_def::Analyzer`] using the refinement types
///    generated in the previous step.
pub struct Analyzer<'tcx, 'ctx> {
    tcx: TyCtxt<'tcx>,
    ctx: &'ctx mut analyze::Analyzer<'tcx>,

    skip_analysis: HashSet<LocalDefId>,
    /// The fn-like defs whose bodies are trusted rather than analyzed: `#[thrust::trusted]` ones,
    /// those outside `THRUST_VERIFY_ONLY` that are trusted for their contract, and the closures in
    /// them.
    trusted: HashSet<LocalDefId>,
    selection: Option<analyze::selection::Selection>,
    body_checks: analyze::BodyChecks,
}

const TRUSTED_ATTR: &str = "#[thrust::trusted]";
const UNREACHABLE_ATTR: &str = "#[thrust::unreachable]";
const DERIVED_DEBUG_FMT: &str = "a derived `Debug::fmt`, taken as #[thrust::unreachable]";
const OUTSIDE_SELECTION: &str = "outside THRUST_VERIFY_ONLY, its written contract assumed";

/// What is done with the body of a closure in a function whose body is not analyzed, which
/// `enclosing` says.
fn enclosed(enclosing: Option<analyze::BodyCheck>) -> analyze::BodyCheck {
    use analyze::BodyCheck;
    match enclosing {
        Some(BodyCheck::Trusted(_)) => BodyCheck::Trusted("in a trusted function"),
        Some(BodyCheck::Unselected(_)) => {
            BodyCheck::Unselected("in a function outside THRUST_VERIFY_ONLY")
        }
        Some(BodyCheck::Specification) => BodyCheck::Specification,
        _ => BodyCheck::NotAnalyzed("in a function whose body is not analyzed"),
    }
}

impl<'tcx, 'ctx> Analyzer<'tcx, 'ctx> {
    fn analyze_raw_command_annot(&mut self) {
        for attrs in self.tcx.get_attrs_by_path(
            CRATE_DEF_ID.to_def_id(),
            &analyze::annot::raw_command_path(),
        ) {
            use rustc_ast::token::{LitKind, Token, TokenKind};
            use rustc_ast::tokenstream::TokenTree;

            let ts = analyze::annot::extract_annot_tokens(attrs.clone());
            let tt = ts.iter().next().expect("string literal").clone();

            let raw_command = match tt {
                TokenTree::Token(
                    Token {
                        kind: TokenKind::Literal(lit),
                        ..
                    },
                    _,
                ) if lit.kind == LitKind::Str => lit.symbol.to_string(),
                _ => panic!("invalid raw_command annotation"),
            };

            self.ctx
                .system
                .borrow_mut()
                .push_raw_command(chc::RawCommand {
                    command: raw_command,
                });
        }
    }

    fn refine_local_defs(&mut self) {
        // Prioritize trait method specs so that they are always available when refining trait impl
        // functions; see the partialeq_impl.rs case.
        let mut keys = self.tcx.mir_keys(()).clone();
        // Refinement order decides the order of the unknowns and the forall sorts, so these are
        // collected, and the keys left, in the order `mir_keys` yields them: a swap removal would
        // move the last item, from the injected `std.rs`, into each hole.
        let mut trait_method_spec_keys = Vec::new();
        let mut impl_methods_with_own_contract = Vec::new();
        let mut local_spec_targets = Vec::new();
        for local_def_id in self.tcx.mir_keys(()) {
            if !self.tcx.def_kind(*local_def_id).is_fn_like() {
                keys.shift_remove(local_def_id);
                continue;
            }
            self.ctx.collect_lemma_variant(*local_def_id);
            let analyzer = self.ctx.local_def_analyzer(*local_def_id);
            if analyzer.is_annotated_as_trusted() && !analyzer.is_injected_std() {
                analyzer.reject_ghost_of_own_borrow_in_signature();
            }
            if analyzer.is_annotated_as_extern_spec_fn() {
                let target_def_id = analyzer.extern_spec_fn_target_def_id();
                if let Some(local_target_def_id) = target_def_id.as_local() {
                    if analyze::is_annotated_as_unreachable(self.tcx, target_def_id) {
                        self.tcx.dcx().span_fatal(
                            self.tcx.def_span(local_target_def_id),
                            analyze::local_def::UNREACHABLE_WITH_CONTRACT_ERROR,
                        );
                    }
                    keys.shift_remove(&local_target_def_id);
                    if analyze::is_trait_impl_method(self.tcx, target_def_id) {
                        impl_methods_with_own_contract.push(target_def_id);
                    }
                    local_spec_targets.push(local_target_def_id);
                    // The spec is the target's contract; a trusted target's body is not
                    // checked against it.
                    if analyze::is_trusted(self.tcx, target_def_id) {
                        self.skip_analysis.insert(local_target_def_id);
                        self.trusted.insert(local_target_def_id);
                        self.body_checks.record(
                            local_target_def_id,
                            analyze::BodyCheck::Trusted(TRUSTED_ATTR),
                        );
                    }
                }
                self.body_checks
                    .record(*local_def_id, analyze::BodyCheck::Specification);
                if matches!(
                    self.tcx.def_kind(target_def_id),
                    rustc_hir::def::DefKind::AssocFn
                ) {
                    trait_method_spec_keys.push(*local_def_id);
                    keys.shift_remove(local_def_id);
                }
            }
            if analyzer.is_crate_destructor() {
                check_destructor_annotations(self.tcx, &analyzer, *local_def_id);
            }
            // An unreachable method of a trait impl has its own contract, as one written under
            // `thrust_macros::context`.
            if analyzer.is_taken_as_unreachable()
                && analyze::is_trait_impl_method(self.tcx, local_def_id.to_def_id())
            {
                impl_methods_with_own_contract.push(local_def_id.to_def_id());
            }
            let is_predicate = analyzer.is_annotated_as_predicate();
            let is_formula_fn = analyzer.is_annotated_as_formula_fn();
            let is_model_operation = analyze::annot::has_thrust_attr(
                self.tcx,
                local_def_id.to_def_id(),
                &analyze::annot::model_operation_path(),
            );
            if is_model_operation && analyze::std_injected() && !analyzer.is_injected_std() {
                self.tcx.dcx().span_err(
                    self.tcx.def_span(*local_def_id),
                    "`#[thrust::def::model_operation]` marks an operation on models of Thrust's \
                     `std.rs`, which is injected; a function of the crate cannot be one",
                );
            }
            if is_predicate || is_formula_fn || is_model_operation {
                if is_formula_fn {
                    self.ctx.register_formula_fn(*local_def_id);
                }
                if is_predicate && !is_formula_fn {
                    self.ctx
                        .local_def_analyzer(*local_def_id)
                        .analyze_predicate_definition();
                }
                self.skip_analysis.insert(*local_def_id);
                self.body_checks
                    .record(*local_def_id, analyze::BodyCheck::Specification);
                keys.shift_remove(local_def_id);
            }
        }
        for def_id in impl_methods_with_own_contract {
            self.ctx.register_impl_method_with_own_contract(def_id);
        }
        // Nor is the body of a target outside `THRUST_VERIFY_ONLY`, whose contract the spec writes.
        for local_target_def_id in local_spec_targets {
            if self.is_outside_selection(local_target_def_id)
                && !self.ctx.uses_inferred_lock_invariant(local_target_def_id)
            {
                self.skip_analysis.insert(local_target_def_id);
                self.trusted.insert(local_target_def_id);
                self.body_checks.record(
                    local_target_def_id,
                    analyze::BodyCheck::Unselected(OUTSIDE_SELECTION),
                );
            }
        }
        // A closure is skipped when its typeck root is, so roots are refined first.
        let (roots, nested): (Vec<&LocalDefId>, Vec<&LocalDefId>) = keys
            .iter()
            .partition(|id| self.tcx.typeck_root_def_id(id.to_def_id()) == id.to_def_id());
        for local_def_id in &trait_method_spec_keys {
            self.refine_fn_def(*local_def_id);
        }
        self.register_contracts_without_body();
        for local_def_id in roots.into_iter().chain(nested) {
            self.refine_fn_def(*local_def_id);
        }
    }

    /// Registers the contract of each trait method of the crate that has no body and whose
    /// contract no function carries: the one an attribute on the method states
    /// (`#[thrust::callable]`), where `requires` and `ensures` make an extern spec. The impls of
    /// the trait, and calls through a bound or a trait object, take it as they take a spec's.
    fn register_contracts_without_body(&mut self) {
        for trait_item in self.tcx.hir_crate_items(()).trait_items() {
            let local_def_id = trait_item.owner_id.def_id;
            let def_id = local_def_id.to_def_id();
            let has_no_body =
                self.tcx.def_kind(def_id).is_fn_like() && !self.tcx.is_mir_available(def_id);
            if has_no_body
                && self.ctx.contract_spec_defs(def_id).is_empty()
                && self.ctx.trait_method_contract_written(def_id)
            {
                self.ctx
                    .register_deferred_def_without_analysis(def_id, local_def_id, None);
            }
        }
    }

    /// Whether `local_def_id` is a function outside the selection of `THRUST_VERIFY_ONLY`
    /// whose body is trusted when its contract is written: a typeck root that is not a trait law.
    fn is_outside_selection(&self, local_def_id: LocalDefId) -> bool {
        let def_id = local_def_id.to_def_id();
        self.selection.as_ref().is_some_and(|selection| {
            self.tcx.typeck_root_def_id(def_id) == def_id
                && !self.is_trait_law(local_def_id)
                && !selection.contains(self.tcx, def_id)
        })
    }

    /// Reports each `THRUST_VERIFY_ONLY` entry that selects no function of the crate,
    /// nor a law inherited by one of its impls.
    fn report_unmatched_selection(&self) {
        let Some(selection) = &self.selection else {
            return;
        };
        let mut paths: Vec<_> = self
            .tcx
            .mir_keys(())
            .iter()
            .map(|local_def_id| local_def_id.to_def_id())
            .filter(|def_id| self.tcx.def_kind(*def_id).is_fn_like())
            .map(|def_id| ItemPath::of(self.tcx, def_id))
            .collect();
        for (trait_def_id, laws) in self.ctx.trait_laws.borrow().iter() {
            let impls = self.tcx.all_local_trait_impls(()).get(trait_def_id);
            for impl_local in impls.into_iter().flatten() {
                for law_def_id in laws {
                    paths.push(ItemPath::of_inherited(
                        self.tcx,
                        impl_local.to_def_id(),
                        *law_def_id,
                    ));
                }
            }
        }
        selection.report_unmatched(self.tcx, &paths);
    }

    #[tracing::instrument(
        skip(self),
        fields(
            def_id = %self.tcx.def_path_str(local_def_id),
            def_index = local_def_id.local_def_index.as_u32()
        )
    )]
    fn refine_fn_def(&mut self, local_def_id: LocalDefId) {
        // The closure of a quantified lemma use is read as the statement it stands for, where
        // the marker takes it (`analyze::lemma::QuantifiedUse`); it is never called.
        let forall_marker = self.ctx.def_ids().lemma_forall_marker();
        if analyze::lemma::is_quantified_use_closure(self.tcx, local_def_id, forall_marker) {
            self.skip_analysis.insert(local_def_id);
            self.body_checks
                .record(local_def_id, analyze::BodyCheck::Specification);
            return;
        }
        let previous = self
            .ctx
            .enter_template_site(analyze::TemplateSite::Contract(local_def_id));
        self.refine_fn_def_at_site(local_def_id);
        self.ctx.leave_template_site(previous);
    }

    fn refine_fn_def_at_site(&mut self, local_def_id: LocalDefId) {
        let sig = self.ctx.fn_sig(local_def_id.to_def_id());
        let contract_generic = !self.tcx.is_closure_like(local_def_id.to_def_id())
            && self.ctx.contract_names_type_param(local_def_id);
        let has_constrained_type_param = !self.constrained_type_params(local_def_id).is_empty();
        let has_const_param = self.has_const_param(local_def_id);
        let is_law_impl = self.is_law_impl(local_def_id);
        let takes_trait_contract = is_law_impl
            || self
                .ctx
                .covering_trait_contract(local_def_id.to_def_id())
                .is_some();
        let outside_selection = self.is_outside_selection(local_def_id);
        let decides_lock_invariant =
            outside_selection && self.ctx.uses_inferred_lock_invariant(local_def_id);
        let per_instance_requested = self.ctx.per_instance_generics();
        let locks_mutexes = self.ctx.crate_locks_mutexes();
        let mut analyzer = self.ctx.local_def_analyzer(local_def_id);
        // A function a `block_contract!` block is copied into has one call, at the block: its
        // block-declared generic parameters stand for the closure types the outer variables
        // have, so it is analyzed at that instance and never over its type parameters.
        let is_extracted_block =
            analyze::selection::is_extracted_block(self.tcx, analyzer.owner_fn_id);
        let per_instance = per_instance_requested || is_extracted_block;
        let per_instance_too =
            per_instance && !per_instance_generics_requested() && !is_extracted_block;

        // An impl's method has the contract its trait writes for it, and an impl's definition of a
        // trait law has the law's, when the law has one. The injected std.rs is checked where it is
        // compiled on its own: building the contract here would add its types to every crate's
        // query.
        if analyzer.is_annotated_as_trusted() {
            let is_checked = analyzer.is_fully_annotated()
                || (takes_trait_contract
                    && (analyzer.is_injected_std() || !analyzer.expected_ty().has_pred_var()));
            if !is_checked {
                self.tcx
                    .dcx()
                    .struct_span_fatal(
                        self.tcx.def_span(local_def_id),
                        format!(
                            "`#[thrust::trusted]` needs both `requires` and `ensures` (or `#[thrust::callable]`), or the contract of the trait method it implements, on `{}`",
                            self.tcx.def_path_str(local_def_id)
                        ),
                    )
                    .with_help(
                        "a trusted body is not analyzed, so its contract is taken as given: \
                         add `#[thrust_macros::requires(..)]` and `#[thrust_macros::ensures(..)]`, \
                         or `#[thrust::callable]` for `requires(true)` and `ensures(true)`",
                    )
                    .emit();
            }
            self.skip_analysis.insert(local_def_id);
            self.trusted.insert(local_def_id);
            let reason = if analyzer.is_annotated_as_unreachable() {
                UNREACHABLE_ATTR
            } else if analyzer.is_taken_as_unreachable() {
                DERIVED_DEBUG_FMT
            } else {
                TRUSTED_ATTR
            };
            self.body_checks
                .record(local_def_id, analyze::BodyCheck::Trusted(reason));
        }

        let is_injected_std = analyzer.is_injected_std();
        if is_injected_std {
            self.skip_analysis.insert(local_def_id);
        }
        // A lemma of std.rs, and the contract that carries its statement, is a library proof:
        // checked where std.rs is compiled on its own, taken on contract elsewhere.
        let is_lemma = [local_def_id.to_def_id(), analyzer.owner_fn_id]
            .into_iter()
            .any(|def_id| {
                analyze::annot::has_thrust_attr(self.tcx, def_id, &analyze::annot::lemma_path())
            });
        if is_injected_std && is_lemma {
            self.skip_analysis.extend(analyzer.owner_fn_id.as_local());
        }

        // A derived method has the contract of its trait method, which its derive implies. A
        // generic one is a generic def with that contract, so that at an instance where the trait
        // method's spec does not apply its body is analyzed (`Analyzer::def_ty_with_args`).
        let trusted_derive = analyzer.is_trusted_derive() && analyzer.trait_item_ty().is_some();
        if trusted_derive {
            analyzer.check_derived_field_impls();
            analyzer.check_derive_keeps_invariant();
            self.skip_analysis.insert(local_def_id);
            self.body_checks.record(
                local_def_id,
                analyze::BodyCheck::NotAnalyzed(
                    "a derived method, with the contract of its trait method",
                ),
            );
        }

        if analyzer.is_annotated_as_extern_spec_fn() {
            analyzer.reject_callable_with_contract();
            assert!(
                analyzer.is_fully_annotated(),
                "an extern spec needs both `requires` and `ensures` (or `#[thrust::callable]`) on `{}`",
                self.tcx.def_path_str(local_def_id)
            );
            self.skip_analysis.insert(local_def_id);
        }

        // skip analysis if the def is closure defined in skipped def
        if let Some(root_local_def_id) = self
            .tcx
            .typeck_root_def_id(local_def_id.to_def_id())
            .as_local()
        {
            if root_local_def_id != local_def_id && self.skip_analysis.contains(&root_local_def_id)
            {
                self.skip_analysis.insert(local_def_id);
                let enclosing = self.body_checks.get(root_local_def_id);
                self.body_checks.record(local_def_id, enclosed(enclosing));
                if self.trusted.contains(&root_local_def_id) {
                    self.trusted.insert(local_def_id);
                }
                return;
            }
        }

        // Outside `THRUST_VERIFY_ONLY`, a function whose contract leaves nothing to infer from its
        // body is trusted, as `#[thrust::trusted]` is; one with a predicate variable in its
        // contract is analyzed, because its callers use the contract inferred from its body, and
        // so is one that uses a mutex whose invariant is inferred.
        let mut expected = None;
        if outside_selection && !self.skip_analysis.contains(&local_def_id) {
            let ty = analyzer.expected_ty();
            if !ty.has_pred_var() && !decides_lock_invariant {
                tracing::debug!("trusted outside THRUST_VERIFY_ONLY");
                self.skip_analysis.insert(local_def_id);
                self.trusted.insert(local_def_id);
                self.body_checks.record(
                    local_def_id,
                    analyze::BodyCheck::Unselected(OUTSIDE_SELECTION),
                );
            }
            expected = Some(ty);
        }

        let owner_fn_id = analyzer.owner_fn_id;
        let owner_fn_id_args = analyzer.owner_fn_id_args;
        use mir_ty::TypeVisitableExt as _;
        let trait_method = self.tcx.trait_of_assoc(owner_fn_id).is_some();
        // The extern spec of a local function that takes ghost const arguments is the contract of
        // its generic body, whether or not the spec has a const parameter of its own: a const
        // argument its call fixes is a premise there (`GhostTie::Fixed`).
        let targets_ghost_consts = analyzer.targets_ghost_consts();
        let has_const_param = has_const_param || targets_ghost_consts;
        if analyzer.is_annotated_as_extern_spec_fn()
            && is_narrower_local_spec(
                self.tcx,
                local_def_id,
                owner_fn_id,
                owner_fn_id_args,
                targets_ghost_consts,
            )
        {
            // The spec covers the local target only at some of its instances, so it is not the
            // contract of the target's generic body: the body is analyzed at each covered
            // instance a call reaches, in the caller's environment, against the spec there
            // (`Analyzer::def_ty_with_args`). Checked over the target's own type parameters, the
            // spec's types, normalized under the spec's bounds or at its fixed arguments,
            // disagree with the body's. A trusted target, or one outside `THRUST_VERIFY_ONLY`,
            // is not analyzed.
            let skips_target = owner_fn_id
                .as_local()
                .is_some_and(|def_id| self.skip_analysis.contains(&def_id));
            if skips_target {
                self.ctx.register_deferred_def_without_analysis(
                    owner_fn_id,
                    local_def_id,
                    owner_fn_id_args,
                );
            } else {
                self.ctx
                    .register_deferred_def(owner_fn_id, local_def_id, owner_fn_id_args);
            }
        } else if sig.has_param()
            || trait_method
            || contract_generic
            || has_constrained_type_param
            || has_const_param
        {
            // A function is generic when its contract names a type parameter its signature does
            // not mention: a trait method's `Self::score(x)`, or `T::score(x)` of
            // `fn via<T: Score>`, resolves at each instance to the impl's own logic function.
            // Closures keep their treatment. So is a function with a trait-bounded type
            // parameter, its own or its parent's (`impl<T: K> W<T>`), since its body depends on
            // the impl the parameter is instantiated with. So is a function with a const
            // parameter, its own or its parent's, even when its signature does not mention it:
            // as a concrete def its body would not be analyzed (a generic function is no walk
            // root), and a call would take the contract with nothing checking the body against it.
            if trusted_derive {
                let expected = analyzer.expected_ty();
                self.ctx.register_generic_def(
                    owner_fn_id,
                    local_def_id,
                    None,
                    Some(expected),
                    false,
                );
            } else if owner_fn_id.as_local().is_none_or(|def_id| {
                self.skip_analysis.contains(&def_id) || !self.tcx.is_mir_available(def_id)
            }) {
                self.body_checks.record(
                    local_def_id,
                    analyze::BodyCheck::NotAnalyzed("generic, with no body to analyze"),
                );
                self.ctx.register_deferred_def_without_analysis(
                    owner_fn_id,
                    local_def_id,
                    owner_fn_id_args,
                );
            } else if per_instance
                && !analyzer.is_crate_destructor()
                && !(per_instance_too && analyzer.has_contract_annotation())
            {
                // A destructor is checked once over its type parameters even so (D57): `std` may
                // drop it at an instance that no call site of the crate reaches.
                // Upstream Thrust's treatment: the body is analyzed at each instance a call site
                // reaches, and not once over the type parameters.
                self.body_checks.record(
                    local_def_id,
                    analyze::BodyCheck::NotAnalyzed(
                        "generic, analyzed at each instance a call reaches, and none does",
                    ),
                );
                self.ctx
                    .register_deferred_def(owner_fn_id, local_def_id, owner_fn_id_args);
            } else {
                // In a crate analyzed per instance for its type invariants, a written contract is
                // also verified once over the type parameters, as in any other crate, so that a
                // generic function no call reaches is still checked against it. So is a
                // destructor in a crate with locks, where it may release a guard at an instance.
                let too = per_instance_too && (locks_mutexes || !analyzer.is_crate_destructor());
                // An extern spec's contract is the target's, stated over the target's parameters.
                let expected =
                    expected.unwrap_or_else(|| analyzer.read_at_target_params().expected_ty());
                self.ctx.register_generic_def(
                    owner_fn_id,
                    local_def_id,
                    owner_fn_id_args,
                    Some(expected),
                    targets_ghost_consts,
                );
                if too {
                    self.ctx.analyze_per_instance_too(owner_fn_id);
                }
            }
        } else if analyzer.is_annotated_as_extern_spec_fn()
            && !owner_fn_id.is_local()
            && owner_fn_id_args.is_some_and(has_type_or_const_args)
        {
            // An extern spec without type parameters of a generic function of another crate
            // states the contract at the instance its own call fixes (`Option::<u64>::unwrap_or`)
            // and covers only the calls at that instance; another call takes another spec of the
            // target, or none.
            self.ctx.register_deferred_def_without_analysis(
                owner_fn_id,
                local_def_id,
                owner_fn_id_args,
            );
        } else if is_injected_std && (is_law_impl || is_lemma) {
            // The contract of an injected impl's law instantiates the trait's predicates at the
            // impl, and a lemma of std.rs is a library proof, checked where std.rs is compiled on
            // its own; it is built where a proof step calls it, not in every crate.
            self.ctx.register_deferred_def_without_analysis(
                owner_fn_id,
                local_def_id,
                owner_fn_id_args,
            );
        } else {
            let expected = expected.unwrap_or_else(|| analyzer.expected_ty());
            self.ctx
                .register_def(owner_fn_id, expected, Some(local_def_id));
        }
    }

    /// Analyzes every body. Returns the `FnMut`-bounded defs whose analysis over their type
    /// parameters is left out.
    fn analyze_local_defs(&mut self) -> Vec<LocalDefId> {
        // Inherited laws first: with them after the bodies, the `skip_take` query (the same clauses
        // in another order) is not answered by the solver within 300 s, where it answers in 8 s.
        self.analyze_inherited_laws();
        // A def with an `FnMut`-bounded type parameter is decided after every other body has
        // been analyzed, because the call sites that instantiate it are found by analyzing
        // those bodies.
        let mut fn_mut_generic_defs = Vec::new();
        for local_def_id in self.tcx.mir_keys(()) {
            if self.is_trait_law(*local_def_id) {
                // A law's default body over `Self` would be checked with the law itself among
                // the premises of `Self`'s predicates, which proves nothing; it is checked at
                // each impl instead (`analyze_inherited_laws`).
                self.body_checks.record(
                    *local_def_id,
                    analyze::BodyCheck::NotAnalyzed(
                        "a law, checked at the impls that inherit it, and none was",
                    ),
                );
                continue;
            }
            if self.has_fn_mut_bounded_param(*local_def_id) {
                fn_mut_generic_defs.push(*local_def_id);
                continue;
            }
            self.analyze_placeholder(*local_def_id);
        }
        self.analyze_reused_fn_mut_defs(fn_mut_generic_defs)
    }

    /// Analyzes over its type parameters each of `defs`, `FnMut`-bounded defs, that is not skipped,
    /// and returns the skipped ones.
    ///
    /// A def is skipped (D34) when a concrete instantiation has analyzed its body and no
    /// instance has used its generic analysis instead: an instance that reuses it through
    /// `Analyzer::reuse_fn_mut_generic` (a `hist_inv!`-specified def), or any instance the
    /// analysis did not analyze at its arguments (`Analyzer::record_fn_mut_generic_reused`,
    /// with the impls of a trait method reached at a type parameter). Analyzing a def may add
    /// one for a def skipped before, which is then analyzed too.
    fn analyze_reused_fn_mut_defs(&mut self, defs: Vec<LocalDefId>) -> Vec<LocalDefId> {
        let mut pending = defs;
        loop {
            let mut skipped = Vec::new();
            for local_def_id in pending {
                if self.ctx.has_concrete_instance(local_def_id)
                    && !self.ctx.has_reused_instance(local_def_id)
                {
                    // The placeholder analysis would check the body against a closure contract
                    // that is a free forall predicate, which no clause relates to the concrete
                    // closures of this crate. An `FnMut` closure's state changes between calls,
                    // so a body obligation relating the contract at two states (a preservation
                    // conjunct of an adapter invariant) need not be inductive for an arbitrary
                    // contract even when it is for every concrete one; creusot-std guards it
                    // by `hist_inv!` for that reason. Each concrete instantiation has checked the
                    // body against its own closure contract instead.
                    skipped.push(local_def_id);
                    continue;
                }
                self.analyze_placeholder(local_def_id);
            }
            let (reused, per_instance): (Vec<_>, Vec<_>) = skipped
                .into_iter()
                .partition(|local_def_id| self.ctx.has_reused_instance(*local_def_id));
            if reused.is_empty() {
                tracing::debug!(?per_instance, "verified per concrete instantiation");
                return per_instance;
            }
            pending = reused.into_iter().chain(per_instance).collect();
        }
    }

    /// Stops where the check of the instances found a use of the contract of one of `per_instance`
    /// that rests on the analysis [`Self::analyze_reused_fn_mut_defs`] left out.
    fn stop_reused_without_analysis(&self, per_instance: Vec<LocalDefId>) {
        for local_def_id in per_instance {
            if self.ctx.has_reused_instance(local_def_id) {
                self.tcx.dcx().span_fatal(
                    self.tcx.def_span(local_def_id),
                    format!(
                        "`{}` is verified at the closures it is called with, and the contract of a \
                         function reached at an instance rests on it at others, which is not \
                         supported",
                        self.tcx.def_path_str(local_def_id)
                    ),
                );
            }
        }
    }

    /// Reports each method of a local impl that has a contract of its own while its trait's applies
    /// to the impl: a method's contract is written in one place, and what depends on the impl goes
    /// into a trait predicate that the impl defines. A call and a `post!` then read one contract at
    /// a type parameter and at the impl. Runs once every contract is registered, since the trait's
    /// may be an extern spec, which applies where its bounds hold (`I: IteratorSpec` of
    /// `Iterator::next`). A std trait's `#[thrust::callable]` spec leaves the contract to the impl,
    /// which must keep what it says. The errors stop the analysis with those of
    /// [`analyze::lemma::check_proof_branches`].
    fn check_impl_contracts(&mut self) {
        for def_id in self.ctx.impl_methods_with_own_contract() {
            let Some(trait_item) = self.ctx.covering_trait_contract(def_id) else {
                continue;
            };
            if self.ctx.trait_specs_leave_contract_to_impls(trait_item) {
                self.check_impl_refinement(def_id);
                continue;
            }
            let span = self
                .tcx
                .def_ident_span(def_id)
                .unwrap_or_else(|| self.tcx.def_span(def_id));
            let bounds = self.ctx.unstated_bounds_of_trait_contract(def_id);
            let place = if bounds.is_empty() {
                String::new()
            } else {
                format!(" where `{}` holds", bounds.join("`, `"))
            };
            let message = format!(
                "`{}` has a contract of its own, and the contract of the trait method `{}` applies \
                 to it{place}",
                self.tcx.def_path_str(def_id),
                self.tcx.def_path_str(trait_item),
            );
            let mut error = self.tcx.dcx().struct_span_err(span, message);
            if !bounds.is_empty() {
                error.note(
                    "without a contract of its own the method has the trait's where that bound \
                     holds, and one inferred from its body elsewhere",
                );
            }
            error.help(
                "delete it if it repeats the trait's; what depends on the impl goes into a \
                 trait predicate that the trait's contract names and the impl defines, or, \
                 where the trait can declare none (another crate's trait, or one used as \
                 `dyn`), into the contract of an inherent method that this one calls",
            );
            error.emit();
        }
    }

    /// Checks that the contract written on the impl method `def_id` refines the one its trait gives
    /// it, as Creusot does for each method of an impl (`translation/traits.rs`, `translate_impl`):
    /// under the trait's precondition the impl's holds, and the impl's postcondition implies the
    /// trait's.
    fn check_impl_refinement(&mut self, def_id: DefId) {
        if self
            .selection
            .as_ref()
            .is_some_and(|selection| !selection.contains(self.tcx, def_id))
        {
            return;
        }
        let impl_ty = self.ctx.concrete_def_ty(def_id).cloned();
        let Some(trait_ty) = self
            .ctx
            .local_def_analyzer(def_id.expect_local())
            .trait_item_ty()
        else {
            self.tcx.dcx().span_fatal(
                self.tcx.def_span(def_id),
                format!(
                    "the contract of the trait method that `{}` implements, which applies to it, \
                     cannot be read",
                    self.tcx.def_path_str(def_id)
                ),
            );
        };
        // A trusted method of a generic impl is deferred, with no type registered.
        let impl_ty = impl_ty.unwrap_or_else(|| {
            let identity = mir_ty::GenericArgs::identity_for_item(self.tcx, def_id);
            self.ctx
                .def_ty_with_args(def_id, identity, def_id)
                .unwrap_or_else(|| self.unsupported_narrower_own_contract(def_id))
        });
        tracing::info!(
            ?def_id,
            impl_ty = %impl_ty.display(),
            trait_ty = %trait_ty.display(),
            "impl refinement"
        );
        let span = tracing::info_span!(
            "impl_refinement",
            def = %self.tcx.def_path_str(def_id),
            def_index = def_id.expect_local().local_def_index.as_u32()
        );
        let _guard = span.enter();
        let clauses = crate::rty::relate_refining_function_type(
            impl_ty.ty.as_function().unwrap(),
            trait_ty.ty.as_function().unwrap(),
            Some(&self.ctx.enum_defs),
        );
        self.ctx.extend_clauses(clauses);
    }

    /// Stops on an impl method whose own contract, an extern spec at fixed arguments, covers
    /// only some instances of its type parameters while the trait's contract covers them all:
    /// the two are related once, over the method's type parameters.
    fn unsupported_narrower_own_contract(&self, def_id: DefId) -> ! {
        self.tcx.dcx().fatal(format!(
            "the contract of `{}` covers only some of its instances, while the contract of the \
             trait method it implements covers them all; write it over the method's type \
             parameters",
            self.tcx.def_path_str(def_id),
        ))
    }

    /// Whether `local_def_id` is an impl's definition of a `#[thrust::law]` of its trait.
    fn is_law_impl(&self, local_def_id: LocalDefId) -> bool {
        self.tcx
            .opt_associated_item(local_def_id.to_def_id())
            .and_then(|item| item.trait_item_def_id)
            .is_some_and(|trait_item| {
                analyze::annot::has_thrust_attr(self.tcx, trait_item, &analyze::annot::law_path())
            })
    }

    /// Whether `local_def_id` is a `#[thrust::law]` declared in a local trait.
    fn is_trait_law(&self, local_def_id: LocalDefId) -> bool {
        let def_id = local_def_id.to_def_id();
        self.ctx
            .trait_laws
            .borrow()
            .values()
            .any(|laws| laws.contains(&def_id))
    }

    /// Checks, at every local impl of a trait with laws, each `#[thrust::law]` the impl does not
    /// define itself.
    ///
    /// A law is declared once in the trait with its contract and a default body (`{}` when the
    /// solver needs no proof steps), and each impl inherits it. This is the shape Creusot
    /// restates in each impl (`#[law]` with the trait's contract and an empty body); here the
    /// impl writes the law only when it needs proof steps. The trait's default body is analyzed
    /// with `Self` (and the trait's own arguments) set to the impl's, the impl's type parameters
    /// left as placeholders, against the law's contract at those arguments: the obligation an
    /// impl that writes the law with an empty body is checked against. Only local impls are
    /// checked.
    fn analyze_inherited_laws(&mut self) {
        let trait_laws = self.ctx.trait_laws.borrow().clone();
        for (trait_def_id, laws) in trait_laws {
            let impls: Vec<LocalDefId> = self
                .tcx
                .all_local_trait_impls(())
                .get(&trait_def_id)
                .cloned()
                .unwrap_or_default();
            for impl_local in impls {
                let impl_def_id = impl_local.to_def_id();
                let trait_ref = self
                    .tcx
                    .impl_trait_ref(impl_def_id)
                    .unwrap()
                    .instantiate_identity();
                // Checked at each instance instead (`check_instance_laws`).
                if self.ctx.per_instance_law_impls.contains(&impl_def_id) {
                    continue;
                }
                let args = self.tcx.erase_regions(trait_ref.args);
                for law_def_id in &laws {
                    self.check_inherited_law(impl_def_id, *law_def_id, args);
                }
            }
        }
    }

    /// A law inherited by a local impl that cannot be checked there is an error: a law is assumed
    /// at every type parameter of its trait only because each impl proves it.
    fn report_unchecked_inherited_law(&self, law_def_id: DefId, impl_def_id: DefId, what: &str) {
        self.tcx.dcx().span_err(
            self.tcx.def_span(impl_def_id),
            format!(
                "the law `{}` this impl inherits has {what} to check it against here",
                self.tcx.def_path_str(law_def_id)
            ),
        );
    }

    /// Checks the trait law `law_def_id`, which `impl_def_id` inherits, at the trait arguments
    /// `args` of the impl (its own, or an instance's), and returns whether it did.
    fn check_inherited_law(
        &mut self,
        impl_def_id: DefId,
        law_def_id: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
    ) -> bool {
        if self
            .tcx
            .impl_item_implementor_ids(impl_def_id)
            .contains_key(&law_def_id)
            || defined_by_parent_impl(self.tcx, impl_def_id, law_def_id)
        {
            return false;
        }
        if self
            .selection
            .as_ref()
            .is_some_and(|s| !s.contains_inherited(self.tcx, impl_def_id, law_def_id))
        {
            tracing::info!(
                ?law_def_id,
                ?impl_def_id,
                "inherited law assumed outside THRUST_VERIFY_ONLY"
            );
            return false;
        }
        let Some(law_local) = law_def_id.as_local() else {
            return false;
        };
        if !self.tcx.is_mir_available(law_def_id) {
            self.report_unchecked_inherited_law(law_def_id, impl_def_id, "no body");
            return false;
        }
        tracing::info!(
            ?law_def_id,
            ?impl_def_id,
            ?args,
            "inherited law checked at impl"
        );
        // Typed under the impl itself: a law is used wherever the impl is, and what an item's own
        // `where` says of the impl's parameters need not hold there.
        if !self.check_law_body(law_local, law_def_id, args, args, impl_def_id) {
            self.report_unchecked_inherited_law(law_def_id, impl_def_id, "no contract");
            return false;
        }
        self.ctx.inherited_law_checked(impl_def_id, law_def_id);
        true
    }

    /// Analyzes `body`, a law's proof (the trait's default body or an impl's own), at `body_args`
    /// against the contract of the trait law `law_def_id` at the trait arguments `trait_args`, and
    /// returns whether it did.
    fn check_law_body(
        &mut self,
        body: LocalDefId,
        law_def_id: DefId,
        trait_args: mir_ty::GenericArgsRef<'tcx>,
        body_args: mir_ty::GenericArgsRef<'tcx>,
        owner: DefId,
    ) -> bool {
        // A trait method with a default body carries its contract on the spec function the macro
        // generates, so the contract is read as a call site reads it, at the impl's arguments.
        // An impl's own proof is analyzed only here; reading the contract as a call site does
        // would analyze the trait's default body there as well.
        let own = body.to_def_id() != law_def_id;
        // The parameters a law may have beside its trait's are lifetimes (`register_trait_laws`).
        let law_args = trait_args.extend_to(self.tcx, law_def_id, |_, _| {
            self.tcx.lifetimes.re_erased.into()
        });
        let expected = if own {
            self.ctx.contract_with_args(law_def_id, law_args, owner)
        } else {
            self.ctx.def_ty_with_args(law_def_id, law_args, owner)
        };
        let Some(expected) = expected else {
            tracing::warn!(?law_def_id, ?trait_args, "law has no contract");
            return false;
        };
        let mut analyzer = self.ctx.local_def_analyzer(body);
        analyzer.owner_fn_id(owner).generic_args(body_args);
        analyzer.run(&expected);
        self.ctx.instance_law_checked(law_def_id, trait_args);
        true
    }

    /// Checks the laws of each impl of `per_instance_law_impls` at each instance the crate uses
    /// (`THRUST_PER_INSTANCE_GENERICS`), as the impl's functions are analyzed there: where a derived
    /// predicate the impl's type leaves out is requested, at that type for every such impl, and
    /// where a law's contract is used. An inherited law is checked as at a concrete impl; a law the
    /// impl writes is analyzed at the instance. A check may use more instances, so it runs to a
    /// fixed point; [`derived_pred::check_law_uses`] rejects a use found later.
    fn check_instance_laws(&mut self) {
        let mut checked: HashSet<(DefId, mir_ty::GenericArgsRef<'tcx>)> = HashSet::new();
        loop {
            let instances: Vec<_> = self
                .instances_to_check()
                .into_iter()
                .filter(|instance| !checked.contains(instance))
                .collect();
            if instances.is_empty() {
                return;
            }
            for (trait_def_id, trait_args) in instances {
                checked.insert((trait_def_id, trait_args));
                self.check_laws_at(trait_def_id, trait_args);
            }
        }
    }

    /// The (trait, concrete trait arguments) pairs that select an impl of
    /// `per_instance_law_impls` and are used so far.
    fn instances_to_check(&self) -> Vec<(DefId, mir_ty::GenericArgsRef<'tcx>)> {
        let tcx = self.tcx;
        let law_uses = self.ctx.law_uses().into_iter().filter_map(|(law, args)| {
            let trait_def_id = tcx.trait_of_assoc(law)?;
            Some((
                trait_def_id,
                tcx.erase_regions(args.truncate_to(tcx, tcx.generics_of(trait_def_id))),
            ))
        });
        let derived_self_tys: Vec<mir_ty::Ty<'tcx>> = self
            .ctx
            .pending_pred_instance_requests()
            .into_iter()
            .filter(|(pred_def_id, _)| self.ctx.is_derived_predicate(*pred_def_id))
            .filter_map(|(pred_def_id, args)| {
                analyze::derived_pred::generic_impl_instance(tcx, pred_def_id, args)
            })
            .map(|(_, trait_args)| trait_args.type_at(0))
            .collect();
        // Every trait with an impl of the set, at each type a derived predicate is requested at.
        // Only traits with no parameter beside `Self`, whose arguments the type alone gives; a
        // law of another trait is checked where its contract is used (`law_uses`), and a use not
        // checked is rejected (`derived_pred::check_law_uses`). Sorted, so that the checks, and
        // the query, come in one order.
        let mut law_traits: Vec<DefId> = self
            .ctx
            .per_instance_law_impls
            .iter()
            .filter_map(|impl_def_id| tcx.trait_id_of_impl(*impl_def_id))
            .filter(|trait_def_id| tcx.generics_of(*trait_def_id).count() == 1)
            .collect();
        law_traits.sort_by_key(|trait_def_id| tcx.def_path_hash(*trait_def_id));
        law_traits.dedup();
        let at_derived = derived_self_tys.iter().flat_map(|ty| {
            law_traits
                .iter()
                .map(|trait_def_id| (*trait_def_id, tcx.mk_args(&[(*ty).into()])))
        });
        law_uses
            .chain(at_derived)
            .filter(|(trait_def_id, trait_args)| {
                analyze::derived_pred::select_generic_impl(tcx, *trait_def_id, trait_args)
                    .is_some_and(|(impl_def_id, _)| {
                        self.ctx.per_instance_law_impls.contains(&impl_def_id)
                    })
            })
            .collect()
    }

    /// Checks each law of `trait_def_id` at the concrete `trait_args`, at the impl of
    /// `per_instance_law_impls` they select.
    fn check_laws_at(&mut self, trait_def_id: DefId, trait_args: mir_ty::GenericArgsRef<'tcx>) {
        let Some((impl_def_id, impl_args)) =
            analyze::derived_pred::select_generic_impl(self.tcx, trait_def_id, trait_args)
        else {
            return;
        };
        let laws = self
            .ctx
            .trait_laws
            .borrow()
            .get(&trait_def_id)
            .cloned()
            .unwrap_or_default();
        let implemented = self.tcx.impl_item_implementor_ids(impl_def_id);
        for law_def_id in laws {
            if let Some(own) = implemented.get(&law_def_id) {
                // The impl's own proof, at the instance, against the trait's contract there.
                if let Some(own_local) = own.as_local() {
                    self.check_law_body(own_local, law_def_id, trait_args, impl_args, *own);
                }
            } else if defined_by_parent_impl(self.tcx, impl_def_id, law_def_id) {
                self.check_parent_impl_law_at(law_def_id, trait_args);
            } else {
                self.check_inherited_law(impl_def_id, law_def_id, trait_args);
            }
        }
    }

    /// Checks the proof of `law_def_id` that the impl selected at the concrete `trait_args` takes
    /// from an impl it specializes, at the instance: that impl's items are resolved there to the
    /// selected impl's overrides, which a check over that impl's own parameters does not see.
    fn check_parent_impl_law_at(
        &mut self,
        law_def_id: DefId,
        trait_args: mir_ty::GenericArgsRef<'tcx>,
    ) {
        let typing_env = mir_ty::TypingEnv::fully_monomorphized();
        let resolved = (self.tcx.generics_of(law_def_id).count() == trait_args.len())
            .then(|| mir_ty::Instance::try_resolve(self.tcx, typing_env, law_def_id, trait_args))
            .and_then(|resolved| resolved.ok().flatten());
        let checked = resolved.is_some_and(|instance| {
            instance.def_id().as_local().is_some_and(|body| {
                self.check_law_body(
                    body,
                    law_def_id,
                    trait_args,
                    instance.args,
                    instance.def_id(),
                )
            })
        });
        // Unchecked, the law would be assumed of the instance's predicates without a proof.
        if !checked {
            self.tcx.dcx().span_err(
                self.tcx.def_span(law_def_id),
                format!(
                    "the law `{}` cannot be checked at `{trait_args:?}`, where the selected impl \
                     takes its proof from an impl it specializes",
                    self.tcx.def_path_str(law_def_id)
                ),
            );
        }
    }

    /// Check a local def's body with its type parameters left as opaque types (a no-op
    /// substitution if the def is monomorphic).
    fn analyze_placeholder(&mut self, local_def_id: LocalDefId) {
        if !self.tcx.def_kind(local_def_id).is_fn_like() {
            return;
        };
        if self.skip_analysis.contains(&local_def_id) {
            tracing::debug!("this is marked as skip analysis: {:?}", local_def_id);
            return;
        }

        let Some(expected) = self.ctx.concrete_def_ty(local_def_id.to_def_id()) else {
            // when the local_def_id is deferred it would be skipped
            tracing::debug!("this is marked as deferred type: {:?}", local_def_id);
            return;
        };

        let expected = expected.clone();
        let generic_args = self.placeholder_generic_args(local_def_id);
        self.ctx
            .local_def_analyzer(local_def_id)
            .generic_args(generic_args)
            .run(&expected);
    }

    /// Whether a type parameter in scope of `local_def_id` (its own or an enclosing item's) is
    /// bounded by `FnMut`. `Fn` and `FnOnce` bounds do not count: their closure state does not
    /// change between calls, and such defs keep their generic verification.
    fn has_fn_mut_bounded_param(&self, local_def_id: LocalDefId) -> bool {
        self.tcx.def_kind(local_def_id).is_fn_like()
            && !analyze::fn_mut_bounded_params(self.tcx, local_def_id.to_def_id()).is_empty()
    }

    /// Whether `local_def_id` has a const parameter, its own or an enclosing item's.
    fn has_const_param(&self, local_def_id: LocalDefId) -> bool {
        let generics = self.tcx.generics_of(local_def_id);
        (0..generics.count()).any(|idx| {
            matches!(
                generics.param_at(idx, self.tcx).kind,
                mir_ty::GenericParamDefKind::Const { .. }
            )
        })
    }

    /// Indices of the type parameters bound by a trait other than `Sized`, including bounds
    /// inherited from the parent impl or trait.
    fn constrained_type_params(&self, local_def_id: LocalDefId) -> HashSet<u32> {
        let mut constrained_params = HashSet::new();
        let predicates = self
            .tcx
            .predicates_of(local_def_id)
            .instantiate_identity(self.tcx);
        let sized_trait = self.tcx.lang_items().sized_trait().unwrap();
        for clause in predicates.predicates {
            let mir_ty::ClauseKind::Trait(pred) = clause.kind().skip_binder() else {
                continue;
            };
            if pred.def_id() == sized_trait {
                continue;
            };
            for arg in pred.trait_ref.args.iter().flat_map(|ty| ty.walk()) {
                let Some(ty) = arg.as_type() else {
                    continue;
                };
                let mir_ty::TyKind::Param(param_ty) = ty.kind() else {
                    continue;
                };
                constrained_params.insert(param_ty.index);
            }
        }
        constrained_params
    }

    fn placeholder_generic_args(&self, local_def_id: LocalDefId) -> mir_ty::GenericArgsRef<'tcx> {
        let mut args: Vec<mir_ty::GenericArg<'tcx>> = Vec::new();

        let generics = self.tcx.generics_of(local_def_id);
        for idx in 0..generics.count() {
            let param = generics.param_at(idx, self.tcx);
            let arg = match param.kind {
                mir_ty::GenericParamDefKind::Type { .. } => {
                    let new_param = mir_ty::Ty::new_param(self.tcx, param.index, param.name).into();
                    tracing::debug!(
                        "replace the cosnstrained param {:#?} with the new param {:#?}.",
                        param,
                        new_param
                    );
                    new_param
                }
                mir_ty::GenericParamDefKind::Const { .. } => mir_ty::Const::new_param(
                    self.tcx,
                    mir_ty::ParamConst::new(param.index, param.name),
                )
                .into(),
                mir_ty::GenericParamDefKind::Lifetime => self.tcx.lifetimes.re_erased.into(),
            };
            args.push(arg);
        }

        self.tcx.mk_args(&args)
    }

    fn assert_callable_entry(&mut self) {
        if let Some((def_id, _)) = self.tcx.entry_fn(()) {
            // we want to assert entry function is safe to execute without any assumption
            // TODO: replace code here with relate_* in Env + Refine context (created with empty env)
            let entry_ty = self
                .ctx
                .concrete_def_ty(def_id)
                .unwrap()
                .ty
                .as_function()
                .unwrap()
                .clone();
            let mut builder = chc::ClauseBuilder::default();
            for (param_idx, param_ty) in entry_ty.params.iter_enumerated() {
                let param_sort = param_ty.ty.to_sort();
                if !param_sort.is_singleton() {
                    let chc_var = builder.add_mapped_var(param_idx, param_sort.clone());
                    builder.add_environment_origin(
                        debug::origin::Entry::parameter(param_idx, &param_sort)
                            .var_mapping(param_idx, chc_var),
                    );
                }
            }
            for param_ty in entry_ty.params {
                let cs = builder
                    .clone()
                    .with_value_var(&param_ty.ty)
                    .head(param_ty.refinement);
                self.ctx.extend_clauses(cs);
            }
        }
    }
}

impl<'tcx, 'ctx> Analyzer<'tcx, 'ctx> {
    pub fn new(ctx: &'ctx mut analyze::Analyzer<'tcx>) -> Self {
        let tcx = ctx.tcx;
        let skip_analysis = HashSet::default();
        let selection = analyze::selection::Selection::from_env();
        let body_checks = ctx.body_checks();
        Self {
            ctx,
            tcx,
            skip_analysis,
            trusted: HashSet::new(),
            selection,
            body_checks,
        }
    }

    /// Stops at a `Model` impl of the crate whose model holds a value without a model (a `str`, a
    /// raw or function pointer, a trait object; `model_eq::modelless_part`), such as `impl Model
    /// for S { type Ty = S; }` of a struct holding a `&str`: the part has the null sort, so a
    /// specification comparing models of the type, also at a type parameter instantiated with it,
    /// would hold of any two values (`==`) or of none (`!=`). Stops as well at the model of a type
    /// holding a `&mut`, or, with the specifications of threads, a value whose own model is a
    /// `Final` (a thread's handle), that has no part whose type shows a final value: a contract
    /// over the model could give one where a `ghost!` may read it (`ghost_final_value`).
    fn check_model_impls(&self) {
        let Some(model_ty) = self.ctx.def_ids().model_ty() else {
            return;
        };
        let model_trait = self.tcx.parent(model_ty);
        for &impl_did in self.tcx.local_trait_impls(model_trait) {
            let self_ty = self.tcx.type_of(impl_did).instantiate_identity();
            if self_ty.ty_adt_def().map(|adt| adt.did()) == self.ctx.def_ids().dyn_model() {
                continue;
            }
            let Some(assoc) = self
                .tcx
                .associated_items(impl_did.to_def_id())
                .in_definition_order()
                .find(|item| item.trait_item_def_id == Some(model_ty))
            else {
                continue;
            };
            let ty = self.tcx.type_of(assoc.def_id).instantiate_identity();
            if let Some(part) = analyze::model_eq::modelless_part(self.tcx, &self.ctx.def_ids(), ty)
            {
                self.tcx.dcx().span_fatal(
                    self.tcx.def_span(impl_did),
                    format!(
                        "thrust: the model `{ty}` holds `{part}`, which has no model, so \
                         specifications could not tell its values apart"
                    ),
                );
            }
            let type_builder = self
                .ctx
                .type_builder(self.ctx.def_ids(), impl_did.to_def_id());
            let typing_env = mir_ty::TypingEnv::post_analysis(self.tcx, impl_did);
            // A `PhantomData<&mut T>` stands for a `&mut` only next to a pointer, as in
            // `slice::IterMut`.
            let has_pointer =
                analyze::reaches(self.tcx, typing_env, self_ty, |ty| match ty.kind() {
                    mir_ty::TyKind::RawPtr(..)
                    | mir_ty::TyKind::Ref(_, _, mir_ty::Mutability::Mut) => analyze::Reach::Found,
                    mir_ty::TyKind::Ref(..) => analyze::Reach::Stop,
                    mir_ty::TyKind::Adt(adt, _) if adt.is_phantom_data() => analyze::Reach::Stop,
                    _ => analyze::Reach::Parts,
                });
            let held = if has_pointer && analyze::may_hold_mut_ref(self.tcx, typing_env, self_ty) {
                "a `&mut`"
            } else if self.ctx.def_ids().has_thread_specs()
                && type_builder.may_hold_final_model(self_ty)
            {
                "a value modelled by a `model::Final<_>`"
            } else {
                continue;
            };
            if !type_builder.shows_final_value(ty) {
                self.tcx.dcx().span_fatal(
                    self.tcx.def_span(impl_did),
                    format!(
                        "thrust: `{self_ty}` holds {held}, but its model `{ty}` has no \
                         `model::Mut<_>` or `model::Final<_>`: a final value that it gives as any \
                         other type could be read in a `ghost!`"
                    ),
                );
            }
        }
    }

    pub fn run(&mut self) {
        let span = tracing::debug_span!("crate", krate = %self.tcx.crate_name(rustc_span::def_id::LOCAL_CRATE));
        let _guard = span.enter();

        let proof_branch = self.ctx.def_ids().proof_branch();
        let markers = [
            self.ctx.def_ids().ghost_marker(),
            self.ctx.def_ids().choose_marker(),
        ];
        let forall_marker = self.ctx.def_ids().lemma_forall_marker();
        let proof_calls =
            analyze::lemma::check_lemmas(self.tcx, proof_branch, markers, forall_marker);
        self.check_model_impls();
        self.check_invariant_impls();
        self.check_sealed_impls();
        self.check_crate_types_only_impls();
        self.check_specialization_in_std_only();
        self.analyze_raw_command_annot();
        self.register_trait_laws();
        self.check_restated_laws();
        self.check_law_clauses();
        analyze::lemma::check_law_cycles(self.tcx, &proof_calls);
        self.report_unmatched_selection();
        self.refine_local_defs();
        self.ctx.record_trait_spec_premises();
        self.check_impl_contracts();
        analyze::lemma::check_proof_branches(self.tcx, proof_branch, forall_marker, |def_id| {
            !self.skip_analysis.contains(&def_id)
        });
        let keys: Vec<_> = self.tcx.mir_keys(()).iter().copied().collect();
        self.ctx.record_hist_inv_specified_params(keys.into_iter());
        self.ctx.set_trusted_bodies(self.trusted.clone());
        if self.ctx.per_instance_generics() {
            self.ctx.per_instance_law_impls = analyze::derived_pred::per_instance_law_impls(
                self.tcx,
                &self.ctx.trait_laws.borrow(),
            );
        }
        let per_instance = self.analyze_local_defs();
        self.fix_entered_preconditions();
        self.check_locks_in_unanalyzed_code();
        // Std, or the check of locks, may have been found to run some of them at closures of
        // its own.
        let per_instance = self.analyze_reused_fn_mut_defs(per_instance);
        // The compatibility mode with Creusot, Verus and Prusti, which check every function.
        if std::env::var_os("THRUST_CHECK_UNCALLED_FNS").is_some() {
            self.fix_unnamed_fn_preconditions();
        }
        self.check_instance_laws();
        self.ctx.emit_pending_pred_instances();
        self.ctx.emit_pending_laws();
        self.ctx.emit_fn_mut_instance_obligations();
        self.ctx.check_reused_instances();
        self.stop_reused_without_analysis(per_instance);
        self.ctx.check_derived_predicates();
        self.check_invariants_not_assumed_unanalyzed();
        self.assert_callable_entry();
    }

    /// Stops at an `Invariant` impl whose self type is not an ADT defined in the crate (not in the injected
    /// `std.rs`), as Creusot allows
    /// type invariants only on a crate's own types. The functions of a foreign type, std's
    /// among them, are not written over its invariant, so they could return values that break it.
    fn check_invariant_impls(&self) {
        let Some(trait_did) = self.ctx.def_ids().type_invariant() else {
            return;
        };
        for &impl_did in self.tcx.local_trait_impls(trait_did) {
            let self_ty = self.tcx.type_of(impl_did).instantiate_identity();
            let own_adt = self_ty.ty_adt_def().is_some_and(|adt| {
                adt.did()
                    .as_local()
                    .is_some_and(|local| !analyze::is_injected_std(self.tcx, local))
            });
            if own_adt {
                continue;
            }
            self.tcx.dcx().span_fatal(
                self.tcx.def_span(impl_did),
                format!(
                    "`Invariant` can be implemented only for a type defined in this crate, \
                     not `{self_ty}`"
                ),
            );
        }
    }

    /// The impls of the local traits marked with `attr` that lie outside the file defining the
    /// trait, with the trait: `std.rs` defines them, injected or compiled as a source file (a test
    /// of `std.rs`'s own impls includes it), so the file and not the injection marks its impls.
    fn impls_outside_trait_file(&self, attr: &[rustc_span::Symbol]) -> Vec<(DefId, LocalDefId)> {
        let source_map = self.tcx.sess.source_map();
        let file_of =
            |span: rustc_span::Span| source_map.lookup_source_file(span.lo()).name.clone();
        let mut outside = Vec::new();
        for (trait_did, impls) in self.tcx.all_local_trait_impls(()) {
            if !analyze::annot::has_thrust_attr(self.tcx, *trait_did, attr) {
                continue;
            }
            let trait_file = file_of(self.tcx.def_span(*trait_did));
            for &impl_did in impls {
                if file_of(self.tcx.def_span(impl_did)) != trait_file {
                    outside.push((*trait_did, impl_did));
                }
            }
        }
        outside
    }

    /// Stops at an impl of a trait marked `#[thrust::sealed]` outside the file that defines the
    /// trait (`std.rs`). Such a trait stands for a std marker trait, which std's impls specialize
    /// on, and `std.rs` implements it for the types std implements the marker for; another impl
    /// would make a spec impl specialized on it claim std's specialized behaviour for a type std
    /// runs the general impl on.
    fn check_sealed_impls(&self) {
        let outside = self.impls_outside_trait_file(&analyze::annot::sealed_path());
        if let Some(&(trait_did, impl_did)) = outside.first() {
            self.tcx.dcx().span_fatal(
                self.tcx.def_span(impl_did),
                format!(
                    "`{}` stands for a std marker trait and is implemented only in Thrust's \
                     std.rs",
                    self.tcx.def_path_str(trait_did)
                ),
            );
        }
    }

    /// Stops at an impl of a trait marked `#[thrust::crate_types_only]` outside the file that
    /// defines it (`std.rs`) unless, at the impl's type, each std trait it extends is implemented
    /// by an impl of the crate. Such a spec trait carries `std.rs` contracts of the std trait's
    /// methods that hold of every type implementing it (`IteratorSpec` of `Iterator::next`,
    /// `FromIteratorSpec` of `FromIterator::from_iter`), which is sound only where the impl that
    /// runs is checked against them: a crate's impl is, std's (`RangeFrom`'s `Iterator`, or
    /// `Box<I>`'s for a crate iterator `I`) is not. Creusot's spec traits, in a crate of their own,
    /// can be implemented only for the user's types by the orphan rule, which admits `Box` of a
    /// user's type too; the impl selected is what decides here (`&IndexVec`'s `IntoIterator` is
    /// the crate's).
    fn check_crate_types_only_impls(&self) {
        let attr = analyze::annot::crate_types_only_path();
        for (trait_did, impl_did) in self.impls_outside_trait_file(&attr) {
            let Some(std_impl) = self.std_supertrait_not_crate_impl(impl_did) else {
                continue;
            };
            let self_ty = self.tcx.type_of(impl_did).instantiate_identity();
            self.tcx.dcx().span_fatal(
                self.tcx.def_span(impl_did),
                format!(
                    "`{}` is implemented only where the crate implements the std trait it \
                     extends: the specifications over it hold of a type whose impl Thrust checks \
                     against them, and `{std_impl}` at `{self_ty}` is not the crate's",
                    self.tcx.def_path_str(trait_did)
                ),
            );
        }
    }

    /// The first std supertrait (one not defined in the crate) of the trait `impl_did`
    /// implements whose impl at `impl_did`'s self type is not an impl of the crate outside the
    /// injected `std.rs`, or `None` when every such impl is.
    fn std_supertrait_not_crate_impl(&self, impl_did: LocalDefId) -> Option<String> {
        use rustc_infer::infer::TyCtxtInferExt as _;
        use rustc_middle::traits::ImplSource;
        use rustc_trait_selection::traits::{Obligation, ObligationCause, SelectionContext};

        let impl_ref = self.tcx.impl_trait_ref(impl_did)?.instantiate_identity();
        let typing_env = mir_ty::TypingEnv::non_body_analysis(self.tcx, impl_did);
        let (infcx, param_env) = self.tcx.infer_ctxt().build_with_typing_env(typing_env);
        let mut selcx = SelectionContext::new(&infcx);
        analyze::extern_spec::supertrait_bounds(self.tcx, impl_ref)
            .into_iter()
            .filter(|bound| !bound.def_id.is_local())
            .find(|&bound| {
                let obligation =
                    Obligation::new(self.tcx, ObligationCause::dummy(), param_env, bound);
                let crate_impl = match selcx.select(&obligation) {
                    Ok(Some(ImplSource::UserDefined(data))) => data
                        .impl_def_id
                        .as_local()
                        .filter(|local| !analyze::is_injected_std(self.tcx, *local)),
                    _ => None,
                };
                crate_impl.is_none()
            })
            .map(|bound| self.tcx.def_path_str(bound.def_id))
    }

    /// Stops at specialization outside the injected `std.rs` (a `default` item, a `default impl`,
    /// an impl that specializes another) when the crate does not enable `specialization` itself:
    /// Thrust enables it for `std.rs`, and rustc would reject the crate's own use without it.
    fn check_specialization_in_std_only(&self) {
        if crate::CRATE_ENABLES_SPECIALIZATION.load(std::sync::atomic::Ordering::Relaxed) {
            return;
        }
        for (trait_did, impls) in self.tcx.all_local_trait_impls(()) {
            let Ok(graph) = self.tcx.specialization_graph_of(*trait_did) else {
                continue;
            };
            for &impl_did in impls {
                if analyze::is_injected_std(self.tcx, impl_did) {
                    continue;
                }
                let impl_def_id = impl_did.to_def_id();
                let specializes = graph.parent(impl_def_id) != *trait_did;
                let has_default = self.tcx.defaultness(impl_def_id).is_default()
                    || self
                        .tcx
                        .associated_item_def_ids(impl_def_id)
                        .iter()
                        .any(|item| self.tcx.defaultness(*item).is_default());
                if specializes || has_default {
                    self.tcx.dcx().span_fatal(
                        self.tcx.def_span(impl_did),
                        "specialization needs `#![feature(specialization)]` in the crate; Thrust \
                         enables it only for its std.rs",
                    );
                }
            }
        }
    }

    /// Checks that each `#[thrust::law]` restated on an impl item (as Creusot writes it)
    /// implements a law of a trait.
    fn check_restated_laws(&self) {
        for item_id in self.tcx.hir_crate_items(()).impl_items() {
            let local_def_id = item_id.owner_id.def_id;
            let restated = analyze::annot::has_thrust_attr(
                self.tcx,
                local_def_id.to_def_id(),
                &analyze::annot::law_path(),
            );
            if restated && !self.is_law_impl(local_def_id) {
                self.tcx.dcx().span_err(
                    self.tcx.def_span(local_def_id),
                    "`#[thrust_macros::law]` on a method that implements no law of a trait",
                );
            }
        }
    }

    /// Refuses a clause that a law states for itself, on the trait's law or on an impl's proof of
    /// it. A use of the law does not check the clause, so what the proof takes from it need not
    /// hold there: a law of `R` for `U: R`, or the law being proved for `Self: Tr`. Creusot refuses
    /// such laws too (`validate/traits.rs`, `validate_traits`).
    fn check_law_clauses(&self) {
        let items = self.tcx.hir_crate_items(());
        let trait_laws = items
            .trait_items()
            .map(|item| item.owner_id.def_id)
            .filter(|law| self.is_trait_law(*law));
        let proofs = items
            .impl_items()
            .map(|item| item.owner_id.def_id)
            .filter(|proof| self.is_law_impl(*proof));
        for law in trait_laws.chain(proofs) {
            for (clause, span) in self.tcx.predicates_of(law).predicates {
                if self.is_assumed_of_every_type(*clause) {
                    continue;
                }
                self.tcx
                    .dcx()
                    .struct_span_err(
                        *span,
                        format!(
                            "the law `{}` has the bound `{clause}` of its own, which is not \
                             checked where the law is used",
                            self.tcx.def_path_str(law)
                        ),
                    )
                    .with_help(
                        "a law holds wherever its trait is implemented: state the bound on the \
                         trait, or leave it out",
                    )
                    .emit();
            }
        }
    }

    /// Whether `clause` says of a type only what a specification takes to hold of every type: that
    /// it is sized, outlives a lifetime, has a model, or has a model with `PartialEq`. The last
    /// two are the clauses `#[thrust_macros::context]` adds to a function. Where the crate may
    /// specialize its impls, a sized type may have another impl than an unsized one, so there it
    /// matters whether a type is sized.
    fn is_assumed_of_every_type(&self, clause: mir_ty::Clause<'tcx>) -> bool {
        let pred = match clause.kind().skip_binder() {
            mir_ty::ClauseKind::TypeOutlives(_) | mir_ty::ClauseKind::RegionOutlives(_) => {
                return true
            }
            mir_ty::ClauseKind::Trait(pred) => pred,
            _ => return false,
        };
        let lang_items = self.tcx.lang_items();
        if Some(pred.def_id()) == lang_items.sized_trait() {
            return !crate::CRATE_ENABLES_SPECIALIZATION.load(std::sync::atomic::Ordering::Relaxed);
        }
        let Some(model_ty) = self.ctx.def_ids().model_ty() else {
            return false;
        };
        if pred.def_id() == self.tcx.parent(model_ty) {
            return true;
        }
        let self_is_model = matches!(
            pred.self_ty().kind(),
            mir_ty::Alias(mir_ty::Projection, alias) if alias.def_id == model_ty
        );
        self_is_model
            && Some(pred.def_id()) == lang_items.eq_trait()
            && pred.trait_ref.args.type_at(1) == pred.self_ty()
    }

    /// Checks that no code Thrust does not analyze runs crate code that relies on a type's
    /// invariant ([`analyze::Analyzer::stop_invariant_assumed_unanalyzed`]).
    fn check_invariants_not_assumed_unanalyzed(&mut self) {
        let (roots, generic) = self.walk_roots();
        let is_analyzed = analyzed_fns(self.tcx, &self.skip_analysis);
        self.ctx
            .stop_invariant_assumed_unanalyzed(roots, generic, is_analyzed);
    }

    /// Checks that code Thrust does not analyze keeps the invariants of mutexes
    /// ([`analyze::Analyzer::check_unanalyzed_locks`]). The check may analyze a generic function
    /// at another instance, which may run more such code.
    fn check_locks_in_unanalyzed_code(&mut self) {
        if !self.ctx.crate_locks_mutexes() {
            return;
        }
        let mut checked = HashSet::new();
        loop {
            let before = checked.len();
            let (roots, generic) = self.walk_roots();
            let is_analyzed = analyzed_fns(self.tcx, &self.skip_analysis);
            self.ctx
                .check_unanalyzed_locks(roots, generic, is_analyzed, &mut checked);
            if checked.len() == before {
                return;
            }
        }
    }

    /// The roots of the walks over what the crate can run: the fn-like defs whose bodies are
    /// analyzed, monomorphic ones as instances and generic ones by def, the monomorphic trusted
    /// functions and the entry function.
    fn walk_roots(&self) -> (Vec<mir_ty::Instance<'tcx>>, Vec<rustc_span::def_id::DefId>) {
        let (mut roots, trusted, generic) = self.walk_roots_with_trusted_apart();
        roots.extend(trusted);
        (roots, generic)
    }

    /// [`Self::walk_roots`] with the monomorphic trusted functions returned apart from the other
    /// roots.
    #[allow(clippy::type_complexity)]
    fn walk_roots_with_trusted_apart(
        &self,
    ) -> (
        Vec<mir_ty::Instance<'tcx>>,
        Vec<mir_ty::Instance<'tcx>>,
        Vec<rustc_span::def_id::DefId>,
    ) {
        let analyzed = self.tcx.mir_keys(()).iter().copied().filter(|def_id| {
            let id = def_id.to_def_id();
            !self.skip_analysis.contains(def_id)
                && self.tcx.def_kind(id).is_fn_like()
                && !self.tcx.is_closure_like(id)
        });
        let (generic, monomorphic): (Vec<_>, Vec<_>) =
            analyzed.map(LocalDefId::to_def_id).partition(|def_id| {
                self.tcx
                    .generics_of(*def_id)
                    .requires_monomorphization(self.tcx)
            });
        // A trusted function and the entry function are roots too: a trusted body may run
        // verified code, though no verified caller exists.
        let trusted = self
            .trusted
            .iter()
            .map(|def_id| def_id.to_def_id())
            .filter(|def_id| {
                !self.tcx.is_closure_like(*def_id)
                    && !self
                        .tcx
                        .generics_of(*def_id)
                        .requires_monomorphization(self.tcx)
            });
        let entry = self.tcx.entry_fn(()).map(|(def_id, _)| def_id);
        let instances = |def_ids: Vec<_>| -> Vec<_> {
            def_ids
                .into_iter()
                .map(|def_id| mir_ty::Instance::mono(self.tcx, def_id))
                .collect()
        };
        let roots = instances(monomorphic.into_iter().chain(entry).collect());
        (roots, instances(trusted.collect()), generic)
    }

    /// Whether `def_id` is a crate function whose instances are verified code on the walks over
    /// what the crate can run: not trusted, and analyzed or a derived method, which is not trusted
    /// by the user since it relies on the fields' impls.
    fn is_verified_code(&self, def_id: rustc_span::def_id::DefId) -> bool {
        let Some(local) = def_id.as_local() else {
            return false;
        };
        if self.trusted.contains(&local) {
            return false;
        }
        let derived = self
            .tcx
            .impl_of_assoc(def_id)
            .is_some_and(|impl_did| self.tcx.is_automatically_derived(impl_did));
        derived || self.is_analyzed(def_id)
    }

    /// Whether `def_id` is a fn-like def of the crate whose body Thrust analyzes.
    fn is_analyzed(&self, def_id: rustc_span::def_id::DefId) -> bool {
        analyzed_fns(self.tcx, &self.skip_analysis)(def_id)
    }

    /// Fixes the precondition of each crate function with an inferred contract that code Thrust
    /// does not analyze can run ([`analyze::unanalyzed_entry`]): a function or method entered
    /// so is checked under its precondition holding of every argument, unless the entering
    /// contract names it with `pre!`. A closure is not fixed: the entering contract states its
    /// `pre!`, which the analyzed call discharges. A written contract is used at the type arguments
    /// of the entry ([`analyze::Analyzer::use_written_contract`]).
    fn fix_entered_preconditions(&mut self) {
        let entries = self.unanalyzed_entries();
        for (callee, from, ty) in &entries.escaping_fn_ptrs {
            self.stop_escaping_fn_ptr(*callee, *from, *ty);
        }
        let mut fixed = HashSet::new();
        for (callee, from) in &entries.items {
            // A method entered through a vtable runs on the value the trait object packs, whose
            // invariant the packing required.
            let through_vtable = matches!(from.def, mir_ty::InstanceKind::Virtual(..));
            // Also of a callee that a trusted function of the crate entered before.
            if !from.def_id().is_local() {
                self.ctx.record_method_std_runs(*callee);
            }
            if !fixed.insert((*callee, through_vtable)) {
                continue;
            }
            self.ctx.check_trait_spec_premises_at_entry(*callee, *from);
            // A call through the trait object takes the trait's contract, which states nothing
            // when the trait writes none (`requires(true)`, as Creusot and Prusti take an omitted
            // one). The method refines it, so a `requires` of its own must hold of every
            // argument as well.
            let written = self.ctx.states_precondition(callee.def_id());
            if written && !through_vtable {
                tracing::debug!(%callee, %from, "written contract used by code Thrust does not analyze");
                self.ctx.use_written_contract(*callee);
                continue;
            }
            if !written {
                self.stop_unanalyzed_closure_arg(*callee, *from);
            }
            let fn_ty = if through_vtable {
                self.ctx.entered_fn_ty(*callee)
            } else {
                self.ctx.entered_inferred_fn_ty(*callee)
            };
            let Some(fn_ty) = fn_ty else {
                continue;
            };
            tracing::debug!(%callee, %from, "entered from code Thrust does not analyze");
            let receiver = through_vtable
                .then(|| self.ctx.receiver_invariant(*callee))
                .flatten()
                .map(|receiver| {
                    let receiver_idx = rty::FunctionParamIdx::from_usize(0);
                    (receiver_idx, receiver.map_free_var(|var| match var {}))
                });
            let mut assumed: Vec<_> = receiver.into_iter().collect();
            if !through_vtable {
                assumed.extend(self.ctx.guards_given_by_unanalyzed_code(*callee));
            }
            let clauses = analyze::Analyzer::accepts_every_argument(&fn_ty, &assumed);
            self.ctx.extend_clauses(clauses);
        }
    }

    /// Fixes the precondition of each function that no other code of the crate names
    /// ([`Self::unnamed_entries`]): it is checked for every argument of which its parameters'
    /// type invariants hold, as a written `requires(true)` or `#[thrust::callable]` has it.
    fn fix_unnamed_fn_preconditions(&mut self) {
        for def_id in self.unnamed_entries() {
            let instance = mir_ty::Instance::mono(self.tcx, def_id);
            let Some(fn_ty) = self.ctx.entered_inferred_fn_ty(instance) else {
                continue;
            };
            tracing::debug!(%instance, "named by no other code of the crate");
            let invariants = self.ctx.required_type_invariants(def_id.expect_local());
            let clauses = analyze::Analyzer::accepts_every_argument(&fn_ty, &invariants);
            self.ctx.extend_clauses(clauses);
        }
    }

    /// Stops at a function pointer that the analyzed `callee` hands to `from`, which Thrust does
    /// not analyze, by returning it or storing it behind a `&mut`: the walk does not see the
    /// function it points to called, so nothing requires its precondition there.
    fn stop_escaping_fn_ptr(
        &self,
        callee: mir_ty::Instance<'tcx>,
        from: mir_ty::Instance<'tcx>,
        ty: mir_ty::Ty<'tcx>,
    ) {
        self.tcx.dcx().span_fatal(
            self.tcx.def_span(callee.def_id()),
            format!(
                "`{callee}` gives `{ty}` to `{from}`, which Thrust does not analyze, and nothing \
                 requires its precondition there: keep the function pointer in verified code"
            ),
        );
    }

    /// Stops at `callee`, whose precondition is inferred, entered from `from`, which Thrust does
    /// not analyze, at a closure of a body Thrust does not analyze either: such a closure has no
    /// contract to check `callee`'s body against.
    fn stop_unanalyzed_closure_arg(
        &self,
        callee: mir_ty::Instance<'tcx>,
        from: mir_ty::Instance<'tcx>,
    ) {
        let closure = callee
            .args
            .types()
            .flat_map(|ty| ty.walk())
            .find_map(|arg| match arg.as_type().map(|ty| *ty.kind()) {
                Some(mir_ty::TyKind::Closure(def_id, _))
                    if def_id.is_local() && !self.is_analyzed(def_id) =>
                {
                    Some(def_id)
                }
                _ => None,
            });
        let Some(closure) = closure else {
            return;
        };
        self.tcx.dcx().span_fatal(
            self.tcx.def_span(callee.def_id()),
            format!(
                "`{from}`, which Thrust does not analyze, runs `{callee}` at the closure `{}` of \
                 a body Thrust does not analyze either, which has no contract to check it \
                 against: give `{}` a contract",
                self.tcx.def_path_str(closure),
                self.tcx.def_path_str(callee.def_id()),
            ),
        );
    }

    fn unanalyzed_entries(&self) -> analyze::unanalyzed_entry::Entries<'tcx> {
        // A monomorphic trusted function is entered from its analyzed callers, with what their
        // calls cover, as a generic one is; it is a root only for the paths no analyzed call
        // leads into.
        let (roots, trusted_roots, generic) = self.walk_roots_with_trusted_apart();
        let roots = self
            .ctx
            .walk_roots(roots, generic, |def_id| self.is_verified_code(def_id));
        self.ctx
            .unanalyzed_entries(roots, trusted_roots, |def_id| self.is_analyzed(def_id))
    }

    /// The crate functions that no other code of the crate names and whose precondition is
    /// inferred, checked as entries ([`Self::fix_unnamed_fn_preconditions`]) when
    /// `THRUST_CHECK_UNCALLED_FNS` is set: Creusot, Verus and Prusti check every function, one
    /// without a `requires` for every argument, and the precondition of such a function would
    /// otherwise be derived by no clause, its body left unchecked. Only a plain function or an inherent method without type or const parameters,
    /// its own or its impl's, is one. A closure is not fixed (the module documentation of
    /// [`analyze::unanalyzed_entry`]). A generic function is left out as a limit of scope, not
    /// of the scan, which sees its calls: the entry is built at the function's one instance
    /// (`Instance::mono`), which a generic function has not, and in a crate with an `Invariant`
    /// impl generic bodies are analyzed per instance only, while Creusot, Prusti and Verus check
    /// it once over its type parameters. A trait method or a trait impl's method is left out: a
    /// call resolved to it through the trait does not name it. The entry function is required of
    /// every argument already ([`Self::assert_callable_entry`]). A function outside
    /// `THRUST_VERIFY_ONLY`, one Thrust does not analyze, and a lemma variant's wrapper, which
    /// carries a specification, are not entries.
    fn unnamed_entries(&self) -> Vec<rustc_span::def_id::DefId> {
        let mentioned = self.fns_mentioned_by_others();
        let entry_fn = self.tcx.entry_fn(()).map(|(def_id, _)| def_id);
        let wrapper_path = analyze::annot::lemma_variant_wrapper_path();
        self.tcx
            .mir_keys(())
            .iter()
            .copied()
            .filter(|local| !self.is_outside_selection(*local))
            .map(LocalDefId::to_def_id)
            .filter(|def_id| {
                self.is_analyzed(*def_id)
                    && !self.tcx.is_closure_like(*def_id)
                    && Some(*def_id) != entry_fn
                    && !mentioned.contains(def_id)
                    && !self.is_trait_or_trait_impl_method(*def_id)
                    && !self
                        .tcx
                        .generics_of(*def_id)
                        .requires_monomorphization(self.tcx)
                    && !analyze::annot::has_thrust_attr(self.tcx, *def_id, &wrapper_path)
            })
            .collect()
    }

    /// Whether `def_id` is a trait's method or a method of a trait impl.
    fn is_trait_or_trait_impl_method(&self, def_id: rustc_span::def_id::DefId) -> bool {
        self.tcx.trait_of_assoc(def_id).is_some()
            || self
                .tcx
                .impl_of_assoc(def_id)
                .is_some_and(|impl_did| self.tcx.trait_id_of_impl(impl_did).is_some())
    }

    /// The crate functions whose function item the MIR of another function, closure, constant or
    /// static of the crate names: called, reified into a function pointer, or passed as a value.
    /// A function's own body and its closures do not count, so a function that only calls itself
    /// is named by no other code.
    fn fns_mentioned_by_others(&self) -> HashSet<rustc_span::def_id::DefId> {
        use rustc_middle::mir::visit::Visitor as _;
        let mut mentioned = HashSet::new();
        for &local in self.tcx.mir_keys(()) {
            let def_id = local.to_def_id();
            let body = if self.tcx.def_kind(def_id).is_fn_like() {
                if !self.tcx.is_mir_available(def_id) {
                    continue;
                }
                self.tcx.optimized_mir(def_id)
            } else if self.tcx.hir_body_const_context(local).is_some() {
                self.tcx.mir_for_ctfe(def_id)
            } else {
                continue;
            };
            let mut named = NamedFnItems::default();
            named.visit_body(body);
            let root = self.tcx.typeck_root_def_id(def_id);
            mentioned.extend(named.0.into_iter().filter(|callee| *callee != root));
        }
        mentioned
    }

    /// Records every `#[thrust::law]` function declared in a local trait.
    fn register_trait_laws(&mut self) {
        for item_id in self.tcx.hir_crate_items(()).trait_items() {
            let def_id = item_id.owner_id.to_def_id();
            let is_law =
                analyze::annot::has_thrust_attr(self.tcx, def_id, &analyze::annot::law_path());
            if !is_law {
                continue;
            }
            let trait_def_id = self
                .tcx
                .opt_associated_item(def_id)
                .and_then(|item| item.trait_container(self.tcx))
                .expect("a trait item has a trait");
            let output = self.tcx.fn_sig(def_id).skip_binder().skip_binder().output();
            if !output.is_unit() {
                self.tcx.dcx().span_fatal(
                    self.tcx.def_span(def_id),
                    format!(
                        "the trait law `{}` returns `{output}`: a law states a property of its \
                         arguments and returns `()`; an implementation proves it with its body, \
                         whose result is not named in the law",
                        self.tcx.def_path_str(def_id)
                    ),
                );
            }
            // A use has the trait's arguments alone. Creusot refuses such laws too (`validate_traits`).
            let own_param = self
                .tcx
                .generics_of(def_id)
                .own_params
                .iter()
                .find(|param| !matches!(param.kind, mir_ty::GenericParamDefKind::Lifetime));
            if let Some(param) = own_param {
                self.tcx.dcx().span_fatal(
                    self.tcx.def_span(param.def_id),
                    format!(
                        "the trait law `{}` has the generic parameter `{}` of its own, for which \
                         a use of the law has no argument: declare it on the trait",
                        self.tcx.def_path_str(def_id),
                        param.name
                    ),
                );
            }
            self.ctx.register_trait_law(trait_def_id, def_id);
        }
    }
}

/// Whether the item that `impl_def_id` takes for the trait item `item_def_id` is defined in an
/// impl it specializes (`specialization`): that impl's proof of a law, checked at that impl where
/// the items it may override stay opaque, serves this one too.
pub(super) fn defined_by_parent_impl(
    tcx: TyCtxt<'_>,
    impl_def_id: DefId,
    item_def_id: DefId,
) -> bool {
    let Some(trait_def_id) = tcx.trait_of_assoc(item_def_id) else {
        return false;
    };
    let Ok(ancestors) = tcx.trait_def(trait_def_id).ancestors(tcx, impl_def_id) else {
        return false;
    };
    ancestors.leaf_def(tcx, item_def_id).is_some_and(|leaf| {
        !leaf.defining_node.is_from_trait() && leaf.defining_node.def_id() != impl_def_id
    })
}

/// A `Drop::drop` of the crate is verified once under `requires(true)` and its postcondition
/// inferred (D57): Rust runs it wherever a value is dropped, also in code Thrust does not
/// analyze. So it takes no written contract, and is not trusted.
fn check_destructor_annotations<'tcx>(
    tcx: TyCtxt<'tcx>,
    analyzer: &analyze::local_def::Analyzer<'tcx, '_>,
    local_def_id: LocalDefId,
) {
    let span = tcx.def_span(local_def_id);
    if analyzer.has_contract_annotation() && !analyzer.is_annotated_as_unreachable() {
        tcx.dcx().span_err(span, DESTRUCTOR_CONTRACT_ERROR);
    }
    if analyzer.is_annotated_as_trusted() {
        tcx.dcx().span_err(
            span,
            "a `Drop::drop` cannot be `#[thrust::trusted]` or `#[thrust::unreachable]`: Rust \
             runs it wherever a value is dropped, so Thrust verifies it",
        );
    }
}

/// The error for a written contract on a `Drop::drop`; `thrust_macros::context` gives the same.
const DESTRUCTOR_CONTRACT_ERROR: &str = "a `Drop::drop` takes no `requires` or `ensures`: Rust runs \
     it wherever a value is dropped, so Thrust checks it under `requires(true)` and infers its effect";

/// Whether a def is a fn-like def of the crate whose body Thrust analyzes, all but those `skipped`.
fn analyzed_fns<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    skipped: &'a HashSet<LocalDefId>,
) -> impl Fn(DefId) -> bool + use<'a, 'tcx> {
    move |def_id| {
        def_id
            .as_local()
            .is_some_and(|local| !skipped.contains(&local))
            && tcx.def_kind(def_id).is_fn_like()
    }
}

/// Whether `THRUST_PER_INSTANCE_GENERICS=1` asks for each generic def with a body to be verified
/// at each instance rather than once over its type parameters.
pub(super) fn per_instance_generics_requested() -> bool {
    matches!(
        std::env::var("THRUST_PER_INSTANCE_GENERICS").as_deref(),
        Ok("1")
    )
}

fn has_type_or_const_args(args: mir_ty::GenericArgsRef<'_>) -> bool {
    args.types().next().is_some() || args.consts().next().is_some()
}

/// Whether `local_def_id` is an extern spec of a function of this crate, `target`, that covers
/// only some of its instances: it calls the target at a type argument that is not one of the
/// spec's type parameters, or at a const argument when the target takes no ghost const
/// arguments (a trait method, an impl of one, a closure; for a function that takes them, a fixed
/// const argument is a premise of the contract instead), or bounds an associated type the target
/// leaves free (`R: IntoSliceIdx<I, [T], Output = usize>` where the target has `R:
/// IntoSliceIdx<I, [T]>`), or passes its tail call's arguments in a way that does not bind to the
/// target's own parameters (a spec parameter repeated, `f::<T, T>`: its contract holds for `A = B`
/// only). The spec `requires`/`ensures` generate for a function repeats its
/// bounds, so it covers all of it.
fn is_narrower_local_spec<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def_id: LocalDefId,
    target: rustc_span::def_id::DefId,
    target_args: Option<mir_ty::GenericArgsRef<'tcx>>,
    target_takes_ghost_consts: bool,
) -> bool {
    let Some(target_args) = target_args else {
        return false;
    };
    if !target.is_local() {
        return false;
    }
    let fixes_an_arg = target_args
        .types()
        .any(|ty| !matches!(ty.kind(), mir_ty::TyKind::Param(_)))
        || (!target_takes_ghost_consts
            && target_args
                .consts()
                .any(|ct| !matches!(ct.kind(), mir_ty::ConstKind::Param(_))));
    if fixes_an_arg {
        return true;
    }
    let identity = mir_ty::GenericArgs::identity_for_item(tcx, target);
    if analyze::extern_spec::bind_spec_args_of_target(
        tcx,
        local_def_id,
        target_args,
        identity,
        target_takes_ghost_consts,
    )
    .is_none()
    {
        return true;
    }
    let target_projections: Vec<_> = tcx
        .predicates_of(target)
        .instantiate(tcx, target_args)
        .predicates
        .into_iter()
        .filter(|clause| clause.as_projection_clause().is_some())
        .map(|clause| tcx.erase_regions(clause))
        .collect();
    tcx.predicates_of(local_def_id)
        .predicates
        .iter()
        .filter(|(clause, _)| clause.as_projection_clause().is_some())
        .any(|(clause, _)| !target_projections.contains(&tcx.erase_regions(*clause)))
}

/// The local function items a MIR body names, in the types of its locals and of its constants.
#[derive(Default)]
struct NamedFnItems(HashSet<rustc_span::def_id::DefId>);

impl<'tcx> rustc_middle::mir::visit::Visitor<'tcx> for NamedFnItems {
    fn visit_ty(&mut self, ty: mir_ty::Ty<'tcx>, _: rustc_middle::mir::visit::TyContext) {
        for arg in ty.walk() {
            if let Some(mir_ty::FnDef(def_id, _)) = arg.as_type().map(|ty| *ty.kind()) {
                if def_id.is_local() {
                    self.0.insert(def_id);
                }
            }
        }
    }

    fn visit_const_operand(
        &mut self,
        constant: &rustc_middle::mir::ConstOperand<'tcx>,
        location: rustc_middle::mir::Location,
    ) {
        self.visit_ty(
            constant.const_.ty(),
            rustc_middle::mir::visit::TyContext::Location(location),
        );
    }
}
