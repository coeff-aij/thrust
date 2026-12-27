//! What a refutation tells of the program: that it is wrong, or only that it is not proved.
//!
//! The solver refutes a query both when the program breaks its specification and when an
//! annotation is too weak to prove it. A refutation is a tree of facts, each derived by one
//! clause. When each clause is a step of the program, each fact is a state a run reaches, and the
//! goal fails in a run. Many clauses only bound the program from above: the result of a call under
//! a written contract, a written loop invariant, arithmetic without overflow checks. So a clause
//! is taken for a step of the program only when the MIR it was made at is on the list below
//! ([`StepReader::reasons_of`]); of anything else the refutation shows nothing, and
//! the [`Reason`] says what it rests on.
//!
//! The constraints go on after an assertion of rustc's (an overflow check, a division) also where
//! it fails, and the run panics there ([`StepReader::checks_before`]). So past one a refuted
//! contract may be kept, and a panic may be at the assertion instead of the goal.
//!
//! This is the converse of the soundness of a refinement type system, its completeness for
//! first-order programs over scalars (Unno, Terauchi and Kobayashi, POPL 2013), and tells the two
//! cases apart as Becker, Lourenço and Marché do for Why3 (F-IDE 2021), who run the program: the
//! call the run starts from ([`Start`]) lets a harness do that too.

use num_bigint::BigInt;
use rustc_middle::mir::{self, visit::Visitor as _, BasicBlock};
use rustc_middle::ty::{self as mir_ty, TyCtxt};
use rustc_span::def_id::{DefId, LocalDefId};
use rustc_span::Span;

use crate::analyze::{self, needs_own_precondition, BodyCheck, Checks};
use crate::chc::visit::{walk_atom_ref, walk_formula_ref, walk_term_ref, Visit};
use crate::chc::{self, Function};
use crate::rty::{FunctionParamIdx, RefinedTypeVar};

use super::constraints::{is_panic, runtime_check, Provenance};
use super::formula::Term;
use super::proof::Fact;
use super::sites::{Names, Owner};
use super::{signature_span, Input};

/// What a refutation shows of the program, and the call its run starts from, when it leads back to
/// one.
#[derive(Debug, Clone)]
pub struct Outcome {
    pub conclusion: Conclusion,
    pub start: Option<Start>,
    /// Whether the goal is false only where the program panics, as a run of the call shows.
    pub by_panic: bool,
}

/// All but the last say what a run does that nothing has run. Those of a panic have the checks
/// before the goal, at one of which the run may panic instead.
#[derive(Debug, Clone)]
pub enum Conclusion {
    /// The program panics.
    ProgramFails(Vec<Reason>),
    /// A function panics for arguments its contract allows, in a call the program need not make.
    FunctionFails(Vec<Reason>),
    /// The written contract the goal checks is broken. Nothing need panic.
    ContractBroken,
    /// No more than that the program is not proved: what the refutation rests on that is no step
    /// of the program, each once at the first place it is met, the written annotations first.
    NotProved(Vec<Reason>),
}

/// What fails in a run in which the refuted goal is false.
enum Failing {
    Panic,
    Contract,
}

/// Something a refutation rests on that may hold of no run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reason {
    pub what: String,
    pub span: Option<Span>,
    /// Whether it is an annotation the program's author can strengthen.
    pub annotation: bool,
}

impl Reason {
    fn encoding(what: impl Into<String>, span: Option<Span>) -> Self {
        Reason {
            what: what.into(),
            span,
            annotation: false,
        }
    }

    fn annotation(what: impl Into<String>, span: Option<Span>) -> Self {
        Reason {
            what: what.into(),
            span,
            annotation: true,
        }
    }
}

/// The call a refutation's run starts from: a function checked for every argument its `requires`
/// allows, at arguments it allows.
#[derive(Debug, Clone)]
pub struct Start {
    pub def: LocalDefId,
    /// The arguments, as Rust expressions.
    pub args: Vec<String>,
}

impl Start {
    /// Whether the program itself makes the call: a run from another function shows only that the
    /// function fails for an argument its contract allows.
    pub fn is_main(&self, tcx: TyCtxt<'_>) -> bool {
        tcx.entry_fn(()).map(|(main, _)| main) == Some(self.def.to_def_id())
    }

    /// The call, as a Rust expression at the crate's root.
    pub fn call(&self, tcx: TyCtxt<'_>) -> String {
        let name = tcx.def_path_str(self.def.to_def_id());
        format!("{name}({})", self.args.join(", "))
    }
}

/// The parts of the refutation of a goal the conclusion is drawn from.
pub struct Refutation<'a> {
    pub goal: chc::ClauseId,
    /// The fact deriving the goal's marker.
    pub marker: &'a Fact,
    /// The clause deriving a fact, when one alone does.
    pub via: &'a dyn Fn(&Fact) -> Option<chc::ClauseId>,
    /// The predicate variable a fact is an instance of.
    pub pred: &'a dyn Fn(&Fact) -> Option<chc::PredVarId>,
}

pub struct StepReader<'a, 'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub input: &'a Input<'a>,
    pub names: &'a Names,
}

impl<'tcx> StepReader<'_, 'tcx> {
    pub fn outcome(&self, refutation: &Refutation<'_>) -> Outcome {
        let start = self.start(refutation);
        let failing = self.failing(refutation.goal);
        Outcome {
            by_panic: matches!(failing, Ok(Failing::Panic)),
            conclusion: self.conclude(refutation, failing, start.as_ref()),
            start,
        }
    }

    fn conclude(
        &self,
        refutation: &Refutation<'_>,
        failing: Result<Failing, Reason>,
        start: Option<&Start>,
    ) -> Conclusion {
        let mut reasons = Vec::new();
        if !self.input.system.raw_commands.is_empty() {
            reasons.push(Reason::annotation("a raw SMT-LIB command", None));
        }
        for fact in refutation.marker.with_premises() {
            let Some(id) = (refutation.via)(fact) else {
                // A clause's tag, which its own clause derives from nothing.
                if (refutation.pred)(fact).is_some() || !fact.premises.is_empty() {
                    reasons.push(Reason::encoding("a step the solver does not explain", None));
                }
                continue;
            };
            let clause = &self.input.system.clauses[id];
            let is_marker = std::ptr::eq(fact, refutation.marker);
            let is_head = match clause.head.pred {
                chc::Pred::Var(pred) => {
                    (refutation.pred)(fact) == Some(pred)
                        && fact.args.len() == clause.head.args.len()
                }
                _ => is_marker && id == refutation.goal,
            };
            if !is_head {
                reasons.push(Reason::encoding("a step the solver does not explain", None));
            }
            let premises: Vec<Option<chc::PredVarId>> =
                fact.premises.iter().map(|p| (refutation.pred)(p)).collect();
            let derived = |atom: &chc::Atom| match atom.pred {
                chc::Pred::Var(pred) => premises.contains(&Some(pred)),
                _ => true,
            };
            if !clause.body.atoms.iter().all(derived) {
                reasons.push(Reason::encoding("a step the solver does not explain", None));
            }
            reasons.extend(self.reasons_of(clause));
            reasons.extend(self.entry_out_of_range(refutation, fact));
        }
        let mut each_once: Vec<Reason> = Vec::new();
        for reason in reasons {
            let said = |r: &Reason| r.what == reason.what && (!reason.annotation || r == &reason);
            if !each_once.iter().any(said) {
                each_once.push(reason);
            }
        }
        match failing {
            Ok(failing) if each_once.is_empty() => {
                let checks = self.checks_before(refutation);
                return match failing {
                    Failing::Contract if checks.is_empty() => Conclusion::ContractBroken,
                    Failing::Contract => Conclusion::NotProved(checks),
                    Failing::Panic if start.is_some_and(|start| start.is_main(self.tcx)) => {
                        Conclusion::ProgramFails(checks)
                    }
                    Failing::Panic => Conclusion::FunctionFails(checks),
                };
            }
            Err(reason) if !each_once.contains(&reason) => each_once.insert(0, reason),
            Ok(_) | Err(_) => {}
        }
        each_once.sort_by_key(|reason| !reason.annotation);
        Conclusion::NotProved(each_once)
    }

    /// The assertions of rustc's the run to the goal passes, each once, when every clause of the
    /// refutation is a step of the program.
    fn checks_before(&self, refutation: &Refutation<'_>) -> Vec<Reason> {
        let mut checks = Vec::new();
        for fact in refutation.marker.with_premises() {
            let Some(id) = (refutation.via)(fact) else {
                continue;
            };
            for check in self.checks_passed(&self.input.system.clauses[id]) {
                if !checks.contains(&check) {
                    checks.push(check);
                }
            }
        }
        checks
    }

    /// The assertions of rustc's `clause` goes on after: the one its block ends in, unless the
    /// clause is made at a statement before it or checks it, and those ending the blocks whose
    /// state the block inherits.
    fn checks_passed(&self, clause: &chc::Clause) -> Vec<Reason> {
        let provenance = Provenance::of(&clause.debug_info);
        let (Some(def), Some(bb)) = (provenance.def, provenance.bb) else {
            return Vec::new();
        };
        let body = self.tcx.optimized_mir(def);
        let before_end = provenance.stmt.is_some() || provenance.checks == Some(Checks::Assert);
        blocks_back(body, bb)
            .skip(usize::from(before_end))
            .filter_map(|bb| {
                let terminator = body.basic_blocks[bb].terminator();
                let mir::TerminatorKind::Assert { msg, .. } = &terminator.kind else {
                    return None;
                };
                let what = format!("the {}, where the run may panic first", runtime_check(msg));
                Some(Reason::encoding(what, Some(terminator.source_info.span)))
            })
            .collect()
    }

    /// The call the run to the goal starts from: from the goal back through the states of its
    /// function to the function's entry, then through those of its caller, to an entry nothing
    /// calls. `None` when the refutation does not lead back to one, or an argument is no value of
    /// its parameter's type, or the entry's `requires` is not one a value can be checked against.
    fn start(&self, refutation: &Refutation<'_>) -> Option<Start> {
        let owner = |fact: &Fact| Some(self.names.preds.get(&(refutation.pred)(fact)?)?.owner);
        let mut at = refutation.marker;
        let mut entry = None;
        loop {
            let clause = (refutation.via)(at).map(|id| &self.input.system.clauses[id])?;
            let def = match entry {
                // The clause of an entry's fact is made at the function entered.
                Some((entered, _)) if at_function_entry(clause) => entered,
                _ => match Provenance::of(&clause.debug_info).def {
                    Some(def) => def,
                    // That of the entry of `main` names no function.
                    None => break,
                },
            };
            let before = at.premises.iter().find(|p| match owner(p) {
                Some(Owner::Block { def: d, .. }) => d == def,
                Some(Owner::Contract { def: d, ret: false }) => d == def,
                _ => false,
            });
            let Some(before) = before else {
                // The blocks of `main` up to here have no state of their own.
                let main = self.tcx.entry_fn(()).map(|(main, _)| main);
                if entry.is_none() && main == Some(def.to_def_id()) {
                    let args = Vec::new();
                    return Some(Start { def, args });
                }
                break;
            };
            if let Some(Owner::Block { def, bb }) = owner(before) {
                if bb == mir::START_BLOCK {
                    entry = Some((def, before));
                }
            }
            at = before;
        }
        let (def, fact) = entry?;
        let clause = &self.input.system.clauses[(refutation.via)(fact)?];
        if uninterpreted(clause).is_some() {
            return None;
        }
        let body = self.tcx.optimized_mir(def);
        let has_requires = self.has_written_contract(def.to_def_id());
        let args = body.args_iter().map(|local| {
            let ty = body.local_decls[local].ty;
            match self.value_of_local(refutation, fact, local) {
                Some(value) => rust_value(self.tcx, value, ty),
                // The entry does not read it: any value the `requires` allows will do.
                None if !has_requires => some_value(ty),
                None => None,
            }
        });
        let args = args.collect::<Option<Vec<String>>>()?;
        Some(Start { def, args })
    }

    /// The value the entry `fact` has for the parameter `local`.
    fn value_of_local<'f>(
        &self,
        refutation: &Refutation<'_>,
        fact: &'f Fact,
        local: mir::Local,
    ) -> Option<&'f Term> {
        let params = self.entry_params((refutation.pred)(fact)?)?;
        let k = params.iter().position(|param| *param == Some(local))?;
        fact.args.get(k)
    }

    /// The parameter each argument of `pred` holds, when it is the unknown of a function's entry
    /// block.
    fn entry_params(&self, pred: chc::PredVarId) -> Option<Vec<Option<mir::Local>>> {
        let Owner::Block { def, bb } = self.names.preds.get(&pred)?.owner else {
            return None;
        };
        if bb != mir::START_BLOCK {
            return None;
        }
        let blocks = &mut self.input.blocks.iter();
        let (_, _, ty) = blocks.find(|(d, b, _)| *d == def && *b == bb)?;
        let last = ty.as_ref().params.last_index()?;
        let param = |var: &chc::debug::ErasedVar| {
            let idx = match var.downcast_ref::<RefinedTypeVar<FunctionParamIdx>>()? {
                RefinedTypeVar::Free(idx) => *idx,
                RefinedTypeVar::Value => last,
                RefinedTypeVar::Existential(_) => return None,
            };
            let kind = ty.param_kind(idx);
            let entry_value = || Some(analyze::local_of_function_param(kind.outer_fn_param_idx()?));
            kind.local().or_else(entry_value)
        };
        let vars = self.input.template_vars.get(&pred)?;
        Some(vars.iter().map(|var| param(var.as_ref()?)).collect())
    }

    /// An argument an entry is given that is no value of its parameter's type: without
    /// `THRUST_CHECK_OVERFLOW` the clauses do not bound an integer by its type.
    fn entry_out_of_range(&self, refutation: &Refutation<'_>, fact: &Fact) -> Option<Reason> {
        let pred = (refutation.pred)(fact)?;
        let def = match self.names.preds.get(&pred)?.owner {
            Owner::Block { def, bb } if bb == mir::START_BLOCK => def,
            _ => return None,
        };
        let decls = &self.tcx.optimized_mir(def).local_decls;
        let in_range = self.entry_params(pred).is_some_and(|params| {
            params.len() == fact.args.len()
                && fact.args.iter().zip(params).all(|(value, param)| {
                    param
                        .is_some_and(|local| rust_value(self.tcx, value, decls[local].ty).is_some())
                })
        });
        let name = self.tcx.def_path_str(def.to_def_id());
        (!in_range).then(|| {
            Reason::encoding(
                format!("an argument of `{name}` outside the range of its type"),
                Some(signature_span(self.tcx, def)),
            )
        })
    }

    fn has_written_contract(&self, def: DefId) -> bool {
        self.input.contract_annotations.contains_key(&def)
    }

    /// What fails in a run in which the goal is false, by what it was made to check: a panic, an
    /// `ensures` at the return of its function and a `requires` at a call are failures. The error
    /// says why nothing need fail.
    fn failing(&self, goal: chc::ClauseId) -> Result<Failing, Reason> {
        let clause = &self.input.system.clauses[goal];
        let provenance = Provenance::of(&clause.debug_info);
        let span = provenance.span(self.tcx);
        let no_failure = |what: String| Err(Reason::encoding(what, span));
        let other = || no_failure("a check that is no panic and no contract's".to_owned());
        let (Some(def), Some(bb), None) = (provenance.def, provenance.bb, provenance.stmt) else {
            return other();
        };
        let body = self.tcx.optimized_mir(def);
        match provenance.checks {
            Some(Checks::Assert) => Ok(Failing::Panic),
            Some(Checks::Return) if self.has_written_contract(def.to_def_id()) => {
                Ok(Failing::Contract)
            }
            Some(Checks::Argument) => {
                let terminator = body
                    .basic_blocks
                    .get(bb)
                    .map(|data| &data.terminator().kind);
                let Some(mir::TerminatorKind::Call { func, .. }) = terminator else {
                    return other();
                };
                let Some((callee, _)) = func.const_fn_def() else {
                    return no_failure("the precondition of a function value".to_owned());
                };
                if self.only_panics_after(body, bb) {
                    return Ok(Failing::Panic);
                }
                match callee.as_local().filter(|c| self.is_plain_fn(*c)) {
                    Some(_) if self.has_written_contract(callee) => Ok(Failing::Contract),
                    _ => {
                        let callee = self.tcx.def_path_str(callee);
                        no_failure(format!("the precondition Thrust gives `{callee}`"))
                    }
                }
            }
            Some(Checks::Jump(target)) => match self.invariant(body, def, target) {
                Some(reason) => Err(reason),
                None => other(),
            },
            Some(Checks::Return | Checks::CallResult | Checks::Range | Checks::ProofAssert)
            | None => other(),
        }
    }

    /// Whether the call ending `bb` panics, or makes the message of a panic that follows on the
    /// only path.
    fn only_panics_after(&self, body: &mir::Body<'tcx>, mut bb: BasicBlock) -> bool {
        let core_fmt = self.tcx.lang_items().format_arguments();
        for _ in 0..body.basic_blocks.len() {
            let terminator = body.basic_blocks[bb].terminator();
            let mir::TerminatorKind::Call { func, target, .. } = &terminator.kind else {
                return false;
            };
            let Some((callee, _)) = func.const_fn_def() else {
                return false;
            };
            if is_panic(self.tcx, callee) || self.in_panicking(callee) {
                return true;
            }
            let makes_message = core_fmt.is_some_and(|args| {
                let output = self.tcx.fn_sig(callee).skip_binder().output().skip_binder();
                output.ty_adt_def().is_some_and(|adt| adt.did() == args)
            });
            match target {
                Some(target) if makes_message => bb = *target,
                _ => return false,
            }
        }
        false
    }

    /// Whether `callee` is in `core::panicking`, whose functions all panic (`assert_failed` of
    /// `assert_eq!` is no language item).
    fn in_panicking(&self, callee: DefId) -> bool {
        let panicking = self.tcx.lang_items().panic_fn().map(|f| self.tcx.parent(f));
        self.tcx
            .opt_parent(callee)
            .is_some_and(|m| Some(m) == panicking)
    }

    /// The written invariant of the loop at `header`, which may say too little. The spans leave out
    /// a formula `true`.
    fn invariant(
        &self,
        body: &mir::Body<'tcx>,
        def: LocalDefId,
        header: BasicBlock,
    ) -> Option<Reason> {
        let spans = self.input.invariant_annotations.get(&(def, header))?;
        let loop_span = body.basic_blocks[header].terminator().source_info.span;
        let written = spans.first().copied().unwrap_or(loop_span);
        Some(Reason::annotation("a loop invariant", Some(written)))
    }

    /// Whether `clause` rests on the unknown `owner` has, whose facts the refutation derives. What
    /// an annotation gives in its place may bound the program's values only from above.
    fn has_unknown_of(&self, clause: &chc::Clause, owner: Owner) -> bool {
        clause.body.atoms.iter().any(|atom| match atom.pred {
            chc::Pred::Var(pred) => {
                let info = self.names.preds.get(&pred);
                info.is_some_and(|info| info.owner == owner)
            }
            _ => false,
        })
    }

    /// Whether `def` is a function whose body is analyzed as it is written: not a closure, a
    /// method of a trait, a generic function, a proof or a block made a function.
    fn is_plain_fn(&self, def: LocalDefId) -> bool {
        let tcx = self.tcx;
        let def_id = def.to_def_id();
        let of_trait = tcx.opt_associated_item(def_id).is_some_and(|item| {
            let container = item.container_id(tcx);
            tcx.is_trait(container) || tcx.impl_trait_ref(container).is_some()
        });
        tcx.def_kind(def_id).is_fn_like()
            && !tcx.is_closure_like(def_id)
            && !of_trait
            && !tcx.generics_of(def_id).requires_monomorphization(tcx)
            && !analyze::selection::is_extracted_block(tcx, def_id)
            && !analyze::lemma::is_proof(tcx, def_id)
            && self.input.body_checks.get(&def) == Some(&BodyCheck::Checked)
    }

    /// What `clause` rests on that is no step of the program, by the MIR it was made at: the
    /// code of its block up to it, and that of the blocks whose state the block inherits.
    fn reasons_of(&self, clause: &chc::Clause) -> Vec<Reason> {
        let provenance = Provenance::of(&clause.debug_info);
        let span = provenance.span(self.tcx);
        let mut reasons = Vec::new();
        if let Some(symbol) = uninterpreted(clause) {
            reasons.push(Reason::encoding(symbol, span));
        }
        let Some(def) = provenance.def else {
            // `main` is entered.
            if !clause.body.atoms.is_empty() || !clause.body.formula.is_top() {
                reasons.push(Reason::encoding("a constraint of no function", span));
            }
            return reasons;
        };
        if !self.is_plain_fn(def) {
            let name = self.tcx.def_path_str(def.to_def_id());
            let what =
                format!("`{name}`, a generic function, a proof, a closure or a trait's method");
            reasons.push(Reason::encoding(what, Some(signature_span(self.tcx, def))));
            return reasons;
        }
        let body = self.tcx.optimized_mir(def);
        let signature = mir::RETURN_PLACE..=mir::Local::from_usize(body.arg_count);
        for (local, decl) in body.local_decls.iter_enumerated() {
            if signature.contains(&local) && !is_exact_ty(decl.ty) {
                reasons.push(self.of_ty(decl.ty, decl.source_info.span));
            }
        }
        let Some(bb) = provenance.bb else {
            if !at_function_entry(clause) {
                reasons.push(Reason::encoding("a relation of two contracts", span));
            }
            return reasons;
        };
        if bb.index() >= body.basic_blocks.len() {
            reasons.push(Reason::encoding("code the analysis rewrites", span));
            return reasons;
        }
        let data = &body.basic_blocks[bb];
        let made_at = provenance
            .stmt
            .map_or(data.statements.len(), |stmt| stmt + 1);
        self.of_statements(
            body,
            &data.statements[..made_at.min(data.statements.len())],
            &mut reasons,
        );
        if provenance.stmt.is_none() {
            self.of_terminator(clause, body, (def, bb), provenance.checks, &mut reasons);
        }
        for bb in blocks_back(body, bb).skip(1) {
            let data = &body.basic_blocks[bb];
            self.of_statements(body, &data.statements, &mut reasons);
            self.of_terminator(clause, body, (def, bb), None, &mut reasons);
        }
        let bb = blocks_back(body, bb).last().unwrap_or(bb);
        if let Some(reason) = self.invariant(body, def, bb) {
            reasons.push(reason);
        } else if bb != mir::START_BLOCK && !self.has_unknown_of(clause, Owner::Block { def, bb }) {
            reasons.push(Reason::encoding("a state no unknown stands for", span));
        }
        reasons
    }

    fn of_ty(&self, ty: mir_ty::Ty<'tcx>, span: Span) -> Reason {
        Reason::encoding(
            format!("how a value of type `{ty}` is modelled"),
            Some(span),
        )
    }

    fn of_statements(
        &self,
        body: &mir::Body<'tcx>,
        statements: &[mir::Statement<'tcx>],
        reasons: &mut Vec<Reason>,
    ) {
        for statement in statements {
            let span = statement.source_info.span;
            let assigned = match &statement.kind {
                mir::StatementKind::Assign(assign) => assign,
                mir::StatementKind::Nop
                | mir::StatementKind::StorageLive(_)
                | mir::StatementKind::StorageDead(_) => continue,
                _ => {
                    reasons.push(Reason::encoding(
                        "how this statement is modelled",
                        Some(span),
                    ));
                    continue;
                }
            };
            if let Some(what) = approximated(&assigned.1, body, self.tcx) {
                reasons.push(Reason::encoding(what, Some(span)));
            }
            let mut inexact = InexactTypes::of(body);
            inexact.visit_statement(statement, mir::Location::START);
            reasons.extend(inexact.found.into_iter().map(|ty| self.of_ty(ty, span)));
        }
    }

    fn of_terminator(
        &self,
        clause: &chc::Clause,
        body: &mir::Body<'tcx>,
        block: (LocalDefId, BasicBlock),
        checks: Option<Checks>,
        reasons: &mut Vec<Reason>,
    ) {
        let terminator = body.basic_blocks[block.1].terminator();
        let span = terminator.source_info.span;
        let mut inexact = InexactTypes::of(body);
        match &terminator.kind {
            mir::TerminatorKind::Goto { .. } | mir::TerminatorKind::Return => {}
            mir::TerminatorKind::SwitchInt { discr, .. } => {
                inexact.visit_operand(discr, mir::Location::START);
            }
            // The values of a failed check's message are not in the constraints.
            mir::TerminatorKind::Assert { cond, .. } => {
                inexact.visit_operand(cond, mir::Location::START);
            }
            mir::TerminatorKind::Drop { place, .. } => {
                inexact.visit_local(
                    place.local,
                    mir::visit::PlaceContext::MutatingUse(mir::visit::MutatingUseContext::Drop),
                    mir::Location::START,
                );
            }
            mir::TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } => {
                let Some((callee, _)) = func.const_fn_def() else {
                    reasons.push(Reason::encoding("a call of a function value", Some(span)));
                    return;
                };
                let panics = is_panic(self.tcx, callee) || self.in_panicking(callee);
                if checks == Some(Checks::Argument) && panics {
                    return;
                }
                // Only the check of the arguments comes before there is a result.
                if checks != Some(Checks::Argument) {
                    reasons.extend(self.of_result(clause, callee, block, span));
                    inexact.visit_local(
                        destination.local,
                        mir::visit::PlaceContext::MutatingUse(mir::visit::MutatingUseContext::Call),
                        mir::Location::START,
                    );
                }
                for arg in args {
                    inexact.visit_operand(&arg.node, mir::Location::START);
                }
            }
            _ => reasons.push(Reason::encoding("how this code is modelled", Some(span))),
        }
        reasons.extend(inexact.found.into_iter().map(|ty| self.of_ty(ty, span)));
    }

    /// Why the result of a call of `callee` is not one its body gives: a contract stands for it.
    fn of_result(
        &self,
        clause: &chc::Clause,
        callee: DefId,
        call: (LocalDefId, BasicBlock),
        span: Span,
    ) -> Option<Reason> {
        let name = self.tcx.def_path_str(callee);
        let local = callee
            .as_local()
            .filter(|def| !analyze::is_injected_std(self.tcx, *def));
        let Some(def) = local else {
            return Some(Reason::encoding(
                format!("the specification of `{name}`"),
                Some(span),
            ));
        };
        if let Some(contract) = self.input.contract_annotations.get(&callee) {
            let ensures = contract.ensures.first().copied();
            let what = format!("the contract of `{name}`");
            return Some(Reason::annotation(
                what,
                ensures.or(Some(signature_span(self.tcx, def))),
            ));
        }
        if let Some(BodyCheck::Trusted(_)) = self.input.body_checks.get(&def) {
            let what = format!("the contract of `{name}`, which is trusted");
            return Some(Reason::annotation(
                what,
                Some(signature_span(self.tcx, def)),
            ));
        }
        if !self.is_plain_fn(def) {
            let what = format!("how a call of `{name}` is modelled");
            return Some(Reason::encoding(what, Some(span)));
        }
        let output = self.tcx.optimized_mir(def).return_ty();
        if !is_derived_whole(output) {
            let what = format!("how the result of `{name}` is modelled");
            return Some(Reason::encoding(what, Some(span)));
        }
        (!self.derives_result(clause, def, call)).then(|| {
            let what = format!("the contract of `{name}`");
            Reason::annotation(what, Some(signature_span(self.tcx, def)))
        })
    }

    /// Whether the refutation derives the result of `call`, to `callee`, that `clause` rests on:
    /// from the contract inferred for `callee`, or as the unknown made at the call, whose own
    /// clause is held to the former.
    fn derives_result(
        &self,
        clause: &chc::Clause,
        callee: LocalDefId,
        call: (LocalDefId, BasicBlock),
    ) -> bool {
        let made_at_call = |pred: &chc::Pred| match *pred {
            chc::Pred::Var(p) => self.names.made_by_code_of(p, call.0, call.1),
            _ => false,
        };
        let inferred = Owner::Contract {
            def: callee,
            ret: true,
        };
        self.has_unknown_of(clause, inferred)
            || (!made_at_call(&clause.head.pred)
                && clause
                    .body
                    .atoms
                    .iter()
                    .any(|atom| made_at_call(&atom.pred)))
    }
}

/// `bb` and the blocks before it whose state it inherits, back to one with a state of its own.
fn blocks_back<'a, 'tcx>(
    body: &'a mir::Body<'tcx>,
    bb: BasicBlock,
) -> impl Iterator<Item = BasicBlock> + use<'a, 'tcx> {
    std::iter::successors(Some(bb), |bb| {
        let inherits = !needs_own_precondition(body, *bb);
        inherits.then(|| body.basic_blocks.predecessors()[*bb][0])
    })
}

/// Whether one unknown stands for all a call's result of type `ty` is known by: of a result with
/// refinements inside its type, one may be derived and another written.
fn is_derived_whole(ty: mir_ty::Ty<'_>) -> bool {
    ty.is_scalar() || ty.is_unit() || ty.is_never()
}

/// Whether `clause` states what a function is entered with, made at no code of its body.
fn at_function_entry(clause: &chc::Clause) -> bool {
    Provenance::of(&clause.debug_info).bb.is_none()
        && matches!(
            clause.debug_info.get("span"),
            Some("def" | "refine_fn_def" | "crate")
        )
}

/// Whether the constraints hold the values of `ty` as they are, with nothing assumed of them but
/// what every value has: scalars, and tuples of and shared references to such.
fn is_exact_ty(ty: mir_ty::Ty<'_>) -> bool {
    match ty.kind() {
        mir_ty::TyKind::Bool
        | mir_ty::TyKind::Char
        | mir_ty::TyKind::Int(_)
        | mir_ty::TyKind::Uint(_)
        | mir_ty::TyKind::Never => true,
        mir_ty::TyKind::Tuple(tys) => tys.iter().all(is_exact_ty),
        mir_ty::TyKind::Ref(_, ty, mir::Mutability::Not) => is_exact_ty(*ty),
        _ => false,
    }
}

/// The types of the locals and constants of some code whose values are not exact.
struct InexactTypes<'a, 'tcx> {
    body: &'a mir::Body<'tcx>,
    found: Vec<mir_ty::Ty<'tcx>>,
}

impl<'a, 'tcx> InexactTypes<'a, 'tcx> {
    fn of(body: &'a mir::Body<'tcx>) -> Self {
        InexactTypes {
            body,
            found: Vec::new(),
        }
    }

    fn read(&mut self, ty: mir_ty::Ty<'tcx>) {
        if !is_exact_ty(ty) && !self.found.contains(&ty) {
            self.found.push(ty);
        }
    }
}

impl<'tcx> mir::visit::Visitor<'tcx> for InexactTypes<'_, 'tcx> {
    fn visit_local(&mut self, local: mir::Local, _: mir::visit::PlaceContext, _: mir::Location) {
        self.read(self.body.local_decls[local].ty);
    }

    fn visit_const_operand(&mut self, constant: &mir::ConstOperand<'tcx>, _: mir::Location) {
        self.read(constant.const_.ty());
    }
}

/// What the constraints say of the value of `rvalue`, when it is not the value a run computes.
fn approximated<'tcx>(
    rvalue: &mir::Rvalue<'tcx>,
    body: &mir::Body<'tcx>,
    tcx: TyCtxt<'tcx>,
) -> Option<&'static str> {
    use mir::{BinOp, CastKind, Rvalue, UnOp};
    const UNBOUNDED: &str = "arithmetic without overflow checks, on unbounded integers";
    match rvalue {
        Rvalue::Use(_)
        | Rvalue::CopyForDeref(_)
        | Rvalue::Ref(_, mir::BorrowKind::Shared, _)
        | Rvalue::Cast(CastKind::IntToInt, _, _) => None,
        Rvalue::Aggregate(kind, _) if matches!(**kind, mir::AggregateKind::Tuple) => None,
        Rvalue::UnaryOp(UnOp::Not, operand) if operand.ty(body, tcx).is_bool() => None,
        Rvalue::UnaryOp(UnOp::Neg, _) => Some(UNBOUNDED),
        Rvalue::BinaryOp(op, operands) => match op {
            BinOp::AddWithOverflow
            | BinOp::SubWithOverflow
            | BinOp::MulWithOverflow
            | BinOp::Div
            | BinOp::Rem
            | BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge => None,
            BinOp::BitAnd | BinOp::BitOr if operands.0.ty(body, tcx).is_bool() => None,
            BinOp::Add | BinOp::Sub | BinOp::Mul => Some(UNBOUNDED),
            _ => Some("how this operation is modelled"),
        },
        _ => Some("how this expression is modelled"),
    }
}

/// A symbol of `clause` whose meaning the solver may choose, or that this module does not read.
fn uninterpreted(clause: &chc::Clause) -> Option<&'static str> {
    struct Uninterpreted(Option<&'static str>);
    impl<'a> Visit<'a, chc::TermVarIdx> for Uninterpreted {
        fn visit_formula(&mut self, formula: &'a chc::Formula) {
            if let chc::Formula::Exists(..) | chc::Formula::Forall(..) = formula {
                self.0 = Some("a quantified formula");
            }
            walk_formula_ref(self, formula);
        }

        fn visit_atom(&mut self, atom: &'a chc::Atom) {
            if !matches!(atom.pred, chc::Pred::Known(_) | chc::Pred::Var(_)) {
                self.0 = Some("a predicate defined in the specification");
            }
            walk_atom_ref(self, atom);
        }

        fn visit_term(&mut self, term: &'a chc::Term) {
            match term {
                chc::Term::Null
                | chc::Term::Var(_)
                | chc::Term::Bool(_)
                | chc::Term::Int(_)
                | chc::Term::Box(_)
                | chc::Term::BoxCurrent(_)
                | chc::Term::Tuple(_)
                | chc::Term::TupleProj(..) => {}
                chc::Term::App(function, args) if is_interpreted(function, args) => {}
                _ => self.0 = Some("a term of the specification or of a library type's model"),
            }
            walk_term_ref(self, term);
        }
    }
    let mut found = Uninterpreted(None);
    found.visit_atom(&clause.head);
    for atom in &clause.body.atoms {
        found.visit_atom(atom);
    }
    found.visit_formula(&clause.body.formula);
    found.0
}

/// Whether `function` has one value at `args`; a division by zero has any.
fn is_interpreted(function: &Function, args: &[chc::Term]) -> bool {
    match *function {
        Function::ADD
        | Function::SUB
        | Function::MUL
        | Function::NEG
        | Function::EQ
        | Function::GE
        | Function::GT
        | Function::LE
        | Function::LT
        | Function::AND
        | Function::OR
        | Function::NOT
        | Function::ITE => true,
        Function::MOD | Function::EUCLIDEAN_DIV => {
            matches!(args.get(1), Some(chc::Term::Int(n)) if *n != BigInt::from(0))
        }
        _ => false,
    }
}

/// `value` as a Rust expression of type `ty`, when it is a value of the type: an integer in its
/// range, a `&mut` at the value it is given with. The report reads the clauses without `Box`, so a
/// shared reference is its content.
fn rust_value<'tcx>(tcx: TyCtxt<'tcx>, value: &Term, ty: mir_ty::Ty<'tcx>) -> Option<String> {
    match (ty.kind(), value) {
        (mir_ty::TyKind::Bool, Term::Bool(b)) => Some(b.to_string()),
        (mir_ty::TyKind::Int(_) | mir_ty::TyKind::Uint(_), value) => {
            let n = integer(value)?;
            let bits = ty.primitive_size(tcx).bits();
            let (min, end) = match ty.is_signed() {
                true => (
                    -(BigInt::from(1) << (bits - 1)),
                    BigInt::from(1) << (bits - 1),
                ),
                false => (BigInt::from(0), BigInt::from(1) << bits),
            };
            (min <= n && n < end).then(|| format!("{n}_{ty}"))
        }
        (mir_ty::TyKind::Char, value) => {
            let c = char::from_u32(u32::try_from(integer(value)?).ok()?)?;
            Some(format!("{c:?}"))
        }
        (mir_ty::TyKind::Tuple(tys), _) if tys.is_empty() => Some("()".to_owned()),
        (mir_ty::TyKind::Tuple(tys), Term::Tuple(values)) if tys.len() == values.len() => {
            let fields = tys.iter().zip(values);
            let fields: Vec<String> = fields
                .map(|(ty, value)| rust_value(tcx, value, ty))
                .collect::<Option<_>>()?;
            Some(format!("({},)", fields.join(", ")))
        }
        (mir_ty::TyKind::Ref(_, ty, mir::Mutability::Not), value) => {
            Some(format!("&{}", rust_value(tcx, value, *ty)?))
        }
        (mir_ty::TyKind::Ref(_, ty, mir::Mutability::Mut), Term::Mut(current, _)) => {
            Some(format!("&mut {}", rust_value(tcx, current, *ty)?))
        }
        _ => None,
    }
}

fn integer(value: &Term) -> Option<BigInt> {
    match value {
        Term::Int(n) => Some(n.clone()),
        _ => None,
    }
}

/// A Rust expression of type `ty`.
fn some_value(ty: mir_ty::Ty<'_>) -> Option<String> {
    match ty.kind() {
        mir_ty::TyKind::Bool => Some("false".to_owned()),
        mir_ty::TyKind::Int(_) | mir_ty::TyKind::Uint(_) => Some(format!("0_{ty}")),
        mir_ty::TyKind::Tuple(tys) if tys.is_empty() => Some("()".to_owned()),
        _ => None,
    }
}
