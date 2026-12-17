//! The block of `block_contract!`, which runs in place and is verified as a call of the function
//! it is copied into.
//!
//! The macro expands the block to
//! `let b = __block_contract_branch(); if b { call of the copy } else { the block; let _ = b; }`.
//! The marker returns `false` when the program runs, so the block runs in place. It has no
//! contract: its meaning is a rule of the analysis, as a specification closure's is in Prusti.
//! The analysis reads a call of it that a `thrust_macros` expansion wrote, with the switch on its
//! result, as a jump to the branch that calls the copy ([`take_copy_branches`]), so it reads the
//! call, as any call of a function with a contract, and never the block in place. Any other use of
//! the marker is an error. The copy is the block's text in a function nested at the block, so a
//! name in it means what it means in place, and a use of a variable of the host that is not a
//! parameter is rustc's error E0434.
//!
//! Two differences are left for this module. A `return` (also from a `?`) in the block leaves the
//! host in place but only the copy in the call, so the host's code after the block would be read
//! for a path that does not reach it ([`check_blocks_stay_in_host`]). A `&mut` parameter is passed
//! reborrowed, so a new reference the body gives it would stay in the copy
//! ([`check_mut_ref_parameters`]). A `break` or `continue` out of the block names a loop the copy
//! does not have and does not compile there.

use std::collections::HashSet;
use std::sync::{LazyLock, Mutex};

use rustc_middle::mir::visit::{MutatingUseContext, PlaceContext, Visitor};
use rustc_middle::mir::{
    self, BasicBlock, BasicBlockData, Body, Local, Location, Place, TerminatorKind,
};
use rustc_middle::ty::TyCtxt;
use rustc_span::def_id::{DefId, LocalDefId};

use crate::analyze;

/// What to write instead of an exit that leaves the block.
const LEAVE_HINT: &str =
    ". To exit the function, return a `Result` as the block's value and apply \
     `?` after the block";

/// Whether `span` was written by an expansion of a `thrust_macros` macro, not by the code its
/// call was given: a token a macro passes through keeps the syntax context it was written in.
fn written_by_thrust_macros(tcx: TyCtxt<'_>, span: rustc_span::Span) -> bool {
    span.ctxt()
        .outer_expn_data()
        .macro_def_id
        .is_some_and(|def_id| tcx.crate_name(def_id.krate).as_str() == "thrust_macros")
}

/// The blocks whose exits [`check_blocks_stay_in_host`] read, by the body and the span of the
/// marker call: the analysis takes the copy's branch of these only ([`take_copy_branches`]).
static CHECKED_BLOCKS: LazyLock<Mutex<HashSet<(LocalDefId, rustc_span::Span)>>> =
    LazyLock::new(Default::default);

/// The error for a use of the marker other than the expansion's.
pub(crate) const MARKER_USE_ERROR: &str =
    "`__block_contract_branch` is the branch of a `block_contract!` block, which Thrust reads as \
     true; only the expansion of `block_contract!` may use it";

/// Whether `def_id` is the marker `thrust_models::__block_contract_branch`.
pub(crate) fn is_branch_marker(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    def_id.is_local()
        && analyze::annot::has_thrust_attr(
            tcx,
            def_id,
            &analyze::annot::block_contract_branch_path(),
        )
}

/// A block's branch: the call of the marker at `marker`, which returns its result to `result` and
/// continues at `switch`, which switches on it to `copy_call`, the branch that calls the copy, and
/// `in_place`, the branch that runs the block in place.
struct Branch {
    marker: BasicBlock,
    result: Local,
    switch: BasicBlock,
    copy_call: BasicBlock,
    in_place: BasicBlock,
    span: rustc_span::Span,
}

/// The branch of the block whose marker call ends `bb`, if `bb` ends in a call of the marker that
/// a `thrust_macros` expansion wrote and its result is switched on right after the call.
fn branch_at(tcx: TyCtxt<'_>, body: &Body<'_>, bb: BasicBlock) -> Option<Branch> {
    let terminator = body.basic_blocks[bb].terminator();
    let TerminatorKind::Call {
        func,
        destination,
        target: Some(switch),
        ..
    } = &terminator.kind
    else {
        return None;
    };
    let (callee, _) = func.const_fn_def()?;
    let span = terminator.source_info.span;
    if !is_branch_marker(tcx, callee) || !written_by_thrust_macros(tcx, span) {
        return None;
    }
    let result = destination.as_local()?;
    let data = &body.basic_blocks[*switch];
    let TerminatorKind::SwitchInt { discr, targets } = &data.terminator().kind else {
        return None;
    };
    // `if b` switches on `b` or on a copy of it in a temporary
    let discr = discr.place()?.as_local()?;
    let switches_on_result = discr == result
        || data.statements.iter().any(|statement| {
            matches!(
                &statement.kind,
                mir::StatementKind::Assign(assign)
                    if assign.0.as_local() == Some(discr)
                        && matches!(
                            &assign.1,
                            mir::Rvalue::Use(mir::Operand::Copy(place) | mir::Operand::Move(place))
                                if place.as_local() == Some(result)
                        )
            )
        });
    let only_from_marker = body.basic_blocks.predecessors()[*switch].as_slice() == [bb];
    (switches_on_result && only_from_marker).then(|| Branch {
        marker: bb,
        result,
        switch: *switch,
        copy_call: targets.target_for_value(1),
        in_place: targets.target_for_value(0),
        span,
    })
}

/// Reads each `block_contract!` block of `body` as the call of its copy: the marker call becomes
/// `b = true` and the switch on `b` a jump to the branch that calls the copy, so the block run in
/// place is not reachable, is emptied ([`clear_unreachable`]) and gives no constraint. Reports
/// any other use of the marker: a call or a function pointer of it that the user wrote would make
/// Thrust skip code that runs.
///
/// A branch is taken only if the exit check read it in the body of `def_id`: the check reads the
/// body borrowck reads and this the body the analysis reads, so a branch only this one finds is
/// an error rather than a block whose exits nobody checked.
pub fn take_copy_branches<'tcx>(tcx: TyCtxt<'tcx>, def_id: LocalDefId, body: &mut Body<'tcx>) {
    let branches: Vec<Branch> = body
        .basic_blocks
        .indices()
        .filter_map(|bb| branch_at(tcx, body, bb))
        .collect();
    let taken: HashSet<BasicBlock> = branches.iter().map(|branch| branch.marker).collect();
    report_other_uses(tcx, body, &taken);
    if branches.is_empty() {
        return;
    }
    let unchecked: Vec<rustc_span::Span> = {
        let checked = CHECKED_BLOCKS.lock().unwrap();
        branches
            .iter()
            .map(|branch| branch.span)
            .filter(|span| !checked.contains(&(def_id, *span)))
            .collect()
    };
    for span in &unchecked {
        tcx.dcx().span_err(
            *span,
            "Thrust found this `block_contract!` block in the body it analyzes but not in the body \
             borrowck reads, where it checks the block's exits; this is a bug of Thrust",
        );
    }
    if !unchecked.is_empty() {
        tcx.dcx().abort_if_errors();
    }
    let true_ = mir::Operand::Constant(Box::new(mir::ConstOperand {
        span: rustc_span::DUMMY_SP,
        user_ty: None,
        const_: mir::Const::from_bool(tcx, true),
    }));
    let blocks = body.basic_blocks.as_mut();
    for branch in branches {
        let marker = &mut blocks[branch.marker];
        let source_info = marker.terminator().source_info;
        marker.statements.push(mir::Statement::new(
            source_info,
            mir::StatementKind::Assign(Box::new((
                Place::from(branch.result),
                mir::Rvalue::Use(true_.clone()),
            ))),
        ));
        marker.terminator_mut().kind = TerminatorKind::Goto {
            target: branch.switch,
        };
        blocks[branch.switch].terminator_mut().kind = TerminatorKind::Goto {
            target: branch.copy_call,
        };
    }
    clear_unreachable(body);
}

/// Empties each block of `body` that is no longer reachable, the blocks run in place, so that
/// the analyses that walk every block (the loops, the markers) do not see them: an empty block
/// ends in `Unreachable`. The blocks keep their indices.
fn clear_unreachable(body: &mut Body<'_>) {
    let reachable = mir::traversal::reachable_as_bitset(body);
    for (bb, data) in body.basic_blocks.as_mut().iter_enumerated_mut() {
        if !reachable.contains(bb) {
            data.statements.clear();
            data.terminator_mut().kind = TerminatorKind::Unreachable;
        }
    }
}

/// Reports each use of the marker in `body` other than the calls that end the blocks `taken`.
fn report_other_uses<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, taken: &HashSet<BasicBlock>) {
    struct Uses<'a, 'tcx> {
        tcx: TyCtxt<'tcx>,
        taken: &'a HashSet<BasicBlock>,
        terminator_index: Vec<usize>,
        found: Vec<rustc_span::Span>,
    }
    impl<'tcx> Visitor<'tcx> for Uses<'_, 'tcx> {
        fn visit_const_operand(&mut self, constant: &mir::ConstOperand<'tcx>, location: Location) {
            let is_marker = matches!(
                constant.const_.ty().kind(),
                rustc_middle::ty::TyKind::FnDef(def_id, _) if is_branch_marker(self.tcx, *def_id)
            );
            let at_taken_call = self.taken.contains(&location.block)
                && location.statement_index == self.terminator_index[location.block.index()];
            if is_marker && !at_taken_call {
                self.found.push(constant.span);
            }
        }
    }
    let mut uses = Uses {
        tcx,
        taken,
        terminator_index: body
            .basic_blocks
            .iter()
            .map(|data| data.statements.len())
            .collect(),
        found: Vec::new(),
    };
    uses.visit_body(body);
    if uses.found.is_empty() {
        return;
    }
    for span in uses.found {
        tcx.dcx().span_err(span, MARKER_USE_ERROR);
    }
    // the analysis would read the marker as a function it cannot type
    tcx.dcx().abort_if_errors();
}

/// Reports each `block_contract!` block that can return from the function it is written in, in
/// the body of `root` and of the closures in it, which borrowck reads with it: the body is read as
/// borrowck reads it (`mir_promoted`), which keeps the `let _ = b;` that ends the block in place.
pub fn check_blocks_stay_in_host(tcx: TyCtxt<'_>, root: rustc_hir::def_id::LocalDefId) {
    if tcx.is_typeck_child(root.to_def_id()) {
        return;
    }
    for def_id in tcx.nested_bodies_within(root).iter().chain([root]) {
        let (promoted, _) = tcx.mir_promoted(def_id);
        let body = promoted.borrow();
        for bb in body.basic_blocks.indices() {
            let Some(branch) = branch_at(tcx, &body, bb) else {
                continue;
            };
            // a `return` in a nested block leaves each block around it, at each level the same
            // span, which the diagnostics report once
            for exit in exits(&body, &branch) {
                tcx.dcx().span_err(
                    exit,
                    format!(
                        "a path of a `block_contract!` block returns from the function the block \
                         is written in{LEAVE_HINT}"
                    ),
                );
            }
            CHECKED_BLOCKS.lock().unwrap().insert((def_id, branch.span));
        }
    }
}

/// Where the branch that runs the block in place leaves it before its end, the `let _ = b;`
/// that mentions the marker's result: a path that reaches a return of the host, the code the
/// branch that calls the copy reaches (the code after the block), or the marker call again. That
/// is a `return` or `?` in the block, which writes the host's return place, which nothing else in
/// the block writes (the block's value is `r`): each such write, or the jumps out if none. The code
/// after the block is what the call reaches without passing the marker, so that a block in a loop
/// does not count itself. Unwinding paths are not exits.
fn exits(body: &Body<'_>, branch: &Branch) -> Vec<rustc_span::Span> {
    let after_call = reachable_avoiding(body, branch.copy_call, branch.marker);
    let mut seen = HashSet::new();
    let mut stack = vec![branch.in_place];
    let mut jumps_out = Vec::new();
    let mut returns = Vec::new();
    while let Some(bb) = stack.pop() {
        if !seen.insert(bb) {
            continue;
        }
        let data = &body.basic_blocks[bb];
        if uses(data, branch.result) {
            continue;
        }
        returns.extend(return_place_writes(data));
        if matches!(data.terminator().kind, TerminatorKind::Return) {
            jumps_out.push(data.terminator().source_info.span);
            continue;
        }
        // an unwind edge is not an exit, and joins the call's unwinding
        for succ in data.terminator().successors() {
            if body.basic_blocks[succ].is_cleanup {
                continue;
            }
            if succ == branch.marker || after_call.contains(&succ) {
                jumps_out.push(data.terminator().source_info.span);
                continue;
            }
            stack.push(succ);
        }
    }
    if jumps_out.is_empty() {
        return Vec::new();
    }
    let mut found = match returns.is_empty() {
        true => jumps_out,
        false => returns,
    };
    found.sort();
    found.dedup();
    found
}

/// The spans of the writes of the return place in `data`: `return e` writes `e`, `?` the
/// residual's conversion.
fn return_place_writes(data: &BasicBlockData<'_>) -> Vec<rustc_span::Span> {
    let mut writes: Vec<rustc_span::Span> = data
        .statements
        .iter()
        .filter(|statement| {
            matches!(&statement.kind, mir::StatementKind::Assign(assign)
                if assign.0.local == mir::RETURN_PLACE)
        })
        .map(|statement| statement.source_info.span)
        .collect();
    if let TerminatorKind::Call { destination, .. } = &data.terminator().kind {
        if destination.local == mir::RETURN_PLACE {
            writes.push(data.terminator().source_info.span);
        }
    }
    writes
}

/// Whether a statement of `data` reads or mentions `local` (its storage markers do not count: a
/// `return` from inside the block ends the local's storage too).
fn uses(data: &BasicBlockData<'_>, local: Local) -> bool {
    struct Finder {
        local: Local,
        found: bool,
    }
    impl<'tcx> Visitor<'tcx> for Finder {
        fn visit_local(&mut self, local: Local, context: PlaceContext, _: Location) {
            let is_use = !matches!(context, PlaceContext::NonUse(_));
            self.found |= is_use && self.local == local;
        }
    }
    let mut finder = Finder {
        local,
        found: false,
    };
    for (index, statement) in data.statements.iter().enumerate() {
        finder.visit_statement(
            statement,
            Location {
                block: BasicBlock::from_usize(0),
                statement_index: index,
            },
        );
    }
    finder.found
}

/// The blocks `from` reaches without passing `avoid`.
fn reachable_avoiding(body: &Body<'_>, from: BasicBlock, avoid: BasicBlock) -> HashSet<BasicBlock> {
    let mut seen = HashSet::new();
    let mut stack = vec![from];
    while let Some(bb) = stack.pop() {
        if bb != avoid && seen.insert(bb) {
            stack.extend(body.basic_blocks[bb].terminator().successors());
        }
    }
    seen
}

/// Reports each `&mut` parameter written `&mut` of the function `def_id` a block is copied into
/// that the body assigns or borrows mutably as a whole (`p = q`, `&mut p`, `mem::swap(&mut p, ..)`,
/// a closure that assigns `p`). The call passes the variable reborrowed (`&mut *p`) and does not
/// return the parameter, so a new reference the body gives it would stay in the copy, while in
/// place it is the host's variable after the block.
pub fn check_mut_ref_parameters(tcx: TyCtxt<'_>, def_id: rustc_hir::def_id::LocalDefId) {
    if !analyze::annot::has_thrust_attr(
        tcx,
        def_id.to_def_id(),
        &analyze::annot::extracted_block_path(),
    ) {
        return;
    }
    let Some(decl) = tcx.hir_node_by_def_id(def_id).fn_decl() else {
        return;
    };
    let (promoted, _) = tcx.mir_promoted(def_id);
    let body = promoted.borrow();
    // the parameters the macro passes reborrowed: those written `&mut T`
    let reborrowed: Vec<Local> = body
        .args_iter()
        .zip(decl.inputs)
        .filter(|(_, ty)| {
            matches!(
                ty.kind,
                rustc_hir::TyKind::Ref(
                    _,
                    rustc_hir::MutTy {
                        mutbl: rustc_hir::Mutability::Mut,
                        ..
                    }
                )
            )
        })
        .map(|(local, _)| local)
        .collect();
    if reborrowed.is_empty() {
        return;
    }
    struct Rebinds<'a> {
        params: &'a [Local],
        found: Vec<(Local, Location)>,
    }
    impl<'tcx> Visitor<'tcx> for Rebinds<'_> {
        fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, location: Location) {
            let rebinds = place.projection.is_empty()
                && self.params.contains(&place.local)
                && context.is_mutating_use()
                && !matches!(
                    context,
                    PlaceContext::MutatingUse(MutatingUseContext::Retag)
                );
            if rebinds {
                self.found.push((place.local, location));
            }
        }
    }
    let mut rebinds = Rebinds {
        params: &reborrowed,
        found: Vec::new(),
    };
    rebinds.visit_body(&body);
    for (local, location) in rebinds.found {
        let name = body
            .var_debug_info
            .iter()
            .find(|vdi| {
                matches!(vdi.value, mir::VarDebugInfoContents::Place(place)
                    if place.as_local() == Some(local))
            })
            .map(|vdi| vdi.name.to_string())
            .unwrap_or_default();
        tcx.dcx().span_err(
            body.source_info(location).span,
            format!(
                "the `&mut` parameter `{name}` of a `block_contract!` block is given a new \
                 reference: the block is called with the variable reborrowed, so the new \
                 reference would not be the variable after the block, as it is in place; write \
                 through it, or return the new reference as the block's value"
            ),
        );
    }
}

/// Reports each call, in the function `def_id` a block is copied into, of a trait method other
/// than `Fn::call`, `FnMut::call_mut` or `FnOnce::call_once` whose generic arguments name a type
/// parameter the block declares. Such a parameter stands for a closure, which has no method of its
/// own and implements `Fn*` (its bound) and otherwise only traits implemented for every type or
/// conditionally on `Clone`, `Copy` and the auto traits; the copy, which knows only the bound,
/// resolves a call of such another trait's method differently from the block in place (`f.clone()`
/// is `<&F as Clone>::clone` there).
pub fn check_closure_parameters(tcx: TyCtxt<'_>, def_id: rustc_hir::def_id::LocalDefId) {
    if !analyze::annot::has_thrust_attr(
        tcx,
        def_id.to_def_id(),
        &analyze::annot::extracted_block_path(),
    ) {
        return;
    }
    let has_const_param = tcx.generics_of(def_id).own_params.iter().any(|param| {
        matches!(
            param.kind,
            rustc_middle::ty::GenericParamDefKind::Const { .. }
        )
    });
    if has_const_param {
        let host = tcx.typeck_root_def_id(tcx.parent(def_id.to_def_id()));
        tcx.dcx().span_fatal(
            tcx.def_span(host),
            format!(
                "`block_contract!` in `{}` is not supported yet: the function has a const generic \
                 parameter, which the function the block is copied into would take as an \
                 implicit argument",
                tcx.def_path_str(host)
            ),
        );
    }
    let own = own_type_params(tcx, def_id.to_def_id());
    if own.is_empty() {
        return;
    }
    let fn_traits = [
        tcx.lang_items().fn_trait(),
        tcx.lang_items().fn_mut_trait(),
        tcx.lang_items().fn_once_trait(),
    ];
    let (promoted, _) = tcx.mir_promoted(def_id);
    let body = promoted.borrow();
    for data in body.basic_blocks.iter() {
        let TerminatorKind::Call { func, fn_span, .. } = &data.terminator().kind else {
            continue;
        };
        let Some((callee, args)) = func.const_fn_def() else {
            continue;
        };
        let Some(trait_def_id) = tcx.trait_of_assoc(callee) else {
            continue;
        };
        if fn_traits.contains(&Some(trait_def_id)) {
            continue;
        }
        let names_own = args.iter().any(|arg| {
            arg.walk().any(|inner| {
                inner.as_type().is_some_and(|ty| {
                    matches!(ty.kind(), rustc_middle::ty::TyKind::Param(param) if own.contains(&param.name))
                })
            })
        });
        if names_own {
            tcx.dcx().span_err(
                *fn_span,
                format!(
                    "the body of `block_contract!` calls `{}` on a closure parameter: a type \
                     parameter of a block is known only by its `Fn` bound, so a method of \
                     another trait may resolve otherwise than on the closure in place; call it \
                     outside the block",
                    tcx.def_path_str(callee)
                ),
            );
        }
    }
}

/// The type parameters the block declares, of the function it is copied into: those that are not
/// the host's, which the copy re-declares by their names (with `__ThrustSelf` for a trait's
/// `Self`).
fn own_type_params(
    tcx: TyCtxt<'_>,
    copy: rustc_span::def_id::DefId,
) -> Vec<rustc_span::symbol::Symbol> {
    let host = tcx.typeck_root_def_id(tcx.parent(copy));
    let mut host_names = Vec::new();
    let mut generics = Some(tcx.generics_of(host));
    while let Some(g) = generics {
        host_names.extend(g.own_params.iter().map(|param| param.name));
        generics = g.parent.map(|parent| tcx.generics_of(parent));
    }
    tcx.generics_of(copy)
        .own_params
        .iter()
        .filter(|param| {
            matches!(
                param.kind,
                rustc_middle::ty::GenericParamDefKind::Type { .. }
            )
        })
        .map(|param| param.name)
        .filter(|name| !host_names.contains(name) && name.as_str() != "__ThrustSelf")
        .collect()
}
