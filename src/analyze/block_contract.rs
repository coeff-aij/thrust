//! The block of `block_contract!`, which runs in place and is verified as a call of the function
//! it is copied into.
//!
//! The macro expands the block to `if verifying() { call of the copy } else { the block }`:
//! `verifying()` returns `false` when the program runs and has the trusted contract
//! `ensures(result)`, so the block runs in place and the analysis reads the call, as any call of
//! a function with a contract. The copy is the block's text in a function nested at the block,
//! so a name in it means what it means in place, and a use of a variable of the host that is not
//! a parameter is rustc's error E0434.
//!
//! One difference is left for this module: a `return` (also from a `?`) in the block leaves the
//! host in place but only the copy in the call, so the host's code after the block would be read
//! for a path that does not reach it. A `break` or `continue` out of the block names a loop the
//! copy does not have and does not compile there.

use std::collections::HashSet;

use rustc_middle::mir::visit::{PlaceContext, Visitor};
use rustc_middle::mir::{
    BasicBlock, BasicBlockData, Body, Local, Location, TerminatorKind, VarDebugInfoContents,
};
use rustc_middle::ty::TyCtxt;

use crate::analyze;

/// The name of the local that holds the value of the block run in place.
const RESULT_NAME: &str = "__block_contract_result";

/// What to write instead of an exit that leaves the block.
const LEAVE_HINT: &str =
    ". To exit the function, return a `Result` as the block's value and apply \
     `?` after the block";

/// Reports each `block_contract!` block of the body of `def_id` that can return from the host.
/// The body is read as borrowck reads it (`mir_promoted`).
pub fn check_blocks_stay_in_host(tcx: TyCtxt<'_>, def_id: rustc_hir::def_id::LocalDefId) {
    let Some(verifying) = verifying_def_id(tcx) else {
        return;
    };
    let (promoted, _) = tcx.mir_promoted(def_id);
    let body = promoted.borrow();
    let results = result_locals(&body);
    for bb in body.basic_blocks.indices() {
        let Some((in_place, call, span)) = branches_at(&body, bb, verifying) else {
            continue;
        };
        if leaves_before_result(&body, in_place, call, &results) {
            tcx.dcx().span_err(
                span,
                format!(
                    "a path of a `block_contract!` block returns from the function the block is \
                     written in{LEAVE_HINT}"
                ),
            );
        }
    }
}

/// The locals of the blocks' values (`__block_contract_result`, which the macro declares after
/// the body in the branch that runs the block in place).
fn result_locals(body: &Body<'_>) -> HashSet<Local> {
    body.var_debug_info
        .iter()
        .filter(|vdi| vdi.name.as_str() == RESULT_NAME)
        .filter_map(|vdi| match vdi.value {
            VarDebugInfoContents::Place(place) => place.as_local(),
            VarDebugInfoContents::Const(_) => None,
        })
        .collect()
}

/// Whether the branch from `in_place` enters the code the branch from `call` reaches (the code
/// after the block, and the host's return) other than from a block that holds the block's value:
/// a `return` or `?` in the block, which leaves the host from inside it. Unwinding paths are not
/// exits.
fn leaves_before_result(
    body: &Body<'_>,
    in_place: BasicBlock,
    call: BasicBlock,
    results: &HashSet<Local>,
) -> bool {
    let after_call = reachable(body, call);
    let mut seen = HashSet::new();
    let mut stack = vec![in_place];
    while let Some(bb) = stack.pop() {
        if !seen.insert(bb) {
            continue;
        }
        let data = &body.basic_blocks[bb];
        if data.is_cleanup {
            continue;
        }
        // an unwind edge is not an exit, and joins the call's unwinding
        let successors: Vec<BasicBlock> = data
            .terminator()
            .successors()
            .filter(|succ| !body.basic_blocks[*succ].is_cleanup)
            .collect();
        let joins = successors.iter().any(|succ| after_call.contains(succ));
        if joins && !uses_any(data, results) {
            return true;
        }
        stack.extend(
            successors
                .into_iter()
                .filter(|succ| !after_call.contains(succ)),
        );
    }
    false
}

/// Whether a statement of `data` reads or writes one of `locals` (its storage markers do not
/// count: a `return` from inside the block ends the local's storage too).
fn uses_any(data: &BasicBlockData<'_>, locals: &HashSet<Local>) -> bool {
    struct Finder<'a> {
        locals: &'a HashSet<Local>,
        found: bool,
    }
    impl<'tcx> Visitor<'tcx> for Finder<'_> {
        fn visit_local(&mut self, local: Local, context: PlaceContext, _: Location) {
            let is_use = !matches!(context, PlaceContext::NonUse(_));
            self.found |= is_use && self.locals.contains(&local);
        }
    }
    let mut finder = Finder {
        locals,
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

/// `thrust_models::verifying`, the function the expansion of a block branches on.
fn verifying_def_id(tcx: TyCtxt<'_>) -> Option<rustc_span::def_id::DefId> {
    tcx.hir_crate_items(())
        .definitions()
        .map(|def_id| def_id.to_def_id())
        .find(|def_id| {
            analyze::annot::has_thrust_attr(
                tcx,
                *def_id,
                &analyze::annot::block_contract_verifying_path(),
            )
        })
}

/// For a block `bb` that calls `verifying`: the first block of the branch that runs the block in
/// place, the first of the branch that calls its copy, and the call's span.
fn branches_at(
    body: &Body<'_>,
    bb: BasicBlock,
    verifying: rustc_span::def_id::DefId,
) -> Option<(BasicBlock, BasicBlock, rustc_span::Span)> {
    let TerminatorKind::Call {
        func,
        destination,
        target: Some(target),
        fn_span,
        ..
    } = &body.basic_blocks[bb].terminator().kind
    else {
        return None;
    };
    if func.const_fn_def().map(|(def_id, _)| def_id) != Some(verifying) {
        return None;
    }
    let TerminatorKind::SwitchInt { discr, targets } =
        &body.basic_blocks[*target].terminator().kind
    else {
        return None;
    };
    if discr.place() != Some(*destination) {
        return None;
    }
    // `if c { then } else { otherwise }` switches on `c`, `0` to the else branch
    Some((targets.target_for_value(0), targets.otherwise(), *fn_span))
}

/// The blocks `from` reaches.
fn reachable(body: &Body<'_>, from: BasicBlock) -> HashSet<BasicBlock> {
    let mut seen = HashSet::new();
    let mut stack = vec![from];
    while let Some(bb) = stack.pop() {
        if seen.insert(bb) {
            stack.extend(body.basic_blocks[bb].terminator().successors());
        }
    }
    seen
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
