//! The block of `block_contract!`, which runs in place and is verified as a call of the function
//! it is copied into.
//!
//! The macro expands the block to `if verifying() { call of the copy } else { the block }`:
//! `verifying()` returns `false` when the program runs and has the trusted contract
//! `ensures(result)`, so the block runs in place and the analysis reads the call, as any call of
//! a function with a contract, and not the block, which that contract rules out
//! (`local_def::Analyzer::reachable_blocks`). The copy is the block's text in a function nested at the block,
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
use crate::analyze::selection;

/// The prefix of the name of the local that holds the value of the block run in place, which the
/// macro ends with the number of the block's copy (`__block_contract_<n>`).
const RESULT_PREFIX: &str = "__block_contract_result_";

/// The prefix of the names of the functions blocks are copied into (the macro's `fresh_name`).
const COPY_PREFIX: &str = "__block_contract_";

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
    for bb in body.basic_blocks.indices() {
        let Some((in_place, call, span)) = branches_at(&body, bb, verifying) else {
            continue;
        };
        // a `verifying()` the macro did not write is not a block's
        let Some(number) = copy_number(tcx, &body, call) else {
            continue;
        };
        let Some(result) = local_named(&body, &format!("{RESULT_PREFIX}{number}")) else {
            continue;
        };
        if leaves_before_result(&body, bb, in_place, call, result) {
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

/// The number `n` of the copy `__block_contract_<n>` the branch from `call` calls. The branch
/// checks the parameters' types and calls the copy; the walk stops at the call, so it does not
/// reach the call of another block.
fn copy_number(tcx: TyCtxt<'_>, body: &Body<'_>, call: BasicBlock) -> Option<String> {
    let mut seen = HashSet::new();
    let mut stack = vec![call];
    while let Some(bb) = stack.pop() {
        if !seen.insert(bb) || body.basic_blocks[bb].is_cleanup {
            continue;
        }
        let terminator = body.basic_blocks[bb].terminator();
        let callee = match &terminator.kind {
            TerminatorKind::Call { func, .. } => func.const_fn_def().map(|(def_id, _)| def_id),
            _ => None,
        };
        if let Some(copy) = callee.filter(|def_id| selection::is_extracted_block(tcx, *def_id)) {
            let name = tcx.item_name(copy);
            return name.as_str().strip_prefix(COPY_PREFIX).map(str::to_owned);
        }
        stack.extend(terminator.successors());
    }
    None
}

/// The local the debug info names `name`.
fn local_named(body: &Body<'_>, name: &str) -> Option<Local> {
    body.var_debug_info
        .iter()
        .filter(|vdi| vdi.name.as_str() == name)
        .find_map(|vdi| match vdi.value {
            VarDebugInfoContents::Place(place) => place.as_local(),
            VarDebugInfoContents::Const(_) => None,
        })
}

/// Whether the branch from `in_place` leaves the block other than through `result`, the local of
/// its value: it reaches a return of the host, the code the branch from `call` reaches (the code
/// after the block), or the block `verifying` that branches again. That is a `return` or `?` in
/// the block. The code after the call is the code it reaches without passing `verifying`, so that
/// a block in a loop does not count itself. Unwinding paths are not exits.
fn leaves_before_result(
    body: &Body<'_>,
    verifying: BasicBlock,
    in_place: BasicBlock,
    call: BasicBlock,
    result: Local,
) -> bool {
    let after_call = reachable_avoiding(body, call, verifying);
    let mut seen = HashSet::new();
    let mut stack = vec![in_place];
    while let Some(bb) = stack.pop() {
        if !seen.insert(bb) {
            continue;
        }
        let data = &body.basic_blocks[bb];
        if uses(data, result) {
            continue;
        }
        if matches!(data.terminator().kind, TerminatorKind::Return) {
            return true;
        }
        // an unwind edge is not an exit, and joins the call's unwinding
        for succ in data.terminator().successors() {
            if body.basic_blocks[succ].is_cleanup {
                continue;
            }
            if succ == verifying || after_call.contains(&succ) {
                return true;
            }
            stack.push(succ);
        }
    }
    false
}

/// Whether a statement of `data` reads or writes `local` (its storage markers do not count: a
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
