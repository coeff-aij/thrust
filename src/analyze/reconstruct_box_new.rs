//! Puts a call of `Box::new` where rustc builds a box in place, as `vec![a, b]` does.
//!
//! The macro expands to `<[_]>::into_vec(#[rustc_box] Box::new([a, b]))`, which is lowered without
//! a call of `Box::new`:
//!
//! ```text
//! _size = SizeOf([T; 2]);
//! _align = AlignOf([T; 2]);
//! _raw = exchange_malloc(move _size, move _align) -> bb1;
//! bb1: _box = ShallowInitBox(move _raw, [T; 2]);
//!      ..                                          // evaluates a and b
//!      (*_box) = [move _a, move _b];
//! ```
//!
//! The first four statements go, and the last becomes `_box = Box::new([move _a, move _b])`. What
//! comes between does not read the box.

use rustc_middle::mir::{
    self, BasicBlock, Body, Local, Operand, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty::TyCtxt;
use rustc_span::source_map::Spanned;

pub fn reconstruct<'tcx>(tcx: TyCtxt<'tcx>, body: &mut Body<'tcx>) {
    while let Some((boxed, raw)) = remove_box_without_contents(body) {
        remove_allocation(tcx, body, raw);
        call_box_new(tcx, body, boxed);
    }
}

/// Removes the first `_box = ShallowInitBox(move _raw, T)` and returns `_box` and `_raw`.
fn remove_box_without_contents(body: &mut Body<'_>) -> Option<(Local, Local)> {
    for data in body.basic_blocks.as_mut() {
        for statement in &mut data.statements {
            let Some((boxed, Rvalue::ShallowInitBox(raw, _))) = statement.kind.as_assign() else {
                continue;
            };
            let locals = (boxed.as_local().unwrap(), raw.place()?.as_local().unwrap());
            statement.kind = StatementKind::Nop;
            return Some(locals);
        }
    }
    None
}

/// Removes the call of `exchange_malloc` that gives `raw`, with the size and the alignment.
fn remove_allocation<'tcx>(tcx: TyCtxt<'tcx>, body: &mut Body<'tcx>, raw: Local) {
    for data in body.basic_blocks.as_mut() {
        let terminator = data.terminator_mut();
        let TerminatorKind::Call {
            func,
            args,
            destination,
            target: Some(target),
            ..
        } = &terminator.kind
        else {
            continue;
        };
        if destination.as_local() != Some(raw) {
            continue;
        }
        let callee = func.const_fn_def().map(|(def_id, _)| def_id);
        assert_eq!(callee, tcx.lang_items().exchange_malloc_fn());
        let layout: Vec<_> = args.iter().filter_map(|arg| arg.node.place()).collect();
        terminator.kind = TerminatorKind::Goto { target: *target };
        for statement in &mut data.statements {
            let defined = statement.kind.as_assign().map(|(place, _)| *place);
            if defined.is_some_and(|place| layout.contains(&place)) {
                statement.kind = StatementKind::Nop;
            }
        }
        return;
    }
    unreachable!("no allocation for {raw:?}");
}

/// Replaces `(*boxed) = value` by `boxed = Box::new(value)`. There is no such assignment where an
/// element diverges.
fn call_box_new<'tcx>(tcx: TyCtxt<'tcx>, body: &mut Body<'tcx>, boxed: Local) {
    let contents = tcx.mk_place_deref(boxed.into());
    let assignments: Vec<mir::Location> = body
        .basic_blocks
        .iter_enumerated()
        .flat_map(|(block, data)| {
            let assigns = move |(index, statement): (usize, &mir::Statement<'tcx>)| {
                let (place, _) = statement.kind.as_assign()?;
                (*place == contents).then_some(mir::Location {
                    block,
                    statement_index: index,
                })
            };
            data.statements.iter().enumerate().filter_map(assigns)
        })
        .collect();
    let [location] = assignments[..] else {
        if assignments.is_empty() {
            return;
        }
        let span = body.local_decls[boxed].source_info.span;
        tcx.dcx().span_fatal(
            span,
            "thrust: a box built in place is supported in `vec![..]` only",
        );
    };

    let target = split_after(body, location);
    let data = &mut body.basic_blocks.as_mut()[location.block];
    let mir::Statement {
        source_info,
        kind: StatementKind::Assign(assign),
        ..
    } = data.statements.pop().unwrap()
    else {
        unreachable!()
    };
    let span = source_info.span;
    let ty = assign.1.ty(&body.local_decls, tcx);
    let value = body.local_decls.push(mir::LocalDecl::new(ty, span));
    let data = &mut body.basic_blocks.as_mut()[location.block];
    data.statements.push(mir::Statement::new(
        source_info,
        StatementKind::Assign(Box::new((value.into(), assign.1))),
    ));
    let box_new = tcx
        .get_diagnostic_item(rustc_span::sym::box_new)
        .expect("`Box::new` is a diagnostic item");
    data.terminator = Some(mir::Terminator {
        source_info,
        kind: TerminatorKind::Call {
            func: Operand::function_handle(tcx, box_new, [ty.into()], span),
            args: Box::new([Spanned {
                node: Operand::Move(value.into()),
                span,
            }]),
            destination: boxed.into(),
            target: Some(target),
            unwind: mir::UnwindAction::Continue,
            call_source: mir::CallSource::Misc,
            fn_span: span,
        },
    });
}

/// Moves what follows the statement at `location` into a block of its own, which it returns. The
/// block of `location` is left without a terminator.
fn split_after(body: &mut Body<'_>, location: mir::Location) -> BasicBlock {
    let blocks = body.basic_blocks.as_mut();
    let data = &mut blocks[location.block];
    let is_cleanup = data.is_cleanup;
    let rest = data.statements.split_off(location.statement_index + 1);
    let terminator = data.terminator.take();
    let mut after = mir::BasicBlockData::new(terminator, is_cleanup);
    after.statements = rest;
    blocks.push(after)
}
