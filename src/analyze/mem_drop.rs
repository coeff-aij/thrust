//! Reads `drop(x)` as the end of the scope of a variable that holds `x`.
//!
//! `mem::drop` has an empty body, so all a call does is drop its parameter. It gets no contract:
//! which destructors run and which `&mut`s end depends on the type of `x`.

use rustc_middle::mir::{self, Body, Operand, Rvalue, StatementKind, TerminatorKind};
use rustc_middle::ty::TyCtxt;

/// Replaces each `_d = mem::drop(x)` by `_x = x; _d = (); drop(_x)`.
pub fn replace_calls<'tcx>(tcx: TyCtxt<'tcx>, body: &mut Body<'tcx>) {
    for block in body.basic_blocks.indices() {
        let terminator = body.basic_blocks[block].terminator();
        let source_info = terminator.source_info;
        let TerminatorKind::Call {
            func,
            args,
            destination,
            target: Some(target),
            unwind,
            ..
        } = &terminator.kind
        else {
            continue;
        };
        let Some((callee, _)) = func.const_fn_def() else {
            continue;
        };
        if !tcx.is_diagnostic_item(rustc_span::sym::mem_drop, callee) {
            continue;
        }
        let dropped = args[0].node.clone();
        let ty = dropped.ty(&body.local_decls, tcx);
        let (destination, target, unwind) = (*destination, *target, *unwind);
        let local = body
            .local_decls
            .push(mir::LocalDecl::new(ty, source_info.span));
        let unit = Operand::Constant(Box::new(mir::ConstOperand {
            span: source_info.span,
            user_ty: None,
            const_: mir::Const::zero_sized(tcx.types.unit),
        }));
        let assign = |place: mir::Place<'tcx>, operand| {
            let assign = Box::new((place, Rvalue::Use(operand)));
            mir::Statement::new(source_info, StatementKind::Assign(assign))
        };
        let data = &mut body.basic_blocks.as_mut()[block];
        data.statements.push(assign(local.into(), dropped));
        data.statements.push(assign(destination, unit));
        data.terminator_mut().kind = TerminatorKind::Drop {
            place: local.into(),
            target,
            unwind,
            replace: false,
            drop: None,
            async_fut: None,
        };
    }
}
