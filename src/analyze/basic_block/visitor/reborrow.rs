use rustc_index::IndexVec;
use rustc_middle::mir::{self, Local};
use rustc_middle::ty::{self as mir_ty, TyCtxt};

use crate::analyze::ReplacePlacesVisitor;

pub struct ReborrowVisitor<'a, 'tcx, 'ctx> {
    tcx: TyCtxt<'tcx>,
    analyzer: &'a mut crate::analyze::basic_block::Analyzer<'tcx, 'ctx>,
}

impl<'tcx> ReborrowVisitor<'_, 'tcx, '_> {
    fn insert_borrow(&mut self, place: mir::Place<'tcx>, inner_ty: mir_ty::Ty<'tcx>) -> Local {
        let r = mir_ty::Region::new_from_kind(self.tcx, mir_ty::RegionKind::ReErased);
        let ty = mir_ty::Ty::new_mut_ref(self.tcx, r, inner_ty);
        let decl = mir::LocalDecl::new(ty, Default::default()).immutable();
        let new_local = self.analyzer.local_decls.push(decl);
        let new_local_ty = self.analyzer.borrow_place_(place, inner_ty);
        self.analyzer.bind_local(new_local, new_local_ty);
        tracing::info!(old_place = ?place, ?new_local, "implicitly borrowed");
        new_local
    }

    fn insert_reborrow(&mut self, place: mir::Place<'tcx>, inner_ty: mir_ty::Ty<'tcx>) -> Local {
        let r = mir_ty::Region::new_from_kind(self.tcx, mir_ty::RegionKind::ReErased);
        let ty = mir_ty::Ty::new_mut_ref(self.tcx, r, inner_ty);
        let decl = mir::LocalDecl::new(ty, Default::default()).immutable();
        let new_local = self.analyzer.local_decls.push(decl);
        let new_local_ty = self.analyzer.borrow_place_(place, inner_ty);
        self.analyzer.bind_local(new_local, new_local_ty);
        tracing::info!(old_place = ?place, ?new_local, "implicitly reborrowed");
        new_local
    }
}

impl<'a, 'tcx, 'ctx> mir::visit::MutVisitor<'tcx> for ReborrowVisitor<'a, 'tcx, 'ctx> {
    fn tcx(&self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn visit_assign(
        &mut self,
        place: &mut mir::Place<'tcx>,
        rvalue: &mut mir::Rvalue<'tcx>,
        location: mir::Location,
    ) {
        if !self.analyzer.is_defined(place.local) {
            self.super_assign(place, rvalue, location);
            return;
        }

        if place.projection.is_empty() && self.analyzer.is_mut_local(place.local) {
            let ty = self.analyzer.local_decls[place.local].ty;
            let new_local = self.insert_borrow(place.local.into(), ty);
            let new_place = self.tcx.mk_place_deref(new_local.into());
            ReplacePlacesVisitor::with_replacement(self.tcx, place.local.into(), new_place)
                .visit_rvalue(rvalue, location);
            *place = new_place;
            self.super_assign(place, rvalue, location);
            return;
        }

        let assigns_through_deref = place.projection.last() == Some(&mir::PlaceElem::Deref);
        let inner_place = if assigns_through_deref {
            // *m = *m + 1 => m1 = &mut m; *m1 = *m + 1
            let mut projection = place.projection.as_ref().to_vec();
            projection.pop();
            mir::Place {
                local: place.local,
                projection: self.tcx.mk_place_elems(&projection),
            }
        } else {
            // s.0 = s.0 + 1 => m1 = &mut s.0; *m1 = *m1 + 1
            *place
        };

        let ty = inner_place.ty(&self.analyzer.local_decls, self.tcx).ty;
        let (new_local, new_place) = match ty.kind() {
            mir_ty::TyKind::Ref(_, inner_ty, m) if assigns_through_deref && m.is_mut() => {
                let new_local = self.insert_reborrow(*place, *inner_ty);
                (new_local, new_local.into())
            }
            mir_ty::TyKind::Adt(adt, args) if assigns_through_deref && adt.is_box() => {
                let inner_ty = args.type_at(0);
                let new_local = self.insert_borrow(*place, inner_ty);
                (new_local, new_local.into())
            }
            _ => {
                let new_local = self.insert_borrow(*place, ty);
                (new_local, self.tcx.mk_place_deref(new_local.into()))
            }
        };

        ReplacePlacesVisitor::with_replacement(self.tcx, inner_place, new_place)
            .visit_rvalue(rvalue, location);
        *place = self.tcx.mk_place_deref(new_local.into());
        self.super_assign(place, rvalue, location);
    }

    fn visit_rvalue(&mut self, rvalue: &mut mir::Rvalue<'tcx>, location: mir::Location) {
        // `PtrMetadata` only reads the length out of the reference it is applied to, so its
        // operand needs no reborrow. `analyze_assignment` takes the shared borrow it needs.
        if let mir::Rvalue::UnaryOp(mir::UnOp::PtrMetadata, _) = rvalue {
            return;
        }

        self.super_rvalue(rvalue, location);
    }

    // TODO: is it always true that the operand is not referred again in rvalue
    fn visit_operand(&mut self, operand: &mut mir::Operand<'tcx>, location: mir::Location) {
        if let Some((referent, inner_ty)) =
            reborrowed_referent(self.tcx, &self.analyzer.local_decls, operand)
        {
            let new_local = self.insert_reborrow(referent, inner_ty);
            *operand = mir::Operand::Move(new_local.into());
        }

        self.super_operand(operand, location);
    }
}

/// The referent of `operand`, with its type, when `operand` is a `&mut` that is read as a reborrow.
pub fn reborrowed_referent<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_decls: &IndexVec<Local, mir::LocalDecl<'tcx>>,
    operand: &mir::Operand<'tcx>,
) -> Option<(mir::Place<'tcx>, mir_ty::Ty<'tcx>)> {
    let place = operand.place()?;
    let mir_ty::TyKind::Ref(_, inner_ty, mir_ty::Mutability::Mut) =
        place.ty(local_decls, tcx).ty.kind()
    else {
        return None;
    };
    (!is_moved_out_of_sequence(operand)).then(|| (tcx.mk_place_deref(place), *inner_ty))
}

/// Whether `operand` moves a value out of a slice or an array by a slice pattern
/// (`let [a, b] = [&mut x, &mut y]`). A moved `&mut` is reborrowed so that the place it leaves
/// holds the reborrow's prophecy, which resolves the referent where the place is dropped. The
/// drop of a sequence an element was moved out of resolves nothing of it (`moved_out_parts`), and
/// the borrow checker forbids any other use of a partially moved sequence, so the element is read
/// off the sequence instead: the moved `&mut` keeps its own final value, which its own drop
/// resolves.
fn is_moved_out_of_sequence(operand: &mir::Operand<'_>) -> bool {
    let mir::Operand::Move(place) = operand else {
        return false;
    };
    place
        .projection
        .iter()
        .any(crate::analyze::basic_block::is_slice_pattern_elem)
}

impl<'a, 'tcx, 'ctx> ReborrowVisitor<'a, 'tcx, 'ctx> {
    pub fn new(analyzer: &'a mut crate::analyze::basic_block::Analyzer<'tcx, 'ctx>) -> Self {
        let tcx = analyzer.tcx;
        Self { analyzer, tcx }
    }

    pub fn visit_statement(&mut self, stmt: &mut mir::Statement<'tcx>) {
        // dummy location
        mir::visit::MutVisitor::visit_statement(self, stmt, mir::Location::START);
    }

    pub fn visit_terminator(&mut self, term: &mut mir::Terminator<'tcx>) {
        // dummy location
        mir::visit::MutVisitor::visit_terminator(self, term, mir::Location::START);
    }
}
