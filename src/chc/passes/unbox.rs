//! An optimization that removes `Box` sorts and terms from a CHC system.

use super::*;

/// Removes `Box` sorts and `Box`/`BoxCurrent` terms.
struct Unbox;

impl<V> VisitMut<V> for Unbox {
    fn visit_term(&mut self, term: &mut Term<V>) {
        match term {
            Term::Box(t) | Term::BoxCurrent(t) => {
                let inner = std::mem::replace(&mut **t, Term::Null);
                *term = inner;
                self.visit_term(term);
                return;
            }
            Term::ForallFn(pred, _) => unbox_forall_pred(pred),
            Term::Null
            | Term::ForallDefault(_)
            | Term::Var(_)
            | Term::Bool(_)
            | Term::Int(_)
            | Term::String(_)
            | Term::Mut(..)
            | Term::MutCurrent(_)
            | Term::MutFinal(_)
            | Term::App(..)
            | Term::ArrayEmpty(..)
            | Term::SeqEmpty(_)
            | Term::Tuple(_)
            | Term::TupleProj(..)
            | Term::DatatypeCtor(..)
            | Term::DatatypeDiscr(..)
            | Term::DatatypeSelector(..)
            | Term::UserDefinedFn(..)
            | Term::IntToBitVec { .. }
            | Term::UserQuantifiedVar(..)
            | Term::ArrayLambda(..) => {}
        }
        walk_term(self, term);
    }

    fn visit_atom(&mut self, atom: &mut Atom<V>) {
        unbox_pred(&mut atom.pred);
        walk_atom(self, atom);
    }

    fn visit_sort(&mut self, sort: &mut Sort) {
        unbox_sort_in_place(sort);
    }
}

fn unbox_term<V>(mut term: Term<V>) -> Term<V> {
    Unbox.visit_term(&mut term);
    term
}

fn unbox_forall_pred(pred: &mut ForallPred) {
    let sorts = pred.type_parameters.iter_mut().chain(&mut pred.params);
    for sort in sorts.chain([&mut pred.result]) {
        unbox_sort_in_place(sort);
    }
}

fn unbox_pred(pred: &mut Pred) {
    match pred {
        Pred::Known(_) | Pred::Var(_) | Pred::UserDefined(_) | Pred::Tester(_) => {}
        Pred::Matcher(MatcherPred { datatype_args, .. }) => {
            for sort in datatype_args {
                unbox_sort_in_place(sort);
            }
        }
        Pred::ForallPred(pred) => unbox_forall_pred(pred),
    }
}

pub fn unbox_sort(sort: Sort) -> Sort {
    match sort {
        Sort::Box(inner) => unbox_sort(*inner),
        sort @ (Sort::Null
        | Sort::Int
        | Sort::BitVec { .. }
        | Sort::Bool
        | Sort::String
        | Sort::Mut(_)
        | Sort::Seq(_)
        | Sort::Tuple(_)
        | Sort::Array(..)
        | Sort::Datatype(_)
        | Sort::Forall(_)) => sort.map_children(unbox_sort),
    }
}

fn unbox_sort_in_place(sort: &mut Sort) {
    *sort = unbox_sort(std::mem::replace(sort, Sort::Null));
}

pub fn unbox_formula<V>(mut formula: Formula<V>) -> Formula<V> {
    Unbox.visit_formula(&mut formula);
    formula
}

fn unbox_clause(mut clause: Clause) -> Clause {
    walk_clause(&mut Unbox, &mut clause);
    clause
}

fn unbox_pred_var_def(pred_var_def: PredVarDef) -> PredVarDef {
    let PredVarDef { sig, debug_info } = pred_var_def;
    let sig = sig.into_iter().map(unbox_sort).collect();
    PredVarDef { sig, debug_info }
}

fn unbox_datatype_selector(selector: DatatypeSelector) -> DatatypeSelector {
    let DatatypeSelector { symbol, sort } = selector;
    let sort = unbox_sort(sort);
    DatatypeSelector { symbol, sort }
}

fn unbox_datatype_ctor(ctor: DatatypeCtor) -> DatatypeCtor {
    let DatatypeCtor {
        symbol,
        selectors,
        discriminant,
    } = ctor;
    let selectors = selectors.into_iter().map(unbox_datatype_selector).collect();
    DatatypeCtor {
        symbol,
        selectors,
        discriminant,
    }
}

fn unbox_datatype(datatype: Datatype) -> Datatype {
    let Datatype {
        symbol,
        params,
        ctors,
    } = datatype;
    let ctors = ctors.into_iter().map(unbox_datatype_ctor).collect();
    Datatype {
        symbol,
        params,
        ctors,
    }
}

fn unbox_user_defined_pred_def(user_defined_pred_def: UserDefinedPredDef) -> UserDefinedPredDef {
    let UserDefinedPredDef {
        symbol,
        sig,
        body,
        sort_subst,
        dependencies,
        decreases,
        result_facts,
    } = user_defined_pred_def;
    let sig = sig
        .into_iter()
        .map(|(name, sort)| (name, unbox_sort(sort)))
        .collect();
    let sort_subst = sort_subst
        .into_iter()
        .map(|(idx, sort)| (idx, unbox_sort(sort)))
        .collect();
    let body = match body {
        UserDefinedPredBody::Raw(s) => UserDefinedPredBody::Raw(s),
        UserDefinedPredBody::Derived => UserDefinedPredBody::Derived,
        UserDefinedPredBody::Formula(formula) => {
            UserDefinedPredBody::Formula(unbox_formula(formula))
        }
        UserDefinedPredBody::Term(sort, term) => {
            UserDefinedPredBody::Term(unbox_sort(sort), unbox_term(term))
        }
    };
    UserDefinedPredDef {
        symbol,
        sig,
        body,
        sort_subst,
        dependencies,
        decreases: decreases.map(unbox_term),
        result_facts: result_facts.map(unbox_formula),
    }
}

fn unbox_forall_pred_var_def(mut pred: ForallPred) -> ForallPred {
    unbox_forall_pred(&mut pred);
    pred
}

/// Remove all `Box` sorts and `Box`/`BoxCurrent` terms from the system.
///
/// The box values in Thrust represent an owned pointer, but are logically equivalent to the inner type.
/// This pass removes them to reduce the complexity of the CHCs sent to the solver.
/// This function traverses a [`System`] and removes all `Box` related constructs.
pub fn unbox(system: System) -> System {
    let System {
        raw_commands,
        datatypes,
        user_defined_pred_defs,
        clauses,
        pred_vars,
        forall_sorts,
        num_forall_sort_idx,
        type_params_reverse,
        forall_pred_vars,
        type_ranges,
        laws,
        candidate_atoms,
        user_quantified_var_count,
        self_defined_pred_vars,
        user_quantified_var_names,
        opaque_preds,
        defined_copies,
    } = system;
    let datatypes = datatypes.into_iter().map(unbox_datatype).collect();
    let clauses = clauses.into_iter().map(unbox_clause).collect();
    let pred_vars = pred_vars.into_iter().map(unbox_pred_var_def).collect();
    let user_defined_pred_defs = user_defined_pred_defs
        .into_iter()
        .map(unbox_user_defined_pred_def)
        .collect();
    let forall_pred_vars = forall_pred_vars
        .into_iter()
        .map(unbox_forall_pred_var_def)
        .collect();
    let type_ranges = type_ranges
        .into_iter()
        .map(unbox_forall_pred_var_def)
        .collect();
    let laws = laws
        .into_iter()
        .map(|(pred, laws)| {
            let laws = laws.into_iter().map(unbox_formula).collect();
            (unbox_forall_pred_var_def(pred), laws)
        })
        .collect();
    let candidate_atoms = candidate_atoms
        .into_iter()
        .map(|CandidateAtoms { pred, atoms }| CandidateAtoms {
            pred,
            atoms: atoms.into_iter().map(unbox_formula).collect(),
        })
        .collect();
    System {
        raw_commands,
        datatypes,
        user_defined_pred_defs,
        clauses,
        pred_vars,
        forall_sorts,
        num_forall_sort_idx,
        type_params_reverse,
        forall_pred_vars,
        type_ranges,
        laws,
        candidate_atoms,
        user_quantified_var_count,
        self_defined_pred_vars,
        user_quantified_var_names,
        opaque_preds,
        defined_copies,
    }
}
