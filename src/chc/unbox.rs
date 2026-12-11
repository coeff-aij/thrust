//! An optimization that removes `Box` sorts and terms from a CHC system.

use super::*;

fn unbox_term<V>(term: Term<V>) -> Term<V> {
    let mut term = match term {
        Term::Box(t) | Term::BoxCurrent(t) => return unbox_term(*t),
        Term::ForallFn(pred, args) => Term::ForallFn(unbox_forall_pred_var_def(pred), args),
        term @ (Term::Null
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
        | Term::ArrayLambda(..)) => term,
    };
    for sort in term.sorts_mut() {
        unbox_sort_in_place(sort);
    }
    term.map_subterms(unbox_term)
}

fn unbox_matcher_pred(pred: MatcherPred) -> Pred {
    let MatcherPred {
        datatype_symbol,
        datatype_args,
    } = pred;
    let datatype_args = datatype_args.into_iter().map(unbox_sort).collect();
    Pred::Matcher(MatcherPred {
        datatype_symbol,
        datatype_args,
    })
}

fn unbox_pred(pred: Pred) -> Pred {
    match pred {
        Pred::Known(pred) => Pred::Known(pred),
        Pred::Var(pred) => Pred::Var(pred),
        Pred::Matcher(pred) => unbox_matcher_pred(pred),
        Pred::UserDefined(pred) => Pred::UserDefined(pred),
        Pred::ForallPred(pred) => Pred::ForallPred(unbox_forall_pred_var_def(pred)),
        Pred::Tester(ctor) => Pred::Tester(ctor),
    }
}

fn unbox_atom<V>(atom: Atom<V>) -> Atom<V> {
    let Atom { guard, pred, args } = atom;
    let guard = guard.map(|fo| Box::new(unbox_formula(*fo)));
    let pred = unbox_pred(pred);
    let args = args.into_iter().map(unbox_term).collect();
    Atom { guard, pred, args }
}

pub fn unbox_sort(sort: Sort) -> Sort {
    match sort {
        Sort::Box(inner) => unbox_sort(*inner),
        sort @ (Sort::Null
        | Sort::Int
        | Sort::BitVec { .. }
        | Sort::Bool
        | Sort::String
        | Sort::Param(_)
        | Sort::Mut(_)
        | Sort::Seq(_)
        | Sort::Tuple(_)
        | Sort::Array(..)
        | Sort::Datatype(_)
        | Sort::Forall(_)) => sort.map_children(unbox_sort),
    }
}

pub fn unbox_formula<V>(mut formula: Formula<V>) -> Formula<V> {
    for sort in formula.sorts_mut() {
        unbox_sort_in_place(sort);
    }
    match formula.map_subformulas_or_atom(unbox_formula) {
        Ok(formula) => formula,
        Err(atom) => Formula::Atom(unbox_atom(*atom)),
    }
}

fn unbox_sort_in_place(sort: &mut Sort) {
    *sort = unbox_sort(std::mem::replace(sort, Sort::Null));
}

fn unbox_body(body: Body) -> Body {
    let Body { atoms, formula } = body;
    let atoms = atoms.into_iter().map(unbox_atom).collect();
    let formula = unbox_formula(formula);
    Body { atoms, formula }
}

fn unbox_clause(clause: Clause) -> Clause {
    let Clause {
        vars,
        head,
        body,
        debug_info,
        origin,
    } = clause;
    let vars = vars.into_iter().map(unbox_sort).collect();
    let head = unbox_atom(head);
    let body = unbox_body(body);
    Clause {
        vars,
        head,
        body,
        debug_info,
        origin,
    }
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

fn unbox_forall_pred_var_def(pred: ForallPred) -> ForallPred {
    let type_parameters = pred.type_parameters.into_iter().map(unbox_sort).collect();
    let params = pred.params.into_iter().map(unbox_sort).collect();
    ForallPred {
        inner: pred.inner,
        type_arguments: pred.type_arguments,
        type_parameters,
        params,
        result: unbox_sort(pred.result),
    }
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
        laws,
        candidate_atoms,
        user_quantified_var_count,
        self_defined_pred_vars,
        user_quantified_var_names,
        opaque_preds,
        defined_copies,
        type_invariants,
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
        laws,
        candidate_atoms,
        user_quantified_var_count,
        self_defined_pred_vars,
        user_quantified_var_names,
        opaque_preds,
        defined_copies,
        type_invariants,
    }
}
