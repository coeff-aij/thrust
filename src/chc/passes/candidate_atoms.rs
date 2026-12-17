//! Candidate atoms for a loop head's predicate variable, instantiated from contracts.
//!
//! With `THRUST_CANDIDATE_ATOMS=1`, each conjunct of a contract that the loop's function or a
//! callee in the loop states is instantiated at the terms over the loop head's arguments, sort by
//! sort (liquid types' qualifier instantiation), and the instances are declared as candidates of
//! the head's predicate variable. They are hints for the solver's hypothesis space and are never
//! asserted, so they do not change the set of solutions.
//!
//! The analysis gives the loop heads and the contract conjuncts as data ([`LoopHead`]), as Flux
//! gives liquid-fixpoint its kvars and qualifiers, and this module makes the instances.

use std::collections::HashMap;

use super::*;

/// At most this many instances of one contract conjunct, and candidate atoms of one loop head.
const MAX_INSTANCES_PER_CONJUNCT: usize = 256;
const MAX_CANDIDATE_ATOMS: usize = 512;

/// What the analysis knows of a loop head that its candidate atoms are made from.
#[derive(Debug, Clone)]
pub struct LoopHead {
    /// The predicate variable of the head's precondition.
    pub pred: PredVarId,
    /// The facts of the head's precondition besides its predicate variable, over that
    /// variable's arguments by position; empty unless [`Options::wants_entry_facts`]
    /// (`THRUST_CANDIDATE_ATOMS=2`).
    pub entry_facts: Vec<Formula>,
    /// The conjuncts of the contracts that hold around the loop, in the order their instances
    /// are declared.
    pub contract_conjuncts: Vec<ContractConjunct>,
}

/// A conjunct of a contract over variables of its own: variable `i` has sort `var_sorts[i]`,
/// or an unknown sort (`None`), which gives the conjunct no instance.
#[derive(Debug, Clone)]
pub struct ContractConjunct {
    pub formula: Formula,
    pub var_sorts: Vec<Option<Sort>>,
}

impl ContractConjunct {
    /// `conjunct` over its own variables, numbered in the order they first occur, each with the
    /// sort `var_sort` gives it.
    pub fn new<V>(conjunct: Formula<V>, var_sort: impl Fn(&V) -> Option<Sort>) -> Self
    where
        V: Clone + Eq + Hash,
    {
        let mut index: HashMap<V, TermVarIdx> = HashMap::new();
        let mut var_sorts = Vec::new();
        for v in conjunct.fv() {
            if !index.contains_key(v) {
                index.insert(v.clone(), TermVarIdx::from_usize(var_sorts.len()));
                var_sorts.push(var_sort(v));
            }
        }
        let formula = conjunct.map_var(|v| index[&v]);
        ContractConjunct { formula, var_sorts }
    }
}

/// Declares the candidate atoms of each of `heads`: the prophecy equalities of the references
/// the head carries, its facts where the loop is entered, and the instances of its contract
/// conjuncts.
pub(super) fn add_loop_head_atoms(system: &mut System, heads: Vec<LoopHead>) {
    for head in heads {
        let terms = HeadTerms::new(&system.pred_vars[head.pred].sig);
        let mut atoms = terms.prophecy_atoms();
        atoms.extend(head.entry_facts);
        for conjunct in &head.contract_conjuncts {
            let var_sort = |v: &TermVarIdx| conjunct.var_sorts[v.index()].clone();
            atoms.extend(instances(
                &conjunct.formula,
                &var_sort,
                &terms,
                MAX_INSTANCES_PER_CONJUNCT,
            ));
        }
        atoms.truncate(MAX_CANDIDATE_ATOMS);
        system.push_candidate_atoms(head.pred, atoms);
    }
}

/// How deep the terms over a head argument go (`cur`, `final`, a tuple field; a box, which
/// the emitted system does not have, is not counted).
const TERM_DEPTH: usize = 3;

/// The terms over a predicate variable's arguments, each with its sort.
#[derive(Debug, Clone)]
struct HeadTerms {
    terms: Vec<(Term, Sort)>,
}

impl HeadTerms {
    fn new(sig: &[Sort]) -> Self {
        let mut terms = Vec::new();
        for (idx, sort) in sig.iter().enumerate() {
            push_projections(
                &mut terms,
                Term::var(TermVarIdx::from_usize(idx)),
                sort.clone(),
                TERM_DEPTH,
            );
        }
        HeadTerms { terms }
    }

    fn of_sort<'a>(&'a self, sort: &'a Sort) -> impl Iterator<Item = &'a Term> + 'a {
        self.terms
            .iter()
            .filter(move |(_, s)| s == sort)
            .map(|(t, _)| t)
    }

    /// The terms a contract variable of `sort` is instantiated at: the head terms of that sort,
    /// and for a reference, the reference built from head terms of its target sort, so that
    /// `*r` and `^r` of a callee's `&mut` parameter can land on a field of a head argument.
    fn fillers(&self, sort: &Sort) -> Vec<Term> {
        let mut fillers: Vec<Term> = self.of_sort(sort).cloned().collect();
        match sort {
            Sort::Mut(inner) => {
                let targets: Vec<Term> = self.of_sort(inner).cloned().collect();
                for current in &targets {
                    for final_ in &targets {
                        fillers.push(Term::mut_(current.clone(), final_.clone()));
                    }
                }
            }
            Sort::Box(inner) => {
                fillers.extend(self.fillers(inner).into_iter().map(Term::box_));
            }
            Sort::Null
            | Sort::Int
            | Sort::BitVec { .. }
            | Sort::Bool
            | Sort::String
            | Sort::Tuple(..)
            | Sort::Array(..)
            | Sort::Seq(..)
            | Sort::Datatype(..)
            | Sort::Forall(..) => {}
        }
        fillers
    }

    /// `^x = ^y` for every two head terms of the same `&mut` sort: the prophecy of a reference
    /// that the loop carries along with its entry value.
    fn prophecy_atoms(&self) -> Vec<Formula> {
        let mut atoms = Vec::new();
        for (i, (x, xs)) in self.terms.iter().enumerate() {
            if !matches!(xs, Sort::Mut(_)) {
                continue;
            }
            for (y, ys) in &self.terms[i + 1..] {
                if xs == ys {
                    let atom = x.clone().mut_final().equal_to(y.clone().mut_final());
                    atoms.push(Formula::Atom(atom));
                }
            }
        }
        atoms
    }
}

fn push_projections(terms: &mut Vec<(Term, Sort)>, term: Term, sort: Sort, depth: usize) {
    terms.push((term.clone(), sort.clone()));
    if let Sort::Box(inner) = sort {
        push_projections(terms, term.box_current(), *inner, depth);
        return;
    }
    if depth == 0 {
        return;
    }
    match sort {
        Sort::Mut(inner) => {
            push_projections(
                terms,
                term.clone().mut_current(),
                (*inner).clone(),
                depth - 1,
            );
            push_projections(terms, term.mut_final(), *inner, depth - 1);
        }
        Sort::Tuple(elems) => {
            for (i, elem) in elems.into_iter().enumerate() {
                push_projections(terms, term.clone().tuple_proj(i), elem, depth - 1);
            }
        }
        Sort::Null
        | Sort::Int
        | Sort::BitVec { .. }
        | Sort::Bool
        | Sort::String
        | Sort::Box(..)
        | Sort::Array(..)
        | Sort::Seq(..)
        | Sort::Datatype(..)
        | Sort::Forall(..) => {}
    }
}

/// A variable of a contract conjunct that an instance fixes: a free variable of the contract, or
/// a variable bound by the conjunct's outermost `exists`, skolemised at a head term.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Slot<V> {
    Free(V),
    Bound(UserQuantifiedVarId),
}

/// The instances of a contract conjunct at the head terms, at most `limit` of them.
///
/// Every free variable is replaced by a head term of its sort (`var_sort`; a variable with no
/// sort gives no instance). An outermost `exists` is kept as written and also opened: each
/// conjunct of its body is instantiated with the bound variables as further slots.
fn instances<V>(
    conjunct: &Formula<V>,
    var_sort: &dyn Fn(&V) -> Option<Sort>,
    head: &HeadTerms,
    limit: usize,
) -> Vec<Formula>
where
    V: Clone + Eq + Hash,
{
    let mut out = instances_with(conjunct, &[], var_sort, head, limit);
    if let Formula::Exists(vars, body) = conjunct {
        for inner in conjuncts(body) {
            out.extend(instances_with(&inner, vars, var_sort, head, limit));
        }
    }
    out
}

fn instances_with<V>(
    conjunct: &Formula<V>,
    bound: &[(UserQuantifiedVarId, Sort)],
    var_sort: &dyn Fn(&V) -> Option<Sort>,
    head: &HeadTerms,
    limit: usize,
) -> Vec<Formula>
where
    V: Clone + Eq + Hash,
{
    if conjunct
        .iter_atoms()
        .any(|a| matches!(a.pred, Pred::Var(_)))
    {
        return Vec::new();
    }
    let mut slots: Vec<(Slot<V>, Sort)> = Vec::new();
    for v in conjunct.fv() {
        let Some(sort) = var_sort(v) else {
            return Vec::new();
        };
        let slot = Slot::Free(v.clone());
        if !slots.iter().any(|(s, _)| *s == slot) {
            slots.push((slot, sort));
        }
    }
    for (var, sort) in bound {
        slots.push((Slot::Bound(*var), sort.clone()));
    }
    let fillers: Vec<Vec<Term>> = slots.iter().map(|(_, s)| head.fillers(s)).collect();
    if fillers.iter().any(Vec::is_empty) {
        return Vec::new();
    }

    let mut out = Vec::new();
    let mut choice = vec![0; slots.len()];
    loop {
        if out.len() >= limit {
            break;
        }
        if distinct(&slots, &fillers, &choice) {
            let assignment: HashMap<Slot<V>, Term> = slots
                .iter()
                .zip(&fillers)
                .zip(&choice)
                .map(|(((slot, _), fs), &i)| (slot.clone(), fs[i].clone()))
                .collect();
            let instance = substitute(conjunct, &assignment);
            if !is_trivial(&instance) {
                out.push(instance);
            }
        }
        if !advance(&mut choice, &fillers) {
            break;
        }
    }
    out
}

/// Whether `formula` holds whatever its variables are, by its shape: `true`, `t = t`,
/// `t <= t`, `t >= t`, or `A => A`. Such an instance comes from a reference whose current and
/// final values were given the same term.
fn is_trivial(formula: &Formula) -> bool {
    match formula {
        Formula::Atom(atom) => {
            let reflexive = [
                KnownPred::EQUAL,
                KnownPred::LESS_THAN_OR_EQUAL,
                KnownPred::GREATER_THAN_OR_EQUAL,
            ];
            atom.is_top()
                || (atom.guard.is_none()
                    && atom.args.len() == 2
                    && atom.args[0] == atom.args[1]
                    && reflexive.iter().any(|&p| atom.pred == Pred::Known(p)))
        }
        Formula::Implies(lhs, rhs) => lhs == rhs,
        f @ (Formula::Not(..)
        | Formula::And(..)
        | Formula::Or(..)
        | Formula::Exists(..)
        | Formula::Forall(..)) => f.is_top(),
    }
}

/// Whether no two slots of the same sort are given the same term.
fn distinct<V>(slots: &[(Slot<V>, Sort)], fillers: &[Vec<Term>], choice: &[usize]) -> bool {
    for i in 0..slots.len() {
        for j in i + 1..slots.len() {
            if slots[i].1 == slots[j].1 && fillers[i][choice[i]] == fillers[j][choice[j]] {
                return false;
            }
        }
    }
    true
}

fn advance(choice: &mut [usize], fillers: &[Vec<Term>]) -> bool {
    for (c, fs) in choice.iter_mut().zip(fillers) {
        *c += 1;
        if *c < fs.len() {
            return true;
        }
        *c = 0;
    }
    false
}

fn substitute<V>(conjunct: &Formula<V>, assignment: &HashMap<Slot<V>, Term>) -> Formula
where
    V: Clone + Eq + Hash,
{
    let formula = conjunct
        .clone()
        .subst_var(|v| assignment[&Slot::Free(v)].clone());
    let mut formula = map_formula_terms(formula, &mut |t| match t {
        Term::UserQuantifiedVar(sort, var) => assignment
            .get(&Slot::Bound(var))
            .cloned()
            .unwrap_or(Term::UserQuantifiedVar(sort, var)),
        t @ (Term::Null
        | Term::ForallDefault(..)
        | Term::Var(..)
        | Term::Bool(..)
        | Term::Int(..)
        | Term::String(..)
        | Term::Box(..)
        | Term::Mut(..)
        | Term::BoxCurrent(..)
        | Term::MutCurrent(..)
        | Term::MutFinal(..)
        | Term::App(..)
        | Term::ArrayEmpty(..)
        | Term::SeqEmpty(..)
        | Term::Tuple(..)
        | Term::TupleProj(..)
        | Term::DatatypeCtor(..)
        | Term::DatatypeDiscr(..)
        | Term::DatatypeSelector(..)
        | Term::UserDefinedFn(..)
        | Term::ForallFn(..)
        | Term::IntToBitVec { .. }
        | Term::ArrayLambda(..)) => simplify_term(t),
    });
    formula.simplify();
    formula
}

/// Moves candidate atoms onto a predicate variable's new arguments when a pass changes them
/// (`flatten`, `dedup`): each argument variable is replaced by `f`'s term over the new
/// arguments, and an atom with an argument `f` has no term for is dropped, as are the atoms that
/// become trivial or repeat an earlier one.
pub(super) fn rewrite_atoms(
    atoms: Vec<Formula>,
    f: impl Fn(TermVarIdx) -> Option<Term>,
) -> Vec<Formula> {
    let mut rewritten: Vec<Formula> = Vec::new();
    for atom in atoms {
        let mut complete = true;
        let atom = atom.subst_var(|v| {
            f(v).unwrap_or_else(|| {
                complete = false;
                Term::Null
            })
        });
        let mut atom = map_formula_terms(atom, &mut simplify_term);
        atom.simplify();
        if complete && !is_trivial(&atom) && !rewritten.contains(&atom) {
            rewritten.push(atom);
        }
    }
    rewritten
}

/// `formula` with each projection of a constructor (`*<x>`, the current or final value of
/// `<c, f>`, a tuple's element) replaced by the component it reads.
pub fn simplify_projections<V>(formula: Formula<V>) -> Formula<V> {
    map_formula_terms(formula, &mut simplify_term)
}

fn simplify_term<V>(term: Term<V>) -> Term<V> {
    match term {
        Term::MutCurrent(t) => match *t {
            Term::Mut(current, _) => *current,
            t @ (Term::Null
            | Term::ForallDefault(..)
            | Term::Var(..)
            | Term::Bool(..)
            | Term::Int(..)
            | Term::String(..)
            | Term::Box(..)
            | Term::BoxCurrent(..)
            | Term::MutCurrent(..)
            | Term::MutFinal(..)
            | Term::App(..)
            | Term::ArrayEmpty(..)
            | Term::SeqEmpty(..)
            | Term::Tuple(..)
            | Term::TupleProj(..)
            | Term::DatatypeCtor(..)
            | Term::DatatypeDiscr(..)
            | Term::DatatypeSelector(..)
            | Term::UserDefinedFn(..)
            | Term::ForallFn(..)
            | Term::IntToBitVec { .. }
            | Term::UserQuantifiedVar(..)
            | Term::ArrayLambda(..)) => Term::MutCurrent(Box::new(t)),
        },
        Term::MutFinal(t) => match *t {
            Term::Mut(_, final_) => *final_,
            t @ (Term::Null
            | Term::ForallDefault(..)
            | Term::Var(..)
            | Term::Bool(..)
            | Term::Int(..)
            | Term::String(..)
            | Term::Box(..)
            | Term::BoxCurrent(..)
            | Term::MutCurrent(..)
            | Term::MutFinal(..)
            | Term::App(..)
            | Term::ArrayEmpty(..)
            | Term::SeqEmpty(..)
            | Term::Tuple(..)
            | Term::TupleProj(..)
            | Term::DatatypeCtor(..)
            | Term::DatatypeDiscr(..)
            | Term::DatatypeSelector(..)
            | Term::UserDefinedFn(..)
            | Term::ForallFn(..)
            | Term::IntToBitVec { .. }
            | Term::UserQuantifiedVar(..)
            | Term::ArrayLambda(..)) => Term::MutFinal(Box::new(t)),
        },
        Term::BoxCurrent(t) => match *t {
            Term::Box(inner) => *inner,
            t @ (Term::Null
            | Term::ForallDefault(..)
            | Term::Var(..)
            | Term::Bool(..)
            | Term::Int(..)
            | Term::String(..)
            | Term::Mut(..)
            | Term::BoxCurrent(..)
            | Term::MutCurrent(..)
            | Term::MutFinal(..)
            | Term::App(..)
            | Term::ArrayEmpty(..)
            | Term::SeqEmpty(..)
            | Term::Tuple(..)
            | Term::TupleProj(..)
            | Term::DatatypeCtor(..)
            | Term::DatatypeDiscr(..)
            | Term::DatatypeSelector(..)
            | Term::UserDefinedFn(..)
            | Term::ForallFn(..)
            | Term::IntToBitVec { .. }
            | Term::UserQuantifiedVar(..)
            | Term::ArrayLambda(..)) => Term::BoxCurrent(Box::new(t)),
        },
        Term::TupleProj(t, i) => match *t {
            Term::Tuple(mut ts) => ts.swap_remove(i),
            t @ (Term::Null
            | Term::ForallDefault(..)
            | Term::Var(..)
            | Term::Bool(..)
            | Term::Int(..)
            | Term::String(..)
            | Term::Box(..)
            | Term::Mut(..)
            | Term::BoxCurrent(..)
            | Term::MutCurrent(..)
            | Term::MutFinal(..)
            | Term::App(..)
            | Term::ArrayEmpty(..)
            | Term::SeqEmpty(..)
            | Term::TupleProj(..)
            | Term::DatatypeCtor(..)
            | Term::DatatypeDiscr(..)
            | Term::DatatypeSelector(..)
            | Term::UserDefinedFn(..)
            | Term::ForallFn(..)
            | Term::IntToBitVec { .. }
            | Term::UserQuantifiedVar(..)
            | Term::ArrayLambda(..)) => Term::TupleProj(Box::new(t), i),
        },
        t @ (Term::Null
        | Term::ForallDefault(..)
        | Term::Var(..)
        | Term::Bool(..)
        | Term::Int(..)
        | Term::String(..)
        | Term::Box(..)
        | Term::Mut(..)
        | Term::App(..)
        | Term::ArrayEmpty(..)
        | Term::SeqEmpty(..)
        | Term::Tuple(..)
        | Term::DatatypeCtor(..)
        | Term::DatatypeDiscr(..)
        | Term::DatatypeSelector(..)
        | Term::UserDefinedFn(..)
        | Term::ForallFn(..)
        | Term::IntToBitVec { .. }
        | Term::UserQuantifiedVar(..)
        | Term::ArrayLambda(..)) => t,
    }
}

impl System {
    /// Adds to each declared predicate variable the atoms of its entry clauses
    /// ([`entry_atoms`]). Run on the unboxed system.
    pub(super) fn add_entry_candidate_atoms(&mut self) {
        let mut added = Vec::new();
        for candidates in &self.candidate_atoms {
            added.push(entry_atoms(self, candidates.pred));
        }
        for (candidates, atoms) in self.candidate_atoms.iter_mut().zip(added) {
            candidates.atoms.extend(atoms);
        }
    }
}

/// The facts of the clauses that enter `pred` from outside (its head is `pred`, its body does not
/// apply it), over `pred`'s arguments: liquid-fixpoint's scraping of the concrete predicates of a
/// constraint's environment, restricted to where the loop is entered and mapped onto the head
/// instead of abstracted into a qualifier.
///
/// The equalities of the body that define a variable are substituted away, the head's arguments
/// are then read back as terms over the argument positions (`cur`, `final` and tuple fields), and
/// what the head's arguments were built from becomes an equality (`s.n = 0` from an assignment
/// before the loop, `n = e.n`). Every body conjunct over mapped variables is kept, and an integer
/// equality also gives its two inequalities, so that a check that drops `n = e.n` can keep
/// `n <= e.n`.
pub(super) fn entry_atoms(system: &System, pred: PredVarId) -> Vec<Formula> {
    let sig = &system.pred_vars[pred].sig;
    let mut out = Vec::new();
    for clause in &system.clauses {
        if clause.head.pred != Pred::Var(pred)
            || clause.body.atoms.iter().any(|a| a.pred == Pred::Var(pred))
        {
            continue;
        }
        for atom in entry_atoms_of(system, clause) {
            let split = int_equality_halves(&atom, sig);
            out.push(atom);
            out.extend(split);
        }
    }
    out.retain(|atom| !is_trivial(atom) && !applies_unknown(atom));
    out
}

/// Whether `formula`, an atom's guard included, applies a predicate variable. A candidate atom is
/// a hint over known predicates only, and the solver rejects one that applies an unknown.
fn applies_unknown(formula: &Formula) -> bool {
    formula.iter_atoms().any(|atom| {
        matches!(atom.pred, Pred::Var(_)) || atom.guard.as_deref().is_some_and(applies_unknown)
    })
}

/// How many levels of single-clause predicate variables [`clause_facts`] unfolds.
const UNFOLD_DEPTH: usize = 3;

fn entry_atoms_of(system: &System, clause: &Clause) -> Vec<Formula> {
    let mut next_var = clause.vars.len();
    let facts = clause_facts(system, clause, 0, &mut next_var, UNFOLD_DEPTH);
    let head = clause.head.args.clone();
    entry_atoms_from(facts, head)
}

/// The concrete facts of `clause`'s body (and head guard), its variables shifted by `offset`.
/// A predicate variable of the body that has exactly one defining clause, not recursive, is
/// unfolded into that clause's facts, with fresh variables from `next_var`, down to `depth`
/// levels (liquid-fixpoint's elimination of a variable with a single definition): the facts
/// that reach a loop through the block before it are otherwise hidden in that block's unknown.
fn clause_facts(
    system: &System,
    clause: &Clause,
    offset: usize,
    next_var: &mut usize,
    depth: usize,
) -> Vec<Formula> {
    let shift = |v: TermVarIdx| Term::var(TermVarIdx::from_usize(v.index() + offset));
    let mut facts: Vec<Formula> = conjuncts(&clause.body.formula)
        .into_iter()
        .chain(clause.head.guard.iter().flat_map(|g| conjuncts(g)))
        .map(|f| f.subst_var(shift))
        .collect();
    for atom in &clause.body.atoms {
        let atom = atom.clone().subst_var(shift);
        let Pred::Var(q) = atom.pred else {
            facts.push(Formula::Atom(atom));
            continue;
        };
        if depth == 0 {
            continue;
        }
        let Some(def) = single_definition(system, q) else {
            continue;
        };
        let def_offset = *next_var;
        *next_var += def.vars.len();
        let def_shift = |v: TermVarIdx| Term::var(TermVarIdx::from_usize(v.index() + def_offset));
        for (arg, param) in atom.args.iter().zip(&def.head.args) {
            let param = param.clone().subst_var(def_shift);
            facts.push(Formula::Atom(arg.clone().equal_to(param)));
        }
        facts.extend(clause_facts(system, def, def_offset, next_var, depth - 1));
    }
    facts
}

/// The only clause whose head is `pred`, if there is one and its body does not apply `pred`.
fn single_definition(system: &System, pred: PredVarId) -> Option<&Clause> {
    let mut defs = system
        .clauses
        .iter()
        .filter(|c| c.head.pred == Pred::Var(pred));
    let def = defs.next()?;
    if defs.next().is_some() || def.body.atoms.iter().any(|a| a.pred == Pred::Var(pred)) {
        return None;
    }
    Some(def)
}

/// Terms larger than this are not built when variables are resolved through their definitions.
const MAX_RESOLVED_SIZE: usize = 256;

fn entry_atoms_from(facts: Vec<Formula>, head: Vec<Term>) -> Vec<Formula> {
    let mut defs = Definitions::default();
    let mut pending: std::collections::VecDeque<Formula> = facts.into();
    let mut kept = Vec::new();
    while let Some(fact) = pending.pop_front() {
        let Some((lhs, rhs)) = equality_sides(&fact) else {
            kept.push(fact);
            continue;
        };
        let (Some(lhs), Some(rhs)) = (defs.resolve(lhs), defs.resolve(rhs)) else {
            continue;
        };
        match (lhs, rhs) {
            (Term::Mut(a, b), Term::Mut(c, d)) => {
                pending.push_back(Formula::Atom(a.equal_to(*c)));
                pending.push_back(Formula::Atom(b.equal_to(*d)));
            }
            (Term::Tuple(xs), Term::Tuple(ys)) if xs.len() == ys.len() => {
                pending.extend(
                    xs.into_iter()
                        .zip(ys)
                        .map(|(x, y)| Formula::Atom(x.equal_to(y))),
                );
            }
            (Term::Var(x), t) | (t, Term::Var(x)) if !t.fv().any(|v| *v == x) => {
                defs.define(x, t);
            }
            (lhs, rhs) => kept.push(Formula::Atom(lhs.equal_to(rhs))),
        }
    }
    let head: Vec<Term> = head
        .iter()
        .map(|h| defs.resolve(h).unwrap_or_else(|| h.clone()))
        .collect();

    let mut mapping: HashMap<TermVarIdx, Term> = HashMap::new();
    let mut built = Vec::new();
    for (k, h) in head.into_iter().enumerate() {
        read_back(
            h,
            Term::var(TermVarIdx::from_usize(k)),
            &mut mapping,
            &mut built,
        );
    }
    let mut out = Vec::new();
    for (at, h) in built {
        if h.fv().all(|v| mapping.contains_key(v)) {
            let h = h.subst_var(|v| mapping[&v].clone());
            out.push(Formula::Atom(at.equal_to(h)));
        }
    }
    for fact in kept {
        let Some(fact) = defs.resolve_formula(&fact) else {
            continue;
        };
        if fact.fv().all(|v| mapping.contains_key(v)) {
            let fact = fact.subst_var(|v| mapping[&v].clone());
            out.push(map_formula_terms(fact, &mut simplify_term));
        }
    }
    out
}

/// Variables defined by equalities of an entry clause, `x = t` with `x` not occurring in `t` once
/// the variables of `t` are resolved, so that resolution terminates.
#[derive(Default)]
struct Definitions {
    defs: HashMap<TermVarIdx, Term>,
}

impl Definitions {
    fn define(&mut self, x: TermVarIdx, t: Term) {
        self.defs.insert(x, t);
    }

    /// `t` with every defined variable replaced by its resolved definition, simplified, or
    /// `None` if the result would exceed [`MAX_RESOLVED_SIZE`].
    fn resolve(&self, t: &Term) -> Option<Term> {
        let mut budget = MAX_RESOLVED_SIZE;
        self.resolve_within(t, &mut budget)
    }

    fn resolve_within(&self, t: &Term, budget: &mut usize) -> Option<Term> {
        *budget = budget.checked_sub(1)?;
        if let Term::Var(x) = t {
            return match self.defs.get(x) {
                Some(def) => self.resolve_within(def, budget),
                None => Some(t.clone()),
            };
        }
        let mut failed = false;
        let mut children = |c: &Term, budget: &mut usize| -> Term {
            self.resolve_within(c, budget).unwrap_or_else(|| {
                failed = true;
                Term::Null
            })
        };
        let term = t.clone().map_subterms(|c| children(&c, budget));
        if failed {
            return None;
        }
        Some(simplify_term(term))
    }

    fn resolve_formula(&self, f: &Formula) -> Option<Formula> {
        let mut failed = false;
        let resolved = f.clone().subst_var(|v| {
            self.resolve(&Term::Var(v)).unwrap_or_else(|| {
                failed = true;
                Term::Var(v)
            })
        });
        if failed {
            return None;
        }
        Some(map_formula_terms(resolved, &mut simplify_term))
    }
}

fn equality_sides(f: &Formula) -> Option<(&Term, &Term)> {
    let Formula::Atom(atom) = f else {
        return None;
    };
    if atom.guard.is_some() || atom.pred != Pred::Known(KnownPred::EQUAL) || atom.args.len() != 2 {
        return None;
    }
    Some((&atom.args[0], &atom.args[1]))
}

/// Reads the head argument `h` as the term `at` over the argument positions: a variable is
/// mapped to `at` (or, if already mapped, gives an equality), a reference or tuple is read
/// component-wise, and anything else is an equality `at = h` to state once its variables are
/// mapped.
fn read_back(
    h: Term,
    at: Term,
    mapping: &mut HashMap<TermVarIdx, Term>,
    built: &mut Vec<(Term, Term)>,
) {
    match h {
        Term::Var(x) if !mapping.contains_key(&x) => {
            mapping.insert(x, at);
        }
        Term::Mut(current, final_) => {
            read_back(*current, at.clone().mut_current(), mapping, built);
            read_back(*final_, at.mut_final(), mapping, built);
        }
        Term::Tuple(ts) => {
            for (i, t) in ts.into_iter().enumerate() {
                read_back(t, at.clone().tuple_proj(i), mapping, built);
            }
        }
        h @ (Term::Null
        | Term::ForallDefault(..)
        | Term::Var(..)
        | Term::Bool(..)
        | Term::Int(..)
        | Term::String(..)
        | Term::Box(..)
        | Term::BoxCurrent(..)
        | Term::MutCurrent(..)
        | Term::MutFinal(..)
        | Term::App(..)
        | Term::ArrayEmpty(..)
        | Term::SeqEmpty(..)
        | Term::TupleProj(..)
        | Term::DatatypeCtor(..)
        | Term::DatatypeDiscr(..)
        | Term::DatatypeSelector(..)
        | Term::UserDefinedFn(..)
        | Term::ForallFn(..)
        | Term::IntToBitVec { .. }
        | Term::UserQuantifiedVar(..)
        | Term::ArrayLambda(..)) => built.push((at, h)),
    }
}

/// `a <= b` and `a >= b` for an integer equality `a = b` over the arguments of sorts `sig`.
fn int_equality_halves(atom: &Formula, sig: &[Sort]) -> Vec<Formula> {
    let Some((a, b)) = equality_sides(atom) else {
        return Vec::new();
    };
    if a.sort(|v| sig[v.index()].clone()) != Sort::Int {
        return Vec::new();
    }
    [
        KnownPred::LESS_THAN_OR_EQUAL,
        KnownPred::GREATER_THAN_OR_EQUAL,
    ]
    .into_iter()
    .map(|p| Formula::Atom(Atom::new(p.into(), vec![a.clone(), b.clone()])))
    .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn v(i: usize) -> Term {
        Term::var(i.into())
    }

    fn clause(head: Atom, body: Body) -> Clause {
        let sort = Sort::int();
        Clause {
            origin: debug::origin::ClauseOrigin {
                environment: Vec::new(),
                body: Vec::new(),
                head: debug::origin::Entry::parameter(TermVarIdx::from(0usize), &sort),
            },
            vars: vec![sort].into_iter().collect(),
            head,
            body,
            debug_info: DebugInfo::default(),
        }
    }

    #[test]
    fn entry_atoms_skip_facts_that_apply_an_unknown() {
        let mut system = System::default();
        let p = system.new_pred_var(vec![Sort::int()], DebugInfo::default());
        let q = system.new_pred_var(vec![Sort::int()], DebugInfo::default());
        let known = Formula::Atom(Atom::new(
            Pred::Known(KnownPred::GREATER_THAN_OR_EQUAL),
            vec![v(0), Term::int(0)],
        ));
        let unknown = Formula::Atom(Atom::new(Pred::Var(q), vec![v(0)]));
        let under_forall = Formula::Forall(
            vec![],
            Box::new(Formula::Atom(Atom::new(Pred::Var(q), vec![v(0)]))),
        );
        // x >= 0 /\ Q(x) /\ forall. Q(x) => P(x)
        system.push_clause(clause(
            Atom::new(Pred::Var(p), vec![v(0)]),
            Body::new(vec![], Formula::And(vec![known, unknown, under_forall])),
        ));
        let atoms = entry_atoms(&system, p);
        assert!(!atoms.is_empty());
        assert!(atoms.iter().all(|a| !applies_unknown(a)));
    }
}
