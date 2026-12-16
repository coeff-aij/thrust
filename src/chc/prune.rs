//! The clauses of a system that can constrain a solution of the predicate variables that remain.
//!
//! Three kinds of clause are left out of the emitted query: two are satisfied by a constant
//! interpretation of a predicate variable that no remaining clause needs to differ from it, and
//! one by a stronger interpretation that makes its body false.
//!
//! - Contradicted (first). An argument of a predicate variable is constant when every clause with
//!   the variable as its head entails, from the equations of its body, that the head's argument
//!   there equals one constant, the same in each. A clause whose top-level body equations, with the
//!   constants of the arguments of the unguarded variables it applies, equate two distinct
//!   constants or a disequation's two sides is left out, and the constants are recomputed on the
//!   remaining clauses until nothing changes, as Eldarica's preprocessor `ConstantPropagator` does
//!   with its constant domain. Interpreting each variable `P` as its solution conjoined with the
//!   equations of its constant arguments keeps every remaining clause true: a clause with `P` at
//!   its head entails them, and elsewhere `P` occurs only in body positions (a variable with
//!   another head position is given no constants), where a stronger interpretation keeps the clause
//!   true. Under it the body of a clause left out is false. This removes the code under a branch a
//!   callee's contract decides: a call whose contract fixes a `bool` result, then a `match` on it.
//! - Underivable (forward). A predicate variable is derivable when some clause whose unguarded
//!   top-level body atoms are all derivable has it in a head position: the head, or an atom under
//!   an odd number of negations or implication premises in the body. A clause with an underivable
//!   unguarded top-level body atom is left out. Interpreting every underivable variable as `false`
//!   makes the body of such a clause false, and in a remaining clause an underivable variable
//!   occurs only in body positions (a head position would make it derivable), where lowering it to
//!   `false` keeps the clause true. This removes the body of a function whose precondition no
//!   clause establishes: a function without a contract that nothing analyzed calls.
//! - Unused (backward). A predicate variable is used when it occurs in a body position of a
//!   remaining clause whose unguarded heads (the head atom and the negated top-level body atoms)
//!   are all used; a clause without such heads is a goal and always remains. A clause with an
//!   unused unguarded head is left out. Interpreting every unused variable as `true` satisfies such
//!   a clause, and in a remaining clause an unused variable occurs only in head positions, where
//!   raising it to `true` keeps the clause true. This removes the definition of a postcondition or
//!   a call result that no remaining clause reads.
//!
//! A solution of the remaining clauses, changed by those interpretations, is therefore a solution
//! of the whole system, and a solution of the whole system restricts to one of the remaining
//! clauses. The predicate variables applied in the bodies of user-defined predicates and in laws
//! are kept as both derivable and used, since their positions there are not followed. Dependency
//! sets are computed on the whole system before the clauses are left out, so every remaining
//! unknown is declared with the set it would have had; a constant needs no dependency.

use std::collections::{HashMap, HashSet};

use super::*;

#[derive(Debug, Clone, Copy)]
pub(super) struct Occurrence {
    pub(super) pred: PredVarId,
    pub(super) position: Position,
    /// Whether the occurrence alone decides the clause: an unguarded top-level body atom, which
    /// makes the body false when the variable is `false`, or an unguarded head (the head atom or a
    /// negated top-level body atom), which makes the clause true when the variable is `true`.
    pub(super) top_level: bool,
}

fn formula_occurrences(
    formula: &Formula,
    position: Position,
    top_level: bool,
    out: &mut Vec<Occurrence>,
) {
    let children_top_level = match formula {
        Formula::Atom(atom) => return atom_occurrences(atom, position, top_level, out),
        Formula::Not(_) => top_level,
        Formula::And(_) => top_level && position == Position::Body,
        Formula::Or(_) => top_level && position == Position::Head,
        Formula::Implies(..) | Formula::Exists(..) | Formula::Forall(..) => false,
    };
    for (f, position) in formula.subformulas_with_polarity(position) {
        formula_occurrences(f, position, children_top_level, out);
    }
}

fn atom_occurrences(atom: &Atom, position: Position, top_level: bool, out: &mut Vec<Occurrence>) {
    if let Some((guard, guard_position)) = atom.guard_with_polarity(position) {
        formula_occurrences(guard, guard_position, false, out);
    }
    if let Pred::Var(pred) = atom.pred {
        out.push(Occurrence {
            pred,
            position,
            top_level: top_level && atom.guard.is_none(),
        });
    }
}

pub(super) fn clause_occurrences(clause: &Clause) -> Vec<Occurrence> {
    let mut out = Vec::new();
    atom_occurrences(&clause.head, Position::Head, true, &mut out);
    for atom in &clause.body.atoms {
        atom_occurrences(atom, Position::Body, true, &mut out);
    }
    formula_occurrences(&clause.body.formula, Position::Body, true, &mut out);
    out
}

/// The predicate variables whose positions are not followed: those applied in the formula body
/// of a user-defined predicate or in a law.
fn kept_pred_vars(system: &System) -> HashSet<PredVarId> {
    let in_laws = pred_vars_in(system.laws.values().flatten().flat_map(Formula::iter_atoms));
    system
        .pred_vars_in_definitions()
        .into_iter()
        .chain(in_laws)
        .collect()
}

/// The clauses left after removing the underivable and then the unused ones, in order; with
/// `THRUST_EMIT_ALL_CLAUSES=1`, every clause.
pub fn emitted_clauses(system: &System) -> Vec<ClauseId> {
    // A clause whose head is `true` or whose body is `false` says nothing, as `push_clause` knows;
    // `System::part` leaves the clauses out of a part as such.
    if all_clauses_emitted() {
        return meaningful_clauses(system).map(|(id, _)| id).collect();
    }
    let kept = kept_pred_vars(system);
    let occurrences = occurrences_of(system);
    let derivable = derivable_clauses(&occurrences, &kept);
    used_clauses(&derivable, &kept)
        .into_iter()
        .map(|(id, _)| *id)
        .collect()
}

/// The clauses the unknowns applied in their bodies are derived for: those left after removing
/// the underivable, before the unused ones are removed. A goal in such a clause is in the query,
/// whether or not another goal depends on the unknown it derives.
pub fn derivable_clause_ids(system: &System) -> Vec<ClauseId> {
    let kept = kept_pred_vars(system);
    let occurrences = occurrences_of(system);
    derivable_clauses(&occurrences, &kept)
        .into_iter()
        .map(|(id, _)| *id)
        .collect()
}

fn meaningful_clauses(system: &System) -> impl Iterator<Item = (ClauseId, &Clause)> {
    system
        .clauses
        .iter_enumerated()
        .filter(|(_, clause)| !clause.is_nop())
}

/// The clauses whose bodies contradict the constant arguments of the predicate variables they
/// apply (the module comment).
pub(super) fn contradicted_clauses(system: &System) -> HashSet<ClauseId> {
    let clauses: Vec<(ClauseId, &Clause)> = system
        .clauses
        .iter_enumerated()
        .filter(|(_, clause)| !clause.is_nop())
        .collect();
    let defined = defined_only_at_heads(system, &clauses);
    let mut constants = HashMap::new();
    let mut contradicted = HashSet::new();
    loop {
        let remaining: Vec<&Clause> = clauses
            .iter()
            .filter(|(id, _)| !contradicted.contains(id))
            .map(|(_, clause)| *clause)
            .collect();
        let next = constant_args(&remaining, &defined, &constants);
        let newly: Vec<ClauseId> = clauses
            .iter()
            .filter(|(id, clause)| {
                !contradicted.contains(id) && body_equations(clause, &next).contradicts()
            })
            .map(|(id, _)| *id)
            .collect();
        if newly.is_empty() && next == constants {
            return contradicted;
        }
        contradicted.extend(newly);
        constants = next;
    }
}

/// The predicate variables whose head positions are all unguarded heads of clauses, which are
/// not kept (applied in a definition or a law).
fn defined_only_at_heads(system: &System, clauses: &[(ClauseId, &Clause)]) -> HashSet<PredVarId> {
    let kept = kept_pred_vars(system);
    let mut defined: HashSet<PredVarId> = system.pred_vars.indices().collect();
    defined.retain(|p| !kept.contains(p));
    for (_, clause) in clauses {
        let at_head = match (&clause.head.pred, &clause.head.guard) {
            (Pred::Var(p), None) => Some(*p),
            _ => None,
        };
        let mut head_count = HashMap::<PredVarId, usize>::new();
        for occurrence in clause_occurrences(clause) {
            if occurrence.position == Position::Head {
                *head_count.entry(occurrence.pred).or_default() += 1;
            }
        }
        for (pred, count) in head_count {
            if count > 1 || Some(pred) != at_head {
                defined.remove(&pred);
            }
        }
    }
    defined
}

/// The constant arguments of `defined`, by position: those that every clause of `clauses` with the
/// variable at its head fixes to one constant, its body read with the `known` constants.
fn constant_args(
    clauses: &[&Clause],
    defined: &HashSet<PredVarId>,
    known: &HashMap<PredVarId, Vec<Option<Term>>>,
) -> HashMap<PredVarId, Vec<Option<Term>>> {
    let mut constants: HashMap<PredVarId, Vec<Option<Term>>> = HashMap::new();
    for clause in clauses {
        let Pred::Var(pred) = clause.head.pred else {
            continue;
        };
        if !defined.contains(&pred) {
            continue;
        }
        let mut equations = body_equations(clause, known);
        let fixed: Vec<Option<Term>> = clause
            .head
            .args
            .iter()
            .map(|arg| equations.constant(arg))
            .collect();
        constants
            .entry(pred)
            .and_modify(|seen| {
                for (seen, now) in seen.iter_mut().zip(&fixed) {
                    if seen.as_ref() != now.as_ref() {
                        *seen = None;
                    }
                }
            })
            .or_insert(fixed);
    }
    constants.retain(|_, args| args.iter().any(Option::is_some));
    constants
}

/// The equations and disequations of the top level of `clause`'s body, with those of the constant
/// arguments of the unguarded predicate variables it applies there.
fn body_equations(clause: &Clause, constants: &HashMap<PredVarId, Vec<Option<Term>>>) -> Equations {
    let mut equations = Equations::default();
    for atom in &clause.body.atoms {
        equations.atom(atom, true);
        let (Pred::Var(pred), None) = (&atom.pred, &atom.guard) else {
            continue;
        };
        let Some(args) = constants.get(pred) else {
            continue;
        };
        for (arg, constant) in atom.args.iter().zip(args) {
            if let Some(constant) = constant {
                equations.union(arg, constant);
            }
        }
    }
    equations.formula(&clause.body.formula);
    equations
}

/// Terms equated by the equations read so far, as classes, each with the constant it holds.
#[derive(Default)]
struct Equations {
    parent: HashMap<Term, Term>,
    constant: HashMap<Term, Term>,
    different: Vec<(Term, Term)>,
    conflict: bool,
}

impl Equations {
    fn formula(&mut self, formula: &Formula) {
        match formula {
            Formula::Atom(atom) => self.atom(atom, true),
            Formula::Not(inner) => {
                if let Formula::Atom(atom) = inner.as_ref() {
                    self.atom(atom, false);
                }
            }
            Formula::And(conjuncts) => conjuncts.iter().for_each(|f| self.formula(f)),
            Formula::Or(_) | Formula::Implies(..) | Formula::Exists(..) | Formula::Forall(..) => {}
        }
    }

    /// Reads an unguarded `=` or `!=` atom, negated when `holds` is false.
    fn atom(&mut self, atom: &Atom, holds: bool) {
        let ([left, right], None) = (atom.args.as_slice(), &atom.guard) else {
            return;
        };
        let equal = match atom.pred {
            Pred::Known(known) if known == KnownPred::EQUAL => holds,
            Pred::Known(known) if known == KnownPred::NOT_EQUAL => !holds,
            _ => return,
        };
        match equal {
            true => self.union(left, right),
            false => self.different.push((left.clone(), right.clone())),
        }
    }

    fn find(&self, term: &Term) -> Term {
        let mut current = term;
        while let Some(parent) = self.parent.get(current) {
            current = parent;
        }
        current.clone()
    }

    /// The constant of `term`'s class, if it holds one.
    fn constant(&mut self, term: &Term) -> Option<Term> {
        let root = self.find(term);
        match self.constant.get(&root) {
            Some(constant) => Some(constant.clone()),
            None => is_constant(&root).then_some(root),
        }
    }

    fn union(&mut self, left: &Term, right: &Term) {
        let (left_root, right_root) = (self.find(left), self.find(right));
        if left_root == right_root {
            return;
        }
        let left_constant = self.constant(&left_root);
        let right_constant = self.constant(&right_root);
        if let (Some(l), Some(r)) = (&left_constant, &right_constant) {
            self.conflict |= l != r;
        }
        self.parent.insert(left_root, right_root.clone());
        if let Some(constant) = left_constant.or(right_constant) {
            self.constant.insert(right_root, constant);
        }
    }

    /// Whether two distinct constants or the two sides of a disequation are equated.
    fn contradicts(mut self) -> bool {
        let different = std::mem::take(&mut self.different);
        self.conflict
            || different.iter().any(|(left, right)| {
                let same_class = self.find(left) == self.find(right);
                let same_constant = matches!(
                    (self.constant(left), self.constant(right)),
                    (Some(l), Some(r)) if l == r
                );
                same_class || same_constant
            })
    }
}

/// Whether `term` is a literal whose value no other literal of its sort has.
fn is_constant(term: &Term) -> bool {
    matches!(term, Term::Bool(_) | Term::Int(_))
}

fn occurrences_of(system: &System) -> Vec<(ClauseId, Vec<Occurrence>)> {
    let contradicted = contradicted_clauses(system);
    meaningful_clauses(system)
        .filter(|(id, _)| !contradicted.contains(id))
        .map(|(id, clause)| (id, clause_occurrences(clause)))
        .collect()
}

/// Whether `THRUST_EMIT_ALL_CLAUSES=1` asks for the query to hold every clause, for a solver that
/// answers the whole system but not the clauses left after removing the others. The whole system
/// is the one the analysis built, which the module comment shows equisatisfiable with the
/// remaining clauses, so the verdict is the same and the option is sound.
fn all_clauses_emitted() -> bool {
    matches!(std::env::var("THRUST_EMIT_ALL_CLAUSES").as_deref(), Ok("1"))
}

fn derivable_clauses<'a>(
    clauses: &'a [(ClauseId, Vec<Occurrence>)],
    kept: &HashSet<PredVarId>,
) -> Vec<&'a (ClauseId, Vec<Occurrence>)> {
    let mut derivable = kept.clone();
    let fires = |occs: &[Occurrence], derivable: &HashSet<PredVarId>| {
        occs.iter()
            .filter(|o| o.position == Position::Body && o.top_level)
            .all(|o| derivable.contains(&o.pred))
    };
    loop {
        let before = derivable.len();
        for (_, occs) in clauses {
            if fires(occs, &derivable) {
                derivable.extend(
                    occs.iter()
                        .filter(|o| o.position == Position::Head)
                        .map(|o| o.pred),
                );
            }
        }
        if derivable.len() == before {
            break;
        }
    }
    clauses
        .iter()
        .filter(|(_, occs)| fires(occs, &derivable))
        .collect()
}

fn used_clauses<'a>(
    clauses: &[&'a (ClauseId, Vec<Occurrence>)],
    kept: &HashSet<PredVarId>,
) -> Vec<&'a (ClauseId, Vec<Occurrence>)> {
    let mut used = kept.clone();
    let needed = |occs: &[Occurrence], used: &HashSet<PredVarId>| {
        occs.iter()
            .filter(|o| o.position == Position::Head && o.top_level)
            .all(|o| used.contains(&o.pred))
    };
    loop {
        let before = used.len();
        for (_, occs) in clauses {
            if needed(occs, &used) {
                used.extend(
                    occs.iter()
                        .filter(|o| o.position == Position::Body)
                        .map(|o| o.pred),
                );
            }
        }
        if used.len() == before {
            break;
        }
    }
    clauses
        .iter()
        .copied()
        .filter(|(_, occs)| needed(occs, &used))
        .collect()
}

/// The predicate variables applied in `clauses`.
pub fn pred_vars_of<'a>(clauses: impl Iterator<Item = &'a Clause>) -> HashSet<PredVarId> {
    clauses
        .flat_map(clause_occurrences)
        .map(|o| o.pred)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn clause(
        vars: usize,
        head: Atom<TermVarIdx>,
        body: Vec<Atom<TermVarIdx>>,
        formula: Formula,
    ) -> Clause {
        Clause {
            origin: debug::origin::ClauseOrigin {
                environment: Vec::new(),
                body: Vec::new(),
                head: debug::origin::Entry::described(String::new()),
            },
            vars: (0..vars).map(|_| Sort::bool()).collect(),
            head,
            body: Body::new(body, formula),
            debug_info: DebugInfo::default(),
        }
    }

    fn x() -> Term {
        Term::var(TermVarIdx::from_usize(0))
    }

    fn y() -> Term {
        Term::var(TermVarIdx::from_usize(1))
    }

    fn applied(p: PredVarId, arg: Term) -> Atom<TermVarIdx> {
        Atom::new(p.into(), vec![arg])
    }

    fn equation(left: Term, right: Term) -> Formula {
        Formula::Atom(left.equal_to(right))
    }

    /// `p(x) ⇐ x = true` and each of `others`, with `⊥ ⇐ p(x) ∧ x = false` as the last clause.
    fn system_with(others: impl FnOnce(PredVarId) -> Vec<Clause>) -> (System, ClauseId) {
        let mut system = System::default();
        let p = system.new_pred_var(vec![Sort::bool()], DebugInfo::default());
        system.push_clause(clause(
            1,
            applied(p, x()),
            vec![],
            equation(x(), Term::bool(true)),
        ));
        for c in others(p) {
            system.push_clause(c);
        }
        let goal = system
            .push_clause(clause(
                1,
                Atom::bottom(),
                vec![applied(p, x())],
                equation(x(), Term::bool(false)),
            ))
            .unwrap();
        (system, goal)
    }

    #[test]
    fn a_clause_against_a_constant_argument_is_contradicted() {
        let (system, goal) = system_with(|_| vec![]);
        assert!(contradicted_clauses(&system).contains(&goal));
        assert!(!emitted_clauses(&system).contains(&goal));
    }

    #[test]
    fn an_argument_two_definitions_fix_differently_is_not_constant() {
        let (system, goal) = system_with(|p| {
            vec![clause(
                1,
                applied(p, x()),
                vec![],
                equation(x(), Term::bool(false)),
            )]
        });
        assert!(contradicted_clauses(&system).is_empty());
        assert!(emitted_clauses(&system).contains(&goal));
    }

    /// `⊥ ⇐ ¬p(y)` puts `p` in a head position other than a clause's head.
    #[test]
    fn a_variable_in_another_head_position_gets_no_constants() {
        let (system, goal) = system_with(|p| {
            vec![clause(
                2,
                Atom::bottom(),
                vec![],
                Formula::Atom(applied(p, y())).not(),
            )]
        });
        assert!(!contradicted_clauses(&system).contains(&goal));
    }

    /// `q(y) ⇐ p(x) ∧ y = x` passes `p`'s constant on, and `⊥ ⇐ q(x) ∧ x = false` contradicts it.
    #[test]
    fn a_constant_passes_through_a_definition() {
        let mut system = System::default();
        let p = system.new_pred_var(vec![Sort::bool()], DebugInfo::default());
        let q = system.new_pred_var(vec![Sort::bool()], DebugInfo::default());
        system.push_clause(clause(
            1,
            applied(p, x()),
            vec![],
            equation(x(), Term::bool(true)),
        ));
        system.push_clause(clause(
            2,
            applied(q, y()),
            vec![applied(p, x())],
            equation(y(), x()),
        ));
        let goal = system
            .push_clause(clause(
                1,
                Atom::bottom(),
                vec![applied(q, x())],
                equation(x(), Term::bool(false)),
            ))
            .unwrap();
        assert_eq!(contradicted_clauses(&system), HashSet::from([goal]));
    }
}
