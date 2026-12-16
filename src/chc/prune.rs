//! The clauses of a system that can constrain a solution of the predicate variables that remain.
//!
//! Two kinds of clause are left out of the emitted query, each satisfied by a constant
//! interpretation of a predicate variable that no remaining clause needs to differ from it.
//!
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
//! A solution of the remaining clauses, extended by those constants, is therefore a solution of
//! the whole system, and a solution of the whole system restricts to one of the remaining
//! clauses. The predicate variables applied in the bodies of user-defined predicates and in laws
//! are kept as both derivable and used, since their positions there are not followed. Dependency
//! sets are computed on the whole system before the clauses are left out, so every remaining
//! unknown is declared with the set it would have had; a constant needs no dependency.

use std::collections::HashSet;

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

fn occurrences_of(system: &System) -> Vec<(ClauseId, Vec<Occurrence>)> {
    meaningful_clauses(system)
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
