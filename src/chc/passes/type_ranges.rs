//! Simplifies the atoms of type ranges ([`System::register_type_range`]) that a query does not need.
//!
//! A query has to hold for every set of values that a type range may be. A smaller set strengthens
//! what the query assumes by the atoms of the range, and weakens what it has to show.
//!
//! - A range in no goal may be the set of all values: its atoms are true, and what is left is the
//!   query without the range.
//! - A range in goals only that no law puts a value in may be empty: its atoms are false.
//!
//! Every clause states itself which ranges the values of its variables are in
//! ([`crate::rty::ValuesOfRun`]). Where no goal of the clause has the range, that goes first.

use super::visit::{walk_formula, VisitMut};
use super::*;

/// The type ranges of some clauses and the laws, by position. What a clause has to show a value to
/// be in is a goal, as is what a law asks a value to be in before it says anything of it.
#[derive(Default)]
struct RangesByPosition {
    goals: BTreeSet<ForallPred>,
    assumptions: BTreeSet<ForallPred>,
}

impl System {
    pub(super) fn simplify_type_ranges(&mut self) {
        if self.type_ranges.is_empty() {
            return;
        }
        self.drop_ranges_of_values_in_no_goal();
        let used = self.type_ranges_of(&self.formula_bodies(), &self.clauses.raw);
        let mut values = BTreeMap::new();
        for range in &self.type_ranges {
            if !used.goals.contains(range) {
                values.insert(range.clone(), Formula::top());
            } else if !used.assumptions.contains(range) && !self.laws.contains_key(range) {
                values.insert(range.clone(), Formula::bottom());
            }
        }
        if values.is_empty() {
            return;
        }
        self.type_ranges.retain(|range| !values.contains_key(range));
        self.forall_pred_vars
            .retain(|pred| !values.contains_key(pred));
        self.laws.retain(|pred, _| !values.contains_key(pred));

        let mut replace = ReplaceRanges::new(values);
        for clause in self.clauses.iter_mut() {
            visit::walk_clause(&mut replace, clause);
        }
        for def in &mut self.user_defined_pred_defs {
            if let UserDefinedPredBody::Formula(formula) = &mut def.body {
                replace.visit_formula(formula);
            }
        }
        for law in self.laws.values_mut().flatten() {
            replace.visit_formula(law);
        }
        for candidate in self.candidate_atoms.iter_mut().flat_map(|c| &mut c.atoms) {
            replace.visit_formula(candidate);
        }
    }

    fn type_ranges_of<'a>(
        &'a self,
        bodies: &HashMap<&'a UserDefinedPred, &'a Formula>,
        clauses: &'a [Clause],
    ) -> RangesByPosition {
        let mut ranges = RangesByPosition::default();
        let mut walk = AtomsThroughDefinitions::new(bodies, |atom: &Atom, position| {
            let Some(range) = self.type_range(atom) else {
                return;
            };
            let at_position = match position {
                Position::Head => &mut ranges.goals,
                Position::Body => &mut ranges.assumptions,
            };
            at_position.insert(range.clone());
        });
        for clause in clauses {
            walk.clause(clause);
        }
        for (pred, laws) in &self.laws {
            // What a range's own law puts in it is in the set of all values, and an empty range has
            // no law.
            if !self.type_ranges.contains(pred) {
                for law in laws {
                    walk.formula(law, Position::Body);
                }
            }
        }
        ranges
    }

    fn type_range<'a>(&self, atom: &'a Atom) -> Option<&'a ForallPred> {
        type_range(atom, &self.type_ranges)
    }

    /// Drops what the clauses state of the values of their variables ([`states_ranges_only`]) for the
    /// ranges that no goal of the clause has.
    fn drop_ranges_of_values_in_no_goal(&mut self) {
        let bodies = self.formula_bodies();
        let clauses = self.clauses.iter_enumerated();
        let of_no_goal: Vec<_> = clauses
            .filter(|(_, clause)| {
                let mut atoms = clause.body.formula.iter_atoms();
                atoms.any(|atom| self.type_range(atom).is_some())
            })
            .map(|(id, clause)| {
                let used = self.type_ranges_of(&bodies, std::slice::from_ref(clause));
                let ranges = self.type_ranges.difference(&used.goals);
                (
                    id,
                    ranges
                        .map(|range| (range.clone(), Formula::top()))
                        .collect(),
                )
            })
            .collect();
        for (id, values) in of_no_goal {
            let formula = &mut self.clauses[id].body.formula;
            ReplaceRanges::new(values).visit_statements(formula, &self.type_ranges);
        }
    }
}

fn type_range<'a>(atom: &'a Atom, ranges: &BTreeSet<ForallPred>) -> Option<&'a ForallPred> {
    match &atom.pred {
        Pred::ForallPred(pred) if ranges.contains(pred) => Some(pred),
        _ => None,
    }
}

/// Whether `formula` says only that values are in ranges, under conditions.
fn states_ranges_only(formula: &Formula, ranges: &BTreeSet<ForallPred>) -> bool {
    match formula {
        Formula::Atom(atom) => type_range(atom, ranges).is_some(),
        Formula::And(parts) => parts.iter().all(|part| states_ranges_only(part, ranges)),
        Formula::Implies(_, formula) | Formula::Forall(_, formula) => {
            states_ranges_only(formula, ranges)
        }
        Formula::Not(_) | Formula::Or(_) | Formula::Exists(..) => false,
    }
}

/// Puts a truth value for the atoms of type ranges.
struct ReplaceRanges {
    values: BTreeMap<ForallPred, Formula>,
    /// Whether an atom was replaced in the formula visited last.
    met: bool,
}

impl ReplaceRanges {
    fn new(values: BTreeMap<ForallPred, Formula>) -> Self {
        ReplaceRanges { values, met: false }
    }

    /// Visits the conjuncts of `formula` that say only which of `ranges` values are in.
    fn visit_statements(&mut self, formula: &mut Formula, ranges: &BTreeSet<ForallPred>) {
        if states_ranges_only(formula, ranges) {
            self.visit_formula(formula);
        } else if let Formula::And(parts) = formula {
            let met_before = std::mem::take(&mut self.met);
            for part in parts {
                self.visit_statements(part, ranges);
            }
            if self.met {
                simplify_constants(formula);
            }
            self.met |= met_before;
        }
    }
}

impl VisitMut<TermVarIdx> for ReplaceRanges {
    fn visit_formula(&mut self, formula: &mut Formula) {
        if let Formula::Atom(Atom {
            pred: Pred::ForallPred(pred),
            ..
        }) = formula
        {
            if let Some(value) = self.values.get(pred) {
                *formula = value.clone();
                self.met = true;
                return;
            }
        }
        let met_before = std::mem::take(&mut self.met);
        walk_formula(self, formula);
        if self.met {
            simplify_constants(formula);
        }
        self.met |= met_before;
    }
}

/// Simplifies `formula` where its immediate subformulas are true or false.
fn simplify_constants(formula: &mut Formula) {
    let simplified = match formula {
        Formula::And(parts) if parts.iter().any(Formula::is_bottom) => Formula::bottom(),
        Formula::Or(parts) if parts.iter().any(Formula::is_top) => Formula::top(),
        Formula::And(parts) => {
            parts.retain(|part| !part.is_top());
            match parts.len() {
                0 => Formula::top(),
                1 => parts.pop().expect("one part"),
                _ => return,
            }
        }
        Formula::Or(parts) => {
            parts.retain(|part| !part.is_bottom());
            match parts.len() {
                0 => Formula::bottom(),
                1 => parts.pop().expect("one part"),
                _ => return,
            }
        }
        Formula::Implies(lhs, rhs) if lhs.is_bottom() || rhs.is_top() => Formula::top(),
        Formula::Implies(lhs, rhs) if lhs.is_top() => std::mem::take(&mut **rhs),
        // A sort has a value.
        Formula::Exists(_, body) | Formula::Forall(_, body)
            if body.is_top() || body.is_bottom() =>
        {
            std::mem::take(&mut **body)
        }
        Formula::Not(body) if body.is_top() => Formula::bottom(),
        Formula::Not(body) if body.is_bottom() => Formula::top(),
        Formula::Atom(_)
        | Formula::Not(_)
        | Formula::Implies(..)
        | Formula::Exists(..)
        | Formula::Forall(..) => return,
    };
    *formula = simplified;
}

#[cfg(test)]
mod tests {
    use super::*;

    fn range() -> ForallPred {
        ForallPred::new("in_type".into(), String::new(), vec![], vec![Sort::int()])
    }

    fn in_range(value: i64) -> Formula {
        Formula::Atom(Atom::new(range().into(), vec![Term::int(value)]))
    }

    /// The body of `body ⇒ ⊥`, the only clause of a query, when its ranges are simplified, and
    /// whether the query has the range still; `law` says what is in it.
    fn simplified(body: Formula, law: Option<Formula>) -> (Formula, bool) {
        let mut system = System::default();
        system.register_type_range(range(), law.clone());
        system.clauses.push(Clause {
            origin: debug::origin::ClauseOrigin {
                environment: vec![],
                body: vec![],
                head: debug::origin::Entry::described(String::new()),
            },
            vars: IndexVec::new(),
            head: Atom::bottom(),
            body: Body::new(vec![], body),
            debug_info: DebugInfo::default(),
        });
        system.simplify_type_ranges();
        let is_kept = system.forall_preds().count() == 1;
        let laws = system.laws_of(&range()).len();
        assert_eq!(laws, usize::from(is_kept && law.is_some()));
        (
            system.clauses[ClauseId::from_u32(0)].body.formula.clone(),
            is_kept,
        )
    }

    fn equal(value: i64) -> Formula {
        Formula::Atom(Term::int(0).equal_to(Term::int(value)))
    }

    #[test]
    fn range_in_no_goal_is_every_value() {
        // in(1) ∧ ¬(in(2) ⇒ 0 = 1) ⇒ ⊥
        let body = in_range(1).and(in_range(2).implies(equal(1)).not());
        assert_eq!(simplified(body, Some(in_range(0))), (equal(1).not(), false));
    }

    #[test]
    fn range_in_goals_only_is_empty_without_a_law() {
        // (in(1) ⇒ 0 = 1) ∧ 0 = 2 ⇒ ⊥
        let body = in_range(1).implies(equal(1)).and(equal(2));
        assert_eq!(simplified(body.clone(), None), (equal(2), false));
        assert_eq!(simplified(body.clone(), Some(in_range(0))), (body, true));
    }

    #[test]
    fn range_in_a_goal_and_an_assumption_is_kept() {
        let body = in_range(1).and(in_range(2).not());
        assert_eq!(simplified(body.clone(), None), (body, true));
    }
}
