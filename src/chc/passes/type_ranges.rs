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
//! ([`crate::rty::ValuesOfRun`]). That goes first, on the system as built, so that the parts do not
//! copy it: where no clause has the range in a goal among those that share an unknown with it. An
//! unknown carries what is said of the values in a range from one clause to another.

use super::visit::{walk_formula, VisitMut};
use super::*;

/// The type ranges of some clauses and the laws, by position. What a clause has to show a value to
/// be in is a goal, as is what a law asks a value to be in before it says anything of it.
#[derive(Default)]
struct RangesByPosition {
    goals: BTreeSet<ForallPred>,
    assumptions: BTreeSet<ForallPred>,
}

impl RangesByPosition {
    fn add(&mut self, range: Option<&ForallPred>, position: Position) {
        let at_position = match position {
            Position::Head => &mut self.goals,
            Position::Body => &mut self.assumptions,
        };
        at_position.extend(range.cloned());
    }

    fn extend(&mut self, other: Self) {
        self.goals.extend(other.goals);
        self.assumptions.extend(other.assumptions);
    }
}

impl System {
    pub(super) fn simplify_type_ranges(&mut self) {
        if self.type_ranges.is_empty() {
            return;
        }
        let bodies = self.formula_bodies();
        let mut used = self.type_ranges_of(&bodies, &self.clauses);
        used.extend(self.type_ranges_of_laws(&bodies));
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
        clauses: impl IntoIterator<Item = &'a Clause>,
    ) -> RangesByPosition {
        let mut ranges = RangesByPosition::default();
        let on_atom = |atom: &Atom, position| ranges.add(self.type_range(atom), position);
        let mut walk = AtomsThroughDefinitions::new(bodies, on_atom);
        for clause in clauses {
            walk.clause(clause);
        }
        ranges
    }

    /// The type ranges of the laws, which a query states with every clause.
    fn type_ranges_of_laws<'a>(
        &'a self,
        bodies: &HashMap<&'a UserDefinedPred, &'a Formula>,
    ) -> RangesByPosition {
        let mut ranges = RangesByPosition::default();
        let on_atom = |atom: &Atom, position| ranges.add(self.type_range(atom), position);
        let mut walk = AtomsThroughDefinitions::new(bodies, on_atom);
        // What a range's own law puts in it is in the set of all values, and an empty range has no
        // law.
        let of_others = |(pred, _): &(&ForallPred, _)| !self.type_ranges.contains(*pred);
        for law in self
            .laws
            .iter()
            .filter(of_others)
            .flat_map(|(_, laws)| laws)
        {
            walk.formula(law, Position::Body);
        }
        ranges
    }

    fn type_range<'a>(&self, atom: &'a Atom) -> Option<&'a ForallPred> {
        type_range(atom, &self.type_ranges)
    }

    /// Drops what the clauses state of the values of their variables ([`states_ranges_only`]) for the
    /// ranges that are in no goal of the clauses they share an unknown with.
    pub(super) fn drop_ranges_of_values_in_no_goal(&mut self) {
        if self.type_ranges.is_empty() {
            return;
        }
        let bodies = self.formula_bodies();
        let of_laws = self.type_ranges_of_laws(&bodies);
        let mut dropped = Vec::new();
        for class in self.components() {
            let clauses = class.iter().map(|id| &self.clauses[*id]);
            let used = self.type_ranges_of(&bodies, clauses);
            let in_goal =
                |range: &&ForallPred| used.goals.contains(*range) || of_laws.goals.contains(*range);
            let in_no_goal = self.type_ranges.iter().filter(|range| !in_goal(range));
            let values = in_no_goal.map(|range| (range.clone(), Formula::top()));
            dropped.push((class, values.collect()));
        }
        for (class, values) in dropped {
            let mut replace = ReplaceRanges::new(values);
            for id in class {
                let formula = &mut self.clauses[id].body.formula;
                replace.visit_statements(formula, &self.type_ranges);
            }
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
        system
            .clauses
            .push(clause(Atom::bottom(), Body::new(vec![], body)));
        system.drop_ranges_of_values_in_no_goal();
        system.simplify_type_ranges();
        let is_kept = system.forall_preds().count() == 1;
        let laws = system.laws_of(&range()).len();
        assert_eq!(laws, usize::from(is_kept && law.is_some()));
        (
            system.clauses[ClauseId::from_u32(0)].body.formula.clone(),
            is_kept,
        )
    }

    fn clause(head: Atom, body: Body) -> Clause {
        Clause {
            origin: debug::origin::ClauseOrigin {
                environment: vec![],
                body: vec![],
                head: debug::origin::Entry::described(String::new()),
            },
            vars: IndexVec::new(),
            head,
            body,
            debug_info: DebugInfo::default(),
        }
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

    #[test]
    fn range_is_stated_where_an_unknown_carries_a_goal_for_it() {
        // (in(1) ⇒ 0 = 1) ⇒ p;  p ∧ in(1) ⇒ ⊥;  in(1) ⇒ ⊥
        let mut system = System::default();
        system.register_type_range(range(), None);
        let p = system.new_pred_var(vec![], DebugInfo::default());
        let p = Atom::new(p.into(), vec![]);
        let guarded = in_range(1).implies(equal(1));
        for clause in [
            clause(p.clone(), Body::new(vec![], guarded.clone())),
            clause(Atom::bottom(), Body::new(vec![p], in_range(1))),
            clause(Atom::bottom(), Body::new(vec![], in_range(1))),
        ] {
            system.clauses.push(clause);
        }
        system.drop_ranges_of_values_in_no_goal();
        let left = system.clauses.iter().map(|c| c.body.formula.clone());
        assert_eq!(
            left.collect::<Vec<_>>(),
            [guarded, in_range(1), Formula::top()]
        );
    }
}
