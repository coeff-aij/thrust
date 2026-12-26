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
//! ([`crate::rty::ValuesOfRun`]). On the system as built, before the parts copy it:
//!
//! - A variable that a formula of the clause equates with a payload of such a value, as `x` in
//!   `forall(|x: T::Ty| result == Some(x) ==> ..)`, is in the range by that, and its atom goes.
//! - The statements go where no clause has the range in a goal among those that share an unknown with
//!   theirs. An unknown carries what is said of the values in a range from one clause to another.
//! - A statement goes where the clause states the facts from which the law of the range gives it.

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

    /// Drops the atoms of ranges that hold in their clause by what it states of payloads.
    pub(super) fn discharge_ranges_of_payloads(&mut self) {
        if self.type_ranges.is_empty() {
            return;
        }
        for clause in self.clauses.iter_mut() {
            let formula = &mut clause.body.formula;
            let mut stated = Vec::new();
            for statement in conjuncts(formula) {
                if states_ranges_only(statement, &self.type_ranges) {
                    stated.extend(PayloadInRange::of(statement));
                }
            }
            if !stated.is_empty() {
                DischargePayloads { stated }.visit_formula(formula);
            }
        }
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

    /// Drops what the clauses state of the values of their variables ([`states_ranges_only`]) where the
    /// law of the range gives it from the facts that the clause states.
    pub(super) fn drop_ranges_given_by_laws(&mut self) {
        let laws = LawsOfRanges {
            ranges: &self.type_ranges,
            laws: &self.laws,
        };
        if !laws
            .ranges
            .iter()
            .any(|range| laws.laws.contains_key(range))
        {
            return;
        }
        for clause in self.clauses.iter_mut() {
            let Body { atoms, formula } = &mut clause.body;
            let (statements, others): (Vec<_>, Vec<_>) = conjuncts(formula)
                .into_iter()
                .partition(|part| states_ranges_only(part, laws.ranges));
            if statements.is_empty() {
                continue;
            }
            let scope = Scope::default();
            let mut facts = HashSet::new();
            for part in others {
                scope.collect_facts(part, &mut facts);
            }
            for atom in atoms {
                scope.collect_facts(&Formula::Atom(atom.clone()), &mut facts);
            }
            laws.drop_statements(formula, &facts);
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

/// The conjuncts of `formula`, itself where it is no conjunction.
fn conjuncts(formula: &Formula) -> Vec<&Formula> {
    match formula {
        Formula::And(parts) => parts.iter().flat_map(conjuncts).collect(),
        _ => vec![formula],
    }
}

/// The value, the constructor and the payload where `atom` says `value = C(payload)`, on either side.
fn built_value(atom: &Atom) -> Option<(&Term, &DatatypeSymbol, &[Term])> {
    if atom.guard.is_some() || atom.pred != KnownPred::EQUAL.into() {
        return None;
    }
    let [lhs, rhs] = &atom.args[..] else {
        return None;
    };
    match (lhs, rhs) {
        (value, Term::DatatypeCtor(_, ctor, payload))
        | (Term::DatatypeCtor(_, ctor, payload), value) => Some((value, ctor, payload)),
        _ => None,
    }
}

/// That a payload of `value` is in `range`, where the value is built by `ctor`.
struct PayloadInRange {
    value: Term,
    ctor: DatatypeSymbol,
    index: usize,
    range: Pred,
}

impl PayloadInRange {
    /// What `forall p. value = C(p) => in(p)` says.
    fn of(statement: &Formula) -> Vec<Self> {
        let Formula::Forall(_, body) = statement else {
            return Vec::new();
        };
        let Formula::Implies(premise, in_ranges) = &**body else {
            return Vec::new();
        };
        let Formula::Atom(premise) = &**premise else {
            return Vec::new();
        };
        let Some((value, ctor, payload)) = built_value(premise) else {
            return Vec::new();
        };
        let mut stated = Vec::new();
        for formula in conjuncts(in_ranges) {
            let Formula::Atom(Atom { pred, args, .. }) = formula else {
                continue;
            };
            let index = payload.iter().position(|field| args[..] == [field.clone()]);
            stated.extend(index.map(|index| PayloadInRange {
                value: value.clone(),
                ctor: ctor.clone(),
                index,
                range: pred.clone(),
            }));
        }
        stated
    }

    /// Whether `atom` follows from this where one of `equations` holds.
    fn gives(&self, atom: &Atom, equations: &[Atom]) -> bool {
        atom.pred == self.range
            && atom.guard.is_none()
            && equations
                .iter()
                .filter_map(built_value)
                .any(|(value, ctor, payload)| {
                    *value == self.value
                        && *ctor == self.ctor
                        && atom.args[..] == payload[self.index..=self.index]
                })
    }
}

/// Drops the atoms that `stated` gives, by the equations that hold where they are: in the premises of
/// the same implication, or in the same conjunction.
struct DischargePayloads {
    stated: Vec<PayloadInRange>,
}

impl DischargePayloads {
    /// Drops the atoms among the conjuncts of `formula` that follow where `equations` hold.
    fn discharge(&self, formula: &mut Formula, equations: &[Atom]) {
        match formula {
            Formula::And(parts) => {
                for part in parts {
                    self.discharge(part, equations);
                }
                simplify_constants(formula);
            }
            Formula::Atom(atom)
                if self
                    .stated
                    .iter()
                    .any(|stated| stated.gives(atom, equations)) =>
            {
                *formula = Formula::top();
            }
            _ => {}
        }
    }

    /// [`Self::discharge`] of each premise of the implication `formula`.
    fn discharge_premises(&self, formula: &mut Formula, equations: &[Atom]) {
        if let Formula::Implies(premise, conclusion) = formula {
            self.discharge(premise, equations);
            self.discharge_premises(conclusion, equations);
            simplify_constants(formula);
        }
    }
}

/// The equations among the conjuncts of `formula` that say how a value is built.
fn equations_in(formula: &Formula) -> impl Iterator<Item = Atom> + '_ {
    conjuncts(formula)
        .into_iter()
        .filter_map(|part| match part {
            Formula::Atom(atom) => built_value(atom).map(|_| atom.clone()),
            _ => None,
        })
}

impl VisitMut<TermVarIdx> for DischargePayloads {
    fn visit_formula(&mut self, formula: &mut Formula) {
        walk_formula(self, formula);
        match formula {
            Formula::Implies(..) => {
                let mut equations = Vec::new();
                let mut rest = &*formula;
                while let Formula::Implies(premise, conclusion) = rest {
                    equations.extend(equations_in(premise));
                    rest = conclusion;
                }
                self.discharge_premises(formula, &equations);
            }
            Formula::And(_) => {
                let equations: Vec<_> = equations_in(formula).collect();
                self.discharge(formula, &equations);
            }
            Formula::Atom(_)
            | Formula::Not(_)
            | Formula::Or(_)
            | Formula::Exists(..)
            | Formula::Forall(..) => {}
        }
    }
}

/// What a formula says under its quantifiers and premises: a subformula with the sorts of the
/// variables and the premises around it. The variables are named by position ([`Scope`]), so that
/// facts that differ only in the names of their variables are equal.
type Fact = (Vec<Sort>, Vec<Formula>, Formula);

/// The quantifiers and the premises around a subformula.
#[derive(Clone, Default)]
struct Scope {
    /// The term that stands for each variable in a [`Fact`].
    terms: HashMap<UserQuantifiedVarId, Term>,
    sorts: Vec<Sort>,
    premises: Vec<Formula>,
}

impl Scope {
    fn under_vars(&self, vars: &[(UserQuantifiedVarId, Sort)]) -> Self {
        let mut scope = self.clone();
        for (var, sort) in vars {
            // An identifier that no formula has: a fact is only compared with others.
            let name = UserQuantifiedVarId::from_usize(0xFFFD_0000 + scope.sorts.len());
            let term = Term::UserQuantifiedVar(sort.clone(), name);
            scope.terms.insert(*var, term);
            scope.sorts.push(sort.clone());
        }
        scope
    }

    fn under_premise(&self, premise: &Formula) -> Self {
        let mut scope = self.clone();
        scope.premises.push(self.named(premise));
        scope
    }

    fn named(&self, formula: &Formula) -> Formula {
        formula.clone().subst_quantified(&self.terms)
    }

    /// Adds what `formula` says to `facts`.
    fn collect_facts(&self, formula: &Formula, facts: &mut HashSet<Fact>) {
        match formula {
            Formula::And(parts) => {
                for part in parts {
                    self.collect_facts(part, facts);
                }
            }
            Formula::Implies(premise, conclusion) => {
                self.under_premise(premise).collect_facts(conclusion, facts);
            }
            Formula::Forall(vars, body) => self.under_vars(vars).collect_facts(body, facts),
            Formula::Atom(_) | Formula::Not(_) | Formula::Or(_) | Formula::Exists(..) => {
                let said = self.named(formula);
                facts.insert((self.sorts.clone(), self.premises.clone(), said));
            }
        }
    }
}

/// The laws of a system with those of its type ranges among them.
struct LawsOfRanges<'a> {
    ranges: &'a BTreeSet<ForallPred>,
    laws: &'a BTreeMap<ForallPred, Vec<Formula>>,
}

impl LawsOfRanges<'_> {
    /// Drops the atoms that follow from `facts` in the conjuncts of `formula` that say only which
    /// ranges values are in.
    fn drop_statements(&self, formula: &mut Formula, facts: &HashSet<Fact>) {
        if states_ranges_only(formula, self.ranges) {
            self.drop_given(formula, &Scope::default(), facts);
        } else if let Formula::And(parts) = formula {
            for part in parts {
                self.drop_statements(part, facts);
            }
            simplify_constants(formula);
        }
    }

    fn drop_given(&self, statement: &mut Formula, scope: &Scope, facts: &HashSet<Fact>) {
        match statement {
            Formula::And(parts) => {
                for part in parts {
                    self.drop_given(part, scope, facts);
                }
            }
            Formula::Implies(premise, conclusion) => {
                self.drop_given(conclusion, &scope.under_premise(premise), facts);
            }
            Formula::Forall(vars, body) => self.drop_given(body, &scope.under_vars(vars), facts),
            Formula::Atom(_) if self.give(&scope.named(statement), scope, facts) => {
                *statement = Formula::top();
            }
            Formula::Atom(_) | Formula::Not(_) | Formula::Or(_) | Formula::Exists(..) => return,
        }
        simplify_constants(statement);
    }

    /// Whether a law `forall x. premise(x) => in(x)` gives the atom `said`, met in `scope`, from
    /// `facts`.
    fn give(&self, said: &Formula, scope: &Scope, facts: &HashSet<Fact>) -> bool {
        let Formula::Atom(atom) = said else {
            return false;
        };
        let laws = type_range(atom, self.ranges).and_then(|range| self.laws.get(range));
        laws.into_iter().flatten().any(|law| {
            let Formula::Forall(vars, law) = law else {
                return false;
            };
            let ([(var, _)], Formula::Implies(premise, _), [value]) =
                (&vars[..], &**law, &atom.args[..])
            else {
                return false;
            };
            let mut scope = scope.clone();
            scope.terms.insert(*var, value.clone());
            let mut needed = HashSet::new();
            scope.collect_facts(premise, &mut needed);
            needed.is_subset(facts)
        })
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
    fn range_of_a_payload_follows_from_the_range_of_the_value() {
        let sort = DatatypeSort {
            symbol: DatatypeSymbol::new("Option".into()),
            args: vec![Sort::int()],
        };
        let var = |id: u32| Term::UserQuantifiedVar(Sort::int(), id.into());
        let is_some = |value: i64, id| {
            let some = DatatypeSymbol::new("Some".into());
            let some = Term::DatatypeCtor(sort.clone(), some, vec![var(id)]);
            Formula::Atom(Term::int(value).equal_to(some))
        };
        let in_range = |id| Formula::Atom(Atom::new(range().into(), vec![var(id)]));
        let forall = |id: u32, body| Formula::forall(vec![(id.into(), Sort::int())], body);
        // ∀p. 7 = Some(p) ⇒ in(p)
        let stated = forall(0, is_some(7, 0).implies(in_range(0)));
        let discharged = |formula: Formula| {
            let mut system = System::default();
            system.register_type_range(range(), None);
            let body = Body::new(vec![], stated.clone().and(formula));
            system.clauses.push(clause(Atom::bottom(), body));
            system.discharge_ranges_of_payloads();
            system.clauses[ClauseId::from_u32(0)].body.formula.clone()
        };
        // ∀x. in(x) ⇒ 7 = Some(x) ⇒ 0 = 1, and the same of another value.
        let asked = |value| forall(1, in_range(1).implies(is_some(value, 1).implies(equal(1))));
        let settled = forall(1, is_some(7, 1).implies(equal(1)));
        assert_eq!(discharged(asked(7)), stated.clone().and(settled));
        assert_eq!(discharged(asked(8)), stated.clone().and(asked(8)));
    }

    #[test]
    fn range_follows_from_the_facts_its_law_asks_for() {
        let var = |id: u32| Term::UserQuantifiedVar(Sort::int(), id.into());
        let forall = |id: u32, body| Formula::forall(vec![(id.into(), Sort::int())], body);
        let is = |term: Term, value| Formula::Atom(term.equal_to(Term::int(value)));
        let in_range = |term| Formula::Atom(Atom::new(range().into(), vec![term]));
        // ∀x. x = 1 ∧ (∀y. y = 2 ⇒ x = 3) ⇒ in(x)
        let facts = |x: Term, y: u32| {
            let of_every = forall(y, is(var(y), 2).implies(is(x.clone(), 3)));
            is(x, 1).and(of_every)
        };
        let law = forall(0, facts(var(0), 1).implies(in_range(var(0))));
        let stated = |facts: Formula, statement: Formula| {
            let mut system = System::default();
            system.register_type_range(range(), Some(law.clone()));
            let body = Body::new(vec![], facts.and(statement));
            system.clauses.push(clause(Atom::bottom(), body));
            system.drop_ranges_given_by_laws();
            system.clauses[ClauseId::from_u32(0)].body.formula.clone()
        };
        // Of 7, whatever the name of the variable; under a quantifier that has the law's name.
        let of_seven = facts(Term::int(7), 5);
        let of_every = |id, said: Formula| forall(id, is(var(id), 4).implies(said));
        for (facts, statement) in [
            (of_seven.clone(), in_range(Term::int(7))),
            (of_every(8, facts(var(8), 9)), of_every(1, in_range(var(1)))),
        ] {
            assert_eq!(stated(facts.clone(), statement), facts);
        }
        // Of 7 where one fact is missing, and of another value.
        for (facts, statement) in [
            (is(Term::int(7), 1), in_range(Term::int(7))),
            (of_seven, in_range(Term::int(8))),
        ] {
            let both = facts.clone().and(statement.clone());
            assert_eq!(stated(facts, statement), both);
        }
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
