//! An optimization that writes a clause without the variables its premise defines.
//!
//! A clause has a variable for each binding and each existential of the environment it was made in,
//! so most of its variables are temporaries that a top-level conjunct `x = t` of the premise
//! defines. By the one-point rule, `∀x. x = t ∧ φ ⇒ ψ` is `φ[t/x] ⇒ ψ[t/x]` when `x` does not
//! occur in `t`: every function is total and every sort has a value. An equality between two
//! applications of one constructor says that their arguments are equal, and defines variables in
//! turn. Only an equality without a guard defines a variable; the terms are substituted into
//! guards and under quantifiers as well, where nothing is captured, since a variable a formula
//! binds is no variable of the clause ([`Term::UserQuantifiedVar`]). Each clause therefore stays
//! equivalent, under every interpretation of what it applies.
//!
//! - A variable keeps its name when its definition, written out, has more than
//!   [`MAX_WRITTEN_SIZE`] nodes, as in Grigore, "The Design and Algorithms of a Verification
//!   Condition Generator", 2010, §5.4: definitions that use one another twice would otherwise grow
//!   a clause exponentially, and a long chain of them would nest a term too deep to read.
//! - A clause that would no longer apply some universal function or definition is left as it is: the
//!   solver takes a function's law as a premise of the clauses that apply it, and an unknown's
//!   dependencies are read from them ([`System::compute_dependency`]).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::*;
use crate::chc::visit::walk_body;

/// The nodes of the largest term written in place of a variable.
const MAX_WRITTEN_SIZE: usize = 32;

/// The nodes of the largest term built where a term is only a hint or a comment.
const MAX_HINT_SIZE: usize = 256;

impl System {
    /// Writes each clause without the variables its premise defines. Run on the unboxed system,
    /// where the sides of an equality have one sort. The clauses that say nothing, among them
    /// those outside a part, are not in the query.
    pub(super) fn omit_defined_vars(&mut self) {
        for clause in self.clauses.iter_mut().filter(|clause| !clause.is_nop()) {
            let shorter = without_defined_vars(clause.clone());
            if applies_all_of(&shorter, clause) {
                *clause = shorter;
            }
        }
    }
}

/// Whether `clause` applies every universal function and definition `original` does.
fn applies_all_of(clause: &Clause, original: &Clause) -> bool {
    fn atoms(clause: &Clause) -> impl Iterator<Item = &Atom> {
        clause.body.iter_atoms().chain([&clause.head])
    }
    let universal: HashSet<&ForallPred> = forall_in(atoms(clause)).into_iter().collect();
    let defined: HashSet<&UserDefinedPred> = user_defined_in(atoms(clause)).into_iter().collect();
    forall_in(atoms(original))
        .iter()
        .all(|f| universal.contains(f))
        && user_defined_in(atoms(original))
            .iter()
            .all(|f| defined.contains(f))
}

fn without_defined_vars(clause: Clause) -> Clause {
    let Clause {
        mut origin,
        vars,
        mut head,
        body,
        debug_info,
    } = clause;
    let (atoms, known): (Vec<Atom>, Vec<Atom>) = body
        .atoms
        .into_iter()
        .partition(|atom| matches!(atom.pred, Pred::Var(_)));
    let facts = known
        .into_iter()
        .map(Formula::Atom)
        .chain(conjuncts(&body.formula));
    let (mut definitions, premises) = Definitions::of(facts);
    let mut body = Body::new(atoms, Formula::And(premises));
    for equality in definitions.split_off_large(occurring_vars(&head, &body)) {
        body.formula.push_conj(equality);
    }

    definitions.visit_atom(&mut head);
    walk_body(&mut definitions, &mut body);
    if let Formula::And(premises) = &mut body.formula {
        let mut stated = HashSet::new();
        premises.retain(|premise| !is_reflexive(premise) && stated.insert(premise.clone()));
    }
    body.simplify();

    let left = occurring_vars(&head, &body);
    let numbers: HashMap<TermVarIdx, TermVarIdx> = left
        .iter()
        .enumerate()
        .map(|(number, v)| (*v, TermVarIdx::from_usize(number)))
        .collect();
    origin.rewrite_mapped_terms(|term| {
        let term = definitions
            .is_small(&term)
            .then(|| definitions.resolve(term))?;
        let in_clause = term.fv().all(|v| left.contains(v));
        in_clause.then(|| term.map_var(|v| numbers[&v]))
    });
    Clause {
        origin,
        vars: left.iter().map(|v| vars[*v].clone()).collect(),
        head: head.map_var(|v| numbers[&v]),
        body: body.map_var(|v| numbers[&v]),
        debug_info,
    }
}

fn occurring_vars(head: &Atom, body: &Body) -> BTreeSet<TermVarIdx> {
    let in_atoms = body.atoms.iter().flat_map(Atom::fv);
    let in_body = in_atoms.chain(body.formula.fv());
    head.fv().chain(in_body).copied().collect()
}

/// Variables with the terms a premise equates them with. No variable is reached from its own
/// definition, so that resolving them ends.
#[derive(Default)]
pub(super) struct Definitions {
    terms: BTreeMap<TermVarIdx, Term>,
    /// The variables whose definitions mention a variable.
    users: HashMap<TermVarIdx, Vec<TermVarIdx>>,
}

impl Definitions {
    /// The definitions among `facts`, and the facts that are left.
    pub(super) fn of(facts: impl IntoIterator<Item = Formula>) -> (Self, Vec<Formula>) {
        let mut definitions = Definitions::default();
        let mut rest = Vec::new();
        for fact in facts {
            match equality_sides(&fact) {
                Some((a, b)) => rest.extend(definitions.equate(a.clone(), b.clone())),
                None => rest.push(fact),
            }
        }
        (definitions, rest)
    }

    /// Reads `a = b` as definitions as far as it can, and gives the equalities left of it.
    fn equate(&mut self, a: Term, b: Term) -> Vec<Formula> {
        let arguments = match (self.expose(a), self.expose(b)) {
            (a, b) if a == b => return Vec::new(),
            (Term::Var(x), t) | (t, Term::Var(x)) if !self.reaches(&t, x) => {
                for v in t.fv() {
                    self.users.entry(*v).or_default().push(x);
                }
                self.terms.insert(x, t);
                return Vec::new();
            }
            (Term::Mut(a, b), Term::Mut(c, d)) => vec![(*a, *c), (*b, *d)],
            (Term::Tuple(xs), Term::Tuple(ys)) if xs.len() == ys.len() => {
                xs.into_iter().zip(ys).collect()
            }
            (Term::DatatypeCtor(_, c, xs), Term::DatatypeCtor(_, d, ys)) if c == d => {
                xs.into_iter().zip(ys).collect()
            }
            (a, b) => return vec![Formula::Atom(a.equal_to(b))],
        };
        arguments
            .into_iter()
            .flat_map(|(x, y)| self.equate(x, y))
            .collect()
    }

    /// `t` with a defined variable, or a projection of a constructor, at its root replaced by the
    /// term it is.
    fn expose(&self, t: Term) -> Term {
        match t {
            Term::Var(x) => match self.terms.get(&x) {
                Some(definition) => self.expose(definition.clone()),
                None => t,
            },
            Term::BoxCurrent(_)
            | Term::MutCurrent(_)
            | Term::MutFinal(_)
            | Term::TupleProj(..)
            | Term::DatatypeSelector(..) => {
                let t = t.map_subterms(|t| self.expose(t));
                match projected(&t) {
                    Some(component) => self.expose(component.clone()),
                    None => t,
                }
            }
            t => t,
        }
    }

    /// Whether `x` occurs in `t`, resolved. A premise mostly defines a variable before those that
    /// use it, so few definitions reach `x` yet, whereas `t` may stand on a long chain of them.
    fn reaches(&self, t: &Term, x: TermVarIdx) -> bool {
        let in_t: HashSet<TermVarIdx> = t.fv().copied().collect();
        let mut seen = HashSet::from([x]);
        let mut pending = vec![x];
        while let Some(v) = pending.pop() {
            if in_t.contains(&v) {
                return true;
            }
            let users = self.users.get(&v).into_iter().flatten().copied();
            pending.extend(users.filter(|user| seen.insert(*user)));
        }
        false
    }

    /// Takes out, as equalities, the definitions `used` needs that resolve to a term larger than
    /// [`MAX_WRITTEN_SIZE`]: their variables keep their names. A variable is decided after those
    /// its definition uses.
    fn split_off_large(&mut self, used: BTreeSet<TermVarIdx>) -> Vec<Formula> {
        let mut sizes: HashMap<TermVarIdx, usize> = HashMap::new();
        let mut equalities = Vec::new();
        for x in self.needed_by(used) {
            let resolved_size = size(&self.terms[&x], &sizes);
            if resolved_size <= MAX_WRITTEN_SIZE {
                sizes.insert(x, resolved_size);
            } else if let Some(definition) = self.terms.remove(&x) {
                equalities.push(Formula::Atom(Term::var(x).equal_to(definition)));
            }
        }
        equalities
    }

    /// The defined variables among `used` and in the definitions of those, each after the ones its
    /// own definition uses.
    fn needed_by(&self, used: BTreeSet<TermVarIdx>) -> Vec<TermVarIdx> {
        fn visit(
            definitions: &Definitions,
            x: TermVarIdx,
            seen: &mut HashSet<TermVarIdx>,
            order: &mut Vec<TermVarIdx>,
        ) {
            let Some(definition) = definitions.terms.get(&x).filter(|_| seen.insert(x)) else {
                return;
            };
            for v in definition.fv() {
                visit(definitions, *v, seen, order);
            }
            order.push(x);
        }
        let (mut seen, mut order) = (HashSet::new(), Vec::new());
        for x in used {
            visit(self, x, &mut seen, &mut order);
        }
        order
    }

    /// `t` with every defined variable replaced by its resolved definition and every projection
    /// of a constructor by the component.
    pub(super) fn resolve(&self, t: Term) -> Term {
        match t {
            Term::Var(x) => match self.terms.get(&x) {
                Some(definition) => self.resolve(definition.clone()),
                None => t,
            },
            t => simplify_term(t.map_subterms(|t| self.resolve(t))),
        }
    }

    /// Whether `t` is resolved through at most [`MAX_HINT_SIZE`] nodes.
    pub(super) fn is_small(&self, t: &Term) -> bool {
        fn visit(definitions: &Definitions, t: &Term, budget: &mut usize) -> bool {
            let Some(left) = budget.checked_sub(1) else {
                return false;
            };
            *budget = left;
            let definition = t.as_var().and_then(|x| definitions.terms.get(x));
            definition
                .into_iter()
                .chain(t.subterms())
                .all(|t| visit(definitions, t, budget))
        }
        visit(self, t, &mut { MAX_HINT_SIZE })
    }
}

/// Resolves every term of a constraint.
impl VisitMut<TermVarIdx> for Definitions {
    fn visit_term(&mut self, term: &mut Term) {
        *term = self.resolve(std::mem::replace(term, Term::Null));
    }
}

/// The nodes of `t`, a variable counted by its size in `sizes`, if it has one.
fn size(t: &Term, sizes: &HashMap<TermVarIdx, usize>) -> usize {
    if let Some(size) = t.as_var().and_then(|v| sizes.get(v)) {
        return *size;
    }
    let subterms = t.subterms();
    1 + subterms.into_iter().map(|t| size(t, sizes)).sum::<usize>()
}

/// The component `t` takes, if it is a projection of a constructor.
fn projected(t: &Term) -> Option<&Term> {
    match t {
        Term::BoxCurrent(t) => match &**t {
            Term::Box(inner) => Some(inner),
            _ => None,
        },
        Term::MutCurrent(t) => match &**t {
            Term::Mut(current, _) => Some(current),
            _ => None,
        },
        Term::MutFinal(t) => match &**t {
            Term::Mut(_, final_) => Some(final_),
            _ => None,
        },
        Term::TupleProj(t, i) => match &**t {
            Term::Tuple(ts) => ts.get(*i),
            _ => None,
        },
        Term::DatatypeSelector(selector, t) => match &**t {
            Term::DatatypeCtor(_, ctor, args) if *ctor == selector.ctor => args.get(selector.index),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn simplify_term(t: Term) -> Term {
    projected(&t).cloned().unwrap_or(t)
}

/// The sides of an equality that holds without a guard.
pub(super) fn equality_sides(f: &Formula) -> Option<(&Term, &Term)> {
    let Formula::Atom(atom) = f else {
        return None;
    };
    if atom.guard.is_some() || atom.pred != Pred::Known(KnownPred::EQUAL) {
        return None;
    }
    let [a, b] = atom.args.as_slice() else {
        return None;
    };
    Some((a, b))
}

fn is_reflexive(f: &Formula) -> bool {
    equality_sides(f).is_some_and(|(a, b)| a == b)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn v(i: usize) -> Term {
        Term::var(i.into())
    }

    fn eq(a: Term, b: Term) -> Formula {
        a.equal_to(b).into()
    }

    fn at_least(a: Term, b: Term) -> Formula {
        Atom::new(KnownPred::GREATER_THAN_OR_EQUAL.into(), vec![a, b]).into()
    }

    fn unknown() -> Pred {
        PredVarId::from(0usize).into()
    }

    /// The clause over `sorts` with the conjunction of `facts` as its premise, whose origin maps
    /// a name to each variable.
    fn clause(sorts: Vec<Sort>, facts: Vec<Formula>, head: Atom) -> Clause {
        let mut names = debug::origin::Entry::described("test".to_owned());
        for i in 0..sorts.len() {
            names.add_var_mapping(i, i.into());
        }
        Clause {
            origin: debug::origin::ClauseOrigin {
                environment: Vec::new(),
                body: Vec::new(),
                head: names,
            },
            vars: sorts.into_iter().collect(),
            head,
            body: Formula::And(facts).into(),
            debug_info: DebugInfo::default(),
        }
    }

    fn ints(n: usize) -> Vec<Sort> {
        vec![Sort::int(); n]
    }

    #[track_caller]
    fn assert_same(clause: &Clause, sorts: Vec<Sort>, facts: Vec<Formula>, head: Atom) {
        let mut formula = Formula::And(facts);
        formula.simplify();
        assert_eq!(clause.vars.raw, sorts);
        assert_eq!(clause.body, formula.into());
        assert_eq!(clause.head, head);
    }

    #[test]
    fn writes_a_definition_where_its_variable_is_used() {
        // v1 = v0 + 1 ∧ v2 = v1 ∧ v2 >= 0 ⇒ p(v1)
        let shorter = without_defined_vars(clause(
            ints(3),
            vec![
                eq(v(1), v(0).add(Term::int(1))),
                eq(v(2), v(1)),
                at_least(v(2), Term::int(0)),
            ],
            Atom::new(unknown(), vec![v(1)]),
        ));
        let sum = || v(0).add(Term::int(1));
        assert_same(
            &shorter,
            ints(1),
            vec![at_least(sum(), Term::int(0))],
            Atom::new(unknown(), vec![sum()]),
        );
        let names: Vec<String> = shorter
            .origin
            .head
            .mappings()
            .iter()
            .map(|mapping| mapping.to_string())
            .collect();
        assert_eq!(names, ["0 -> v0", "1 -> v0 + 1", "2 -> v0 + 1"]);
    }

    #[test]
    fn keeps_a_variable_its_equality_does_not_define() {
        let cyclic = vec![
            eq(v(0), v(0).mul(v(1))),
            eq(v(1), v(2).add(Term::int(1))),
            eq(v(2), v(1).mul(Term::int(2))),
        ];
        let shorter = without_defined_vars(clause(ints(3), cyclic, Atom::bottom()));
        // v1 is defined by v2, and v2 then occurs in the term it is equated with; v0 in its own.
        let v1 = || v(1).add(Term::int(1));
        assert_same(
            &shorter,
            ints(2),
            vec![eq(v(0), v(0).mul(v1())), eq(v(1), v1().mul(Term::int(2)))],
            Atom::bottom(),
        );
    }

    #[test]
    fn an_equality_defines_only_as_an_unguarded_conjunct() {
        let holds = || at_least(v(1), Term::int(0));
        let guarded = Atom::with_guard(holds(), KnownPred::EQUAL.into(), vec![v(0), v(1)]);
        let facts = || {
            vec![
                guarded.clone().into(),
                eq(v(0), v(1)).not(),
                eq(v(0), v(1)).or(holds()),
                holds().implies(eq(v(0), v(1))),
                Formula::exists(vec![], eq(v(0), v(1))),
            ]
        };
        let head = || Atom::new(unknown(), vec![v(0)]);
        let shorter = without_defined_vars(clause(ints(2), facts(), head()));
        assert_same(&shorter, ints(2), facts(), head());
    }

    #[test]
    fn writes_a_definition_into_guards() {
        let guarded = |t: Term| Atom::with_guard(at_least(t, Term::int(0)), unknown(), vec![v(0)]);
        let mut original = clause(ints(2), vec![eq(v(1), v(0).neg())], guarded(v(1)));
        original.body.atoms.push(guarded(v(1)));
        let shorter = without_defined_vars(original);
        assert_eq!(shorter.vars.raw, ints(1));
        assert_eq!(shorter.body, guarded(v(0).neg()).into());
        assert_eq!(shorter.head, guarded(v(0).neg()));
    }

    /// The variable the definition binds and the one bound around its use are one, as when one
    /// annotation is used twice; each occurrence still belongs to the binder it had.
    #[test]
    fn writes_a_definition_under_a_quantifier() {
        let q = UserQuantifiedVarId::from(0usize);
        let bound = || Term::UserQuantifiedVar(Sort::int(), q);
        let array = || {
            let element = v(0).add(bound());
            Term::ArrayLambda(q, Sort::int(), Box::new(element))
        };
        let forall =
            |t: Term| Formula::forall(vec![(q, Sort::int())], at_least(t.select(bound()), bound()));
        let shorter = without_defined_vars(clause(
            vec![Sort::int(), Sort::array(Sort::int(), Sort::int())],
            vec![eq(v(1), array()), forall(v(1))],
            Atom::bottom(),
        ));
        assert_eq!(shorter.vars.raw, ints(1));
        assert_eq!(shorter.body, forall(array()).into());
    }

    #[test]
    fn equal_constructors_have_equal_arguments() {
        let sort = Sort::mut_(Sort::int());
        // v0 = <v1, v2> ∧ v0 = <v3, v4> ∧ (v5, v6) = (current v0, final v0) ⇒ p(v5, v6)
        let shorter = without_defined_vars(clause(
            [vec![sort], ints(6)].concat(),
            vec![
                eq(v(0), Term::mut_(v(1), v(2))),
                eq(v(0), Term::mut_(v(3), v(4))),
                eq(
                    Term::tuple(vec![v(5), v(6)]),
                    Term::tuple(vec![v(0).mut_current(), v(0).mut_final()]),
                ),
            ],
            Atom::new(unknown(), vec![v(5), v(6)]),
        ));
        assert_same(
            &shorter,
            ints(2),
            vec![],
            Atom::new(unknown(), vec![v(0), v(1)]),
        );
    }

    #[test]
    fn different_constructors_stay_equated() {
        let symbol = |name: &str| DatatypeSymbol::new(name.to_owned());
        let sort = DatatypeSort::new(symbol("option"), vec![]);
        let some = |t| Term::DatatypeCtor(sort.clone(), symbol("some"), vec![t]);
        let none = || Term::DatatypeCtor(sort.clone(), symbol("none"), vec![]);
        let shorter = without_defined_vars(clause(
            ints(2),
            vec![eq(some(v(0)), some(v(1))), eq(some(v(0)), none())],
            Atom::bottom(),
        ));
        assert_same(
            &shorter,
            ints(1),
            vec![eq(some(v(0)), none())],
            Atom::bottom(),
        );
    }

    #[test]
    fn a_unit_variable_is_its_value() {
        let shorter = without_defined_vars(clause(
            vec![Sort::null(), Sort::tuple(vec![])],
            vec![eq(v(0), Term::null()), eq(Term::tuple(vec![]), v(1))],
            Atom::new(unknown(), vec![v(0), v(1)]),
        ));
        assert_same(
            &shorter,
            vec![],
            vec![],
            Atom::new(unknown(), vec![Term::null(), Term::tuple(vec![])]),
        );
    }

    /// Each variable is twice the one before: written out, the last is a sum of 2^64 terms.
    #[test]
    fn a_shared_definition_keeps_its_name_where_the_clause_would_grow() {
        let n = 64;
        let sorts = ints(n + 1);
        let facts: Vec<Formula> = (1..=n).map(|i| eq(v(i), v(i - 1).add(v(i - 1)))).collect();
        let head = Atom::new(unknown(), vec![v(n)]);
        let shorter = without_defined_vars(clause(sorts.clone(), facts.clone(), head));
        let atoms = shorter.body.iter_atoms().chain([&shorter.head]);
        let written = atoms.flat_map(|atom| &atom.args);
        assert!(shorter.vars.len() < n / 2);
        assert!(written.map(|t| size(t, &HashMap::new())).max() <= Some(2 * MAX_WRITTEN_SIZE + 1));

        // Used by nothing, the definitions go, with no term built for them.
        let unused = without_defined_vars(clause(sorts, facts, Atom::bottom()));
        assert_same(&unused, vec![], vec![], Atom::bottom());
    }

    /// Parts are written by threads of their own, whose stacks are small.
    #[test]
    fn a_long_chain_of_definitions_is_written_in_steps() {
        let n = 2000;
        let facts = (1..=n)
            .map(|i| eq(v(i), v(i - 1).add(Term::int(1))))
            .collect();
        let long = clause(ints(n + 1), facts, Atom::new(unknown(), vec![v(n)]));
        let shorter = std::thread::spawn(move || without_defined_vars(long).vars.len());
        assert!(shorter.join().unwrap() < n / 10);
    }

    /// `f(v0)` is used by nothing, but the law of `f` is a premise only of a clause applying it.
    #[test]
    fn a_clause_keeps_applying_a_universal_function() {
        let f = ForallPred::function(
            "f".to_owned(),
            String::new(),
            vec![],
            vec![Sort::int()],
            Sort::int(),
        );
        let applied = |x: usize| {
            let result = Term::ForallFn(f.clone(), vec![v(0)]);
            clause(
                ints(3),
                vec![eq(v(1), result), eq(v(2), v(0))],
                Atom::new(unknown(), vec![v(x)]),
            )
        };
        let mut system = System::default();
        let dropped = system.push_clause(applied(2)).unwrap();
        let used = system.push_clause(applied(1)).unwrap();
        system.omit_defined_vars();
        assert_eq!(system.clauses[dropped].vars.len(), 3);
        assert_eq!(system.clauses[used].vars.len(), 1);
    }
}
