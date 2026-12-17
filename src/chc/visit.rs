//! A walk that changes the formulas, atoms, terms and sorts of a constraint in place.
//!
//! The walk enters formulas, atoms' guards and arguments, terms and the sorts they carry. It does
//! not enter an atom's predicate: a predicate holds no term, and the sorts it holds (the datatype
//! arguments of a matcher, the sorts of a forall predicate) are `Datatype` and `Forall` sorts,
//! which a type-parameter substitution leaves (`Sort::Param` is never constructed: a type
//! parameter's sort is `Sort::Forall`) and which no term rewrite reads. A walk that
//! changes a predicate overrides `visit_atom` and handles `atom.pred` itself, as `Unbox` does.

use super::{Atom, Body, Clause, Formula, Sort, Term, TermVarIdx};

/// A walk that changes a constraint in place, after syn's `VisitMut` and rustc's `MutVisitor`.
///
/// Each method's default descends into the node's children through the matching `walk_*`; a
/// walk overrides the kinds of node it changes and calls `walk_*` where it keeps descending. The
/// children of a node are those its kind's one-level primitives give, which list the variants.
pub(crate) trait VisitMut<V> {
    fn visit_formula(&mut self, formula: &mut Formula<V>) {
        walk_formula(self, formula);
    }

    fn visit_atom(&mut self, atom: &mut Atom<V>) {
        walk_atom(self, atom);
    }

    fn visit_term(&mut self, term: &mut Term<V>) {
        walk_term(self, term);
    }

    fn visit_sort(&mut self, sort: &mut Sort) {
        walk_sort(self, sort);
    }
}

/// An atom, then the sorts of the variables the formula binds, then the subformulas in order.
pub(crate) fn walk_formula<V, W>(visitor: &mut W, formula: &mut Formula<V>)
where
    W: VisitMut<V> + ?Sized,
{
    if let Formula::Atom(atom) = formula {
        visitor.visit_atom(atom);
    }
    for sort in formula.sorts_mut() {
        visitor.visit_sort(sort);
    }
    for subformula in formula.subformulas_mut() {
        visitor.visit_formula(subformula);
    }
}

/// The guard, then the arguments in order. The predicate is not entered (see the module doc).
pub(crate) fn walk_atom<V, W>(visitor: &mut W, atom: &mut Atom<V>)
where
    W: VisitMut<V> + ?Sized,
{
    if let Some(guard) = &mut atom.guard {
        visitor.visit_formula(guard);
    }
    for arg in &mut atom.args {
        visitor.visit_term(arg);
    }
}

/// The sorts the node carries, then the subterms in order.
pub(crate) fn walk_term<V, W>(visitor: &mut W, term: &mut Term<V>)
where
    W: VisitMut<V> + ?Sized,
{
    for sort in term.sorts_mut() {
        visitor.visit_sort(sort);
    }
    for subterm in term.subterms_mut() {
        visitor.visit_term(subterm);
    }
}

/// The sort's own children, in order: the sorts a compound sort is built of. `V` is only the
/// variable type of the visitor's trait, which a sort does not mention.
pub(crate) fn walk_sort<V, W>(visitor: &mut W, sort: &mut Sort)
where
    W: VisitMut<V> + ?Sized,
{
    for child in sort.children_mut() {
        visitor.visit_sort(child);
    }
}

/// The atoms in order, then the formula.
pub(crate) fn walk_body<V, W>(visitor: &mut W, body: &mut Body<V>)
where
    W: VisitMut<V> + ?Sized,
{
    for atom in &mut body.atoms {
        visitor.visit_atom(atom);
    }
    visitor.visit_formula(&mut body.formula);
}

/// The sorts of the variables, then the head, then the body.
pub(crate) fn walk_clause<W>(visitor: &mut W, clause: &mut Clause)
where
    W: VisitMut<TermVarIdx> + ?Sized,
{
    for sort in clause.vars.iter_mut() {
        visitor.visit_sort(sort);
    }
    visitor.visit_atom(&mut clause.head);
    walk_body(visitor, &mut clause.body);
}

/// Rewrites every term of `formula` bottom-up with `f`.
pub(crate) fn map_formula_terms<V>(
    mut formula: Formula<V>,
    f: &mut dyn FnMut(Term<V>) -> Term<V>,
) -> Formula<V> {
    MapTerms(f).visit_formula(&mut formula);
    formula
}

/// Rewrites every term bottom-up with the function.
struct MapTerms<'f, V>(&'f mut dyn FnMut(Term<V>) -> Term<V>);

impl<V> VisitMut<V> for MapTerms<'_, V> {
    fn visit_term(&mut self, term: &mut Term<V>) {
        walk_term(self, term);
        *term = (self.0)(std::mem::replace(term, Term::Null));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chc::{DatatypeSymbol, MatcherPred, Pred};

    struct CountSorts(usize);

    impl<V> VisitMut<V> for CountSorts {
        fn visit_sort(&mut self, sort: &mut Sort) {
            self.0 += 1;
            walk_sort::<V, _>(self, sort);
        }
    }

    /// The sorts of an atom's predicate are not visited, only those of its arguments: the
    /// argument that carries a sort is reached (the control), the predicate's is not.
    #[test]
    fn walk_atom_visits_argument_sorts_and_leaves_the_predicate_alone() {
        let matcher = MatcherPred::new(DatatypeSymbol::new("d".into()), vec![Sort::int()]);
        let mut atom: Atom<TermVarIdx> = Atom::new(Pred::Matcher(matcher), vec![Term::Null]);
        let mut count = CountSorts(0);
        VisitMut::<TermVarIdx>::visit_atom(&mut count, &mut atom);
        assert_eq!(count.0, 0);

        atom.args = vec![Term::SeqEmpty(Sort::int())];
        VisitMut::<TermVarIdx>::visit_atom(&mut count, &mut atom);
        assert_eq!(count.0, 1);
    }
}
