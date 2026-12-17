//! The facts a loop keeps from its entry about the variables it does not change.
//!
//! A loop head with a written `invariant!` has the invariant as its precondition, so without this
//! what the code before the loop established about a variable the loop never changes (a
//! `requires` of the function, the result of a call, the iterator a `for` loop started from) would
//! have to be restated in the invariant. Dafny and Boogie keep such facts by havocking only the
//! variables a loop assigns, Creusot through its Coma encoding, and Verus with
//! `loop_isolation(false)`.
//!
//! Here the facts are the conjuncts of the state on the edge into the head that name only
//! unchanged variables and the function's entry values, with no predicate variable. They are
//! conjoined to the precondition of the head and of every block of the loop that has one of its
//! own. The edge into the head checks them; the edges inside the loop assume them, as Why3 and
//! Creusot keep the variables a loop does not write. That holds because Thrust changes the value
//! of a local only at a statement on a place of it: a write, a mutable borrow, a move or a drop. A
//! write through a mutable reference taken before the loop changes the reference; the local holds
//! the value that reference leaves, which the loop does not change. A local whose type has
//! interior mutability is not taken for unchanged. A verified body cannot take or dereference a
//! raw pointer (`check_opaque_use`) and Thrust does not implement inline assembly, so neither
//! changes a local unseen; a write through a pointer by a trusted callee is outside the encoding
//! as it is without these facts. No unknown is added, and the facts hold no predicate variable,
//! so the cone of no goal grows.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use rustc_middle::mir::visit::{PlaceContext, Visitor};
use rustc_middle::mir::{self, BasicBlock, Body, Local};
use rustc_middle::ty::{TyCtxt, TypeVisitableExt};

use crate::analyze;
use crate::chc;
use crate::rty;

/// A loop whose head keeps the facts of its entry.
#[derive(Debug, Clone)]
pub struct LoopFrame {
    /// The blocks of the natural loop, the head included.
    pub blocks: HashSet<BasicBlock>,
    /// The blocks of the loop with a precondition of their own, the head first, then in order.
    pub blocks_with_precondition: Vec<BasicBlock>,
    /// The locals no block of the loop writes, mutably borrows or moves out, of a type without
    /// interior mutability or with a type parameter: a generic body changes a value of a type
    /// parameter only through trait methods, whose `&self` contracts cannot state a change.
    pub unchanged: HashSet<Local>,
    /// The heads of every loop of the function. The analysis reaches the edges back to a head
    /// after the blocks of its loop, so the clauses defining its template are not all there yet.
    pub loop_heads: Rc<HashSet<BasicBlock>>,
}

/// The loops of `body` that keep the facts of their entry, by head: each loop with a written
/// `invariant!` at its head (`written_heads`) and each loop around one, whose head carries the
/// facts to the inner one. A head entered from outside its loop by more than one edge keeps
/// none, as the facts are those of one edge.
pub fn loop_frames<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    written_heads: &HashSet<BasicBlock>,
) -> HashMap<BasicBlock, LoopFrame> {
    let typing_env = body.typing_env(tcx);
    let reachable = mir::traversal::reachable_as_bitset(body);
    let loops = natural_loops(body);
    let loop_heads = Rc::new(loops.keys().copied().collect::<HashSet<_>>());
    let framed = loops
        .iter()
        .filter(|(_, blocks)| written_heads.iter().any(|written| blocks.contains(written)));
    let mut frames = HashMap::new();
    for (head, blocks) in framed {
        let preds = &body.basic_blocks.predecessors()[*head];
        let entries = preds
            .iter()
            .filter(|&&p| reachable.contains(p) && !blocks.contains(&p));
        if entries.count() != 1 {
            continue;
        }
        let mut blocks_with_precondition: Vec<_> = blocks
            .iter()
            .copied()
            .filter(|&bb| {
                bb != *head
                    && reachable.contains(bb)
                    && !body.basic_blocks[bb].is_cleanup
                    && analyze::basic_block::needs_own_precondition(body, bb)
            })
            .collect();
        blocks_with_precondition.sort();
        blocks_with_precondition.insert(0, *head);
        let changed = changed_locals(body, blocks);
        let unchanged = body
            .local_decls
            .indices()
            .filter(|&local| {
                let ty = body.local_decls[local].ty;
                !changed.contains(&local) && (ty.has_param() || ty.is_freeze(tcx, typing_env))
            })
            .collect();
        frames.insert(
            *head,
            LoopFrame {
                blocks: blocks.clone(),
                blocks_with_precondition,
                unchanged,
                loop_heads: Rc::clone(&loop_heads),
            },
        );
    }
    frames
}

/// The natural loops of `body` by head: each target of a back edge with the blocks that reach
/// the edge without passing through the head.
fn natural_loops(body: &Body<'_>) -> HashMap<BasicBlock, HashSet<BasicBlock>> {
    // Dominance is defined only between reachable blocks; an unreachable one is never analyzed.
    let reachable = mir::traversal::reachable_as_bitset(body);
    let dominators = body.basic_blocks.dominators();
    let preds = body.basic_blocks.predecessors();
    let reachable_preds =
        |bb: BasicBlock| preds[bb].iter().copied().filter(|&p| reachable.contains(p));
    let mut loops: HashMap<BasicBlock, HashSet<BasicBlock>> = HashMap::new();
    for head in body
        .basic_blocks
        .indices()
        .filter(|&bb| reachable.contains(bb))
    {
        let mut pending: Vec<_> = reachable_preds(head)
            .filter(|&p| dominators.dominates(head, p))
            .collect();
        if pending.is_empty() {
            continue;
        }
        let blocks = loops.entry(head).or_insert_with(|| HashSet::from([head]));
        while let Some(bb) = pending.pop() {
            if blocks.insert(bb) {
                pending.extend(reachable_preds(bb));
            }
        }
    }
    loops
}

/// The locals some block of `blocks` writes, mutably borrows or moves out, as a whole or in part.
fn changed_locals(body: &Body<'_>, blocks: &HashSet<BasicBlock>) -> HashSet<Local> {
    let mut visitor = ChangedLocals::default();
    for &bb in blocks {
        visitor.visit_basic_block_data(bb, &body.basic_blocks[bb]);
    }
    visitor.changed
}

#[derive(Default)]
struct ChangedLocals {
    changed: HashSet<Local>,
}

impl<'tcx> Visitor<'tcx> for ChangedLocals {
    // The context of the place as a whole: a projection would make it `Projection` for its local,
    // which hides a move out of a part.
    fn visit_place(&mut self, place: &mir::Place<'tcx>, context: PlaceContext, _: mir::Location) {
        if context.is_mutating_use() || analyze::basic_block::is_move(context) {
            self.changed.insert(place.local);
        }
    }
}

type StateVar = rty::RefinedTypeVar<rty::FunctionParamIdx>;

/// `state` with, for each atom of a predicate variable that exactly one of `clauses` defines and
/// that does not apply itself there, the conjuncts of that clause's body without predicate
/// variables, at the atom's arguments, the clause's other variables existential: what the atom
/// holds in the least solution.
///
/// Thrust types the result of a call, a ghost value and the entry block by such a variable, so
/// the state on the edge into a loop reaches what the code before it established only through
/// them. The facts are candidates: the edge into the loop checks those it keeps as it checks any
/// precondition, so the solver has to find a solution of the variables that implies them.
pub fn with_definitions(
    mut state: rty::Refinement<rty::FunctionParamIdx>,
    clauses: &[chc::Clause],
) -> rty::Refinement<rty::FunctionParamIdx> {
    let mut definitions: HashMap<chc::PredVarId, Vec<&chc::Clause>> = HashMap::new();
    for clause in clauses {
        if let chc::Pred::Var(pred) = clause.head.pred {
            definitions.entry(pred).or_default().push(clause);
        }
    }
    let atoms: Vec<_> = state
        .body
        .atoms
        .iter()
        .filter_map(|atom| match atom.pred {
            chc::Pred::Var(pred) => match definitions.get(&pred).map(Vec::as_slice) {
                Some([clause]) if !applies(clause, pred) => Some((atom.clone(), *clause)),
                _ => None,
            },
            _ => None,
        })
        .collect();
    for (atom, clause) in atoms {
        let base = state.existentials.len();
        state.existentials.extend(clause.vars.iter().cloned());
        let var = |v: chc::TermVarIdx| {
            chc::Term::var(rty::RefinedTypeVar::Existential(
                rty::ExistentialVarIdx::from_usize(base + v.index()),
            ))
        };
        let mut body = chc::Body::top();
        for (param, arg) in clause.head.args.iter().zip(&atom.args) {
            body.push_conj(param.clone().subst_var(var).equal_to(arg.clone()));
        }
        body.push_conj(clause.body.formula.clone().subst_var(var));
        for fact in clause
            .body
            .atoms
            .iter()
            .filter(|fact| !matches!(fact.pred, chc::Pred::Var(_)))
        {
            body.push_conj(fact.clone().subst_var(var));
        }
        state.body.push_conj(body);
    }
    state
}

/// Whether `clause` applies `pred` in its body.
fn applies(clause: &chc::Clause, pred: chc::PredVarId) -> bool {
    clause
        .body
        .atoms
        .iter()
        .any(|atom| atom.pred == chc::Pred::Var(pred))
}

/// The conjuncts of `state`, a state captured over a block's parameters, that name only
/// parameters `kept` accepts, with predicate variables left out. Each existential and each other
/// parameter that an equation defines is first replaced by its definition, preferring one over
/// kept parameters, so that what `state` says of the kept parameters through the others is
/// stated of them directly. Each conjunct follows from `state`. Those `known` states already,
/// an equation in either orientation, are left out.
pub fn kept_conjuncts(
    state: rty::Refinement<rty::FunctionParamIdx>,
    kept: impl Fn(rty::FunctionParamIdx) -> bool,
    known: &[chc::Formula<StateVar>],
) -> Vec<chc::Formula<StateVar>> {
    let eliminated = |v: &StateVar| !matches!(v, rty::RefinedTypeVar::Free(idx) if kept(*idx));
    let rty::Refinement { body, .. } = state;
    let mut conjuncts: Vec<_> = body
        .atoms
        .into_iter()
        .filter(|atom| !matches!(atom.pred, chc::Pred::Var(_)))
        .map(chc::Formula::Atom)
        .chain(chc::conjuncts(&body.formula))
        .flat_map(|conjunct| decompose(conjunct, &eliminated))
        .collect();
    while let Some((i, var, definition)) = next_definition(&conjuncts, &eliminated) {
        conjuncts.remove(i);
        conjuncts = conjuncts
            .into_iter()
            .map(|conjunct| {
                conjunct.subst_var(|v| {
                    if v == var {
                        definition.clone()
                    } else {
                        chc::Term::var(v)
                    }
                })
            })
            .flat_map(|conjunct| decompose(conjunct, &eliminated))
            .collect();
    }
    let mut facts: Vec<chc::Formula<StateVar>> = Vec::new();
    for conjunct in conjuncts {
        let stated = |fact: &chc::Formula<StateVar>| {
            fact == &conjunct || flipped(fact).is_some_and(|fact| fact == conjunct)
        };
        if !conjunct.fv().any(&eliminated)
            && !conjunct.is_top()
            && !known.iter().any(stated)
            && !facts.iter().any(stated)
        {
            facts.push(conjunct);
        }
    }
    facts
}

/// `b = a` of an equation `a = b`.
fn flipped<V: Clone>(conjunct: &chc::Formula<V>) -> Option<chc::Formula<V>> {
    let (lhs, rhs) = equation(conjunct)?;
    Some(chc::Formula::Atom(chc::Atom::new(
        chc::Pred::Known(chc::KnownPred::EQUAL),
        vec![rhs.clone(), lhs.clone()],
    )))
}

/// The first of `conjuncts` that defines a variable `eliminated` accepts, with the variable and
/// its definition: one whose definition names no such variable if there is one.
fn next_definition(
    conjuncts: &[chc::Formula<StateVar>],
    eliminated: &impl Fn(&StateVar) -> bool,
) -> Option<(usize, StateVar, chc::Term<StateVar>)> {
    let definitions = || {
        conjuncts.iter().enumerate().filter_map(|(i, conjunct)| {
            definition(conjunct, eliminated).map(|(var, term)| (i, var, term))
        })
    };
    definitions()
        .find(|(_, _, term)| !term.fv().any(eliminated))
        .or_else(|| definitions().next())
}

/// The variable an equation `x = t` (or `t = x`) defines, with `t`, when `eliminated` accepts `x`
/// and `t` does not name `x`.
fn definition(
    conjunct: &chc::Formula<StateVar>,
    eliminated: &impl Fn(&StateVar) -> bool,
) -> Option<(StateVar, chc::Term<StateVar>)> {
    let (lhs, rhs) = equation(conjunct)?;
    let defines = |side: &chc::Term<StateVar>, other: &chc::Term<StateVar>| match side {
        chc::Term::Var(v) if eliminated(v) && !other.fv().any(|w| w == v) => {
            Some((*v, other.clone()))
        }
        chc::Term::Var(_)
        | chc::Term::Null
        | chc::Term::ForallDefault(_)
        | chc::Term::Bool(_)
        | chc::Term::Int(_)
        | chc::Term::String(_)
        | chc::Term::Box(_)
        | chc::Term::Mut(..)
        | chc::Term::BoxCurrent(_)
        | chc::Term::MutCurrent(_)
        | chc::Term::MutFinal(_)
        | chc::Term::App(..)
        | chc::Term::ArrayEmpty(..)
        | chc::Term::SeqEmpty(_)
        | chc::Term::Tuple(_)
        | chc::Term::TupleProj(..)
        | chc::Term::DatatypeCtor(..)
        | chc::Term::DatatypeDiscr(..)
        | chc::Term::DatatypeSelector(..)
        | chc::Term::UserDefinedFn(..)
        | chc::Term::ForallFn(..)
        | chc::Term::IntToBitVec { .. }
        | chc::Term::UserQuantifiedVar(..)
        | chc::Term::ArrayLambda(..) => None,
    };
    defines(lhs, rhs).or_else(|| defines(rhs, lhs))
}

/// The two sides of an unguarded equation.
fn equation<V>(conjunct: &chc::Formula<V>) -> Option<(&chc::Term<V>, &chc::Term<V>)> {
    let chc::Formula::Atom(atom) = conjunct else {
        return None;
    };
    if atom.guard.is_some()
        || atom.pred != chc::Pred::Known(chc::KnownPred::EQUAL)
        || atom.args.len() != 2
    {
        return None;
    }
    Some((&atom.args[0], &atom.args[1]))
}

/// Splits an equation between a box, a pair of a reference's values or a tuple and another term
/// into one equation per component, each component of the other term read by its selector, so
/// that a variable in a component is defined by an equation of its own. A definition of a
/// variable `eliminated` accepts and any other conjunct are kept as they are; `t = t` is
/// dropped.
fn decompose(
    conjunct: chc::Formula<StateVar>,
    eliminated: &impl Fn(&StateVar) -> bool,
) -> Vec<chc::Formula<StateVar>> {
    let conjunct = chc::simplify_projections(conjunct);
    let Some((lhs, rhs)) = equation(&conjunct) else {
        return vec![conjunct];
    };
    if lhs == rhs {
        return Vec::new();
    }
    if definition(&conjunct, eliminated).is_some() {
        return vec![conjunct];
    }
    let components = |built: &chc::Term<StateVar>, other: &chc::Term<StateVar>| match built {
        chc::Term::Box(inner) => Some(vec![(*inner.clone(), other.clone().box_current())]),
        chc::Term::Mut(current, last) => Some(vec![
            (*current.clone(), other.clone().mut_current()),
            (*last.clone(), other.clone().mut_final()),
        ]),
        chc::Term::Tuple(elems) => Some(
            elems
                .iter()
                .enumerate()
                .map(|(i, elem)| (elem.clone(), other.clone().tuple_proj(i)))
                .collect(),
        ),
        // A datatype constructor's fields are read under its tester, which an equation of the
        // constructor's own selectors would leave out.
        chc::Term::Null
        | chc::Term::ForallDefault(_)
        | chc::Term::Var(_)
        | chc::Term::Bool(_)
        | chc::Term::Int(_)
        | chc::Term::String(_)
        | chc::Term::BoxCurrent(_)
        | chc::Term::MutCurrent(_)
        | chc::Term::MutFinal(_)
        | chc::Term::App(..)
        | chc::Term::ArrayEmpty(..)
        | chc::Term::SeqEmpty(_)
        | chc::Term::TupleProj(..)
        | chc::Term::DatatypeCtor(..)
        | chc::Term::DatatypeDiscr(..)
        | chc::Term::DatatypeSelector(..)
        | chc::Term::UserDefinedFn(..)
        | chc::Term::ForallFn(..)
        | chc::Term::IntToBitVec { .. }
        | chc::Term::UserQuantifiedVar(..)
        | chc::Term::ArrayLambda(..) => None,
    };
    let Some(pairs) = components(lhs, rhs).or_else(|| components(rhs, lhs)) else {
        return vec![conjunct];
    };
    pairs
        .into_iter()
        .flat_map(|(a, b)| decompose(chc::Formula::Atom(a.equal_to(b)), eliminated))
        .collect()
}

/// `facts`, over the parameters of the block of type `from`, over those of the block of type
/// `to`: each parameter is the same local or entry value; a fact that names one `to` lacks is left
/// out.
pub fn facts_at_block(
    facts: &[chc::Formula<StateVar>],
    from: &crate::refine::BasicBlockType,
    to: &crate::refine::BasicBlockType,
) -> Vec<chc::Formula<StateVar>> {
    let param_at_to = |idx: rty::FunctionParamIdx| match from.param_kind(idx) {
        crate::refine::BasicBlockTypeParamKind::Local(local, _) => to.param_of_local(local),
        crate::refine::BasicBlockTypeParamKind::OuterFnParam(outer) => {
            to.param_of_outer_fn_param(outer)
        }
        _ => None,
    };
    facts
        .iter()
        .filter(|fact| {
            fact.fv().all(|v| match v {
                rty::RefinedTypeVar::Free(idx) => param_at_to(*idx).is_some(),
                _ => false,
            })
        })
        .map(|fact| {
            fact.clone().map_var(|v| match v {
                rty::RefinedTypeVar::Free(idx) => {
                    rty::RefinedTypeVar::Free(param_at_to(idx).unwrap())
                }
                v => v,
            })
        })
        .collect()
}

/// The facts of the types of `head`'s parameters (`x >= 0` of an unsigned one), which hold at
/// every block that binds them, stated of the parameters.
pub fn type_facts(head: &crate::refine::BasicBlockType) -> Vec<chc::Formula<StateVar>> {
    let mut facts = Vec::new();
    for (idx, param) in head.as_ref().params.iter_enumerated() {
        let formula = rty::RefinedType::unrefined(param.ty.clone())
            .formula()
            .body
            .formula
            .map_var(|v| match v {
                rty::RefinedTypeVar::Value => rty::RefinedTypeVar::Free(idx),
                v => v,
            });
        facts.extend(chc::conjuncts(&chc::simplify_projections(formula)));
    }
    facts
}
