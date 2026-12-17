//! The system a refutation is asked of: each clause tagged and each goal marked, so that the
//! refutation names the clauses it applies and the goal it refutes.

use super::*;

impl System {
    /// Gives each clause a nullary predicate variable of its own as a premise, made true by a
    /// fact: `t ⇐ true` and `head ⇐ t ∧ body`, which the system is satisfiable with exactly when
    /// it is without. A refutation then shows, at each step, the clause the step applies. Returns
    /// the tags with their clauses.
    pub(super) fn tag_clauses(&mut self) -> Vec<(PredVarId, ClauseId)> {
        let ids: Vec<ClauseId> = self.clauses.indices().collect();
        let mut tags = Vec::new();
        for id in ids {
            let tag = self.new_pred_var(PredSig::new(), DebugInfo::default());
            self.clauses[id]
                .body
                .atoms
                .push(Atom::new(tag.into(), vec![]));
            self.clauses.push(Clause {
                origin: debug::origin::ClauseOrigin {
                    environment: Vec::new(),
                    body: Vec::new(),
                    head: debug::origin::Entry::described("tag of a clause".to_owned()),
                },
                vars: IndexVec::new(),
                head: Atom::new(tag.into(), vec![]),
                body: Body::new(Vec::new(), Formula::top()),
                debug_info: DebugInfo::default(),
            });
            tags.push((tag, id));
        }
        tags
    }

    /// Gives each goal (a clause whose head is no predicate variable: `false`, or a formula the
    /// clause checks) a predicate variable of its own over the goal's variables between its body
    /// and `false`, which the system is satisfiable with exactly when it is without:
    /// `g(x) ⇐ body ∧ ¬head` and `false ⇐ g(x)`. A refutation then derives the marker of the
    /// goal it refutes, at the values of its variables. Returns the markers with their goals.
    pub(super) fn mark_goals(&mut self) -> Vec<(PredVarId, ClauseId)> {
        let goals: Vec<ClauseId> = self
            .clauses
            .iter_enumerated()
            .filter(|(_, clause)| {
                !matches!(clause.head.pred, Pred::Var(_)) && !clause.head.is_top()
            })
            .map(|(id, _)| id)
            .collect();
        let mut markers = Vec::new();
        for id in goals {
            // The marker takes the goal's variables, so that the refutation's last fact gives the
            // values they have where the goal fails.
            let vars = self.clauses[id].vars.clone();
            let args: Vec<Term> = vars.indices().map(Term::Var).collect();
            let marker = self.new_pred_var(vars.raw.clone(), DebugInfo::default());
            let clause = &mut self.clauses[id];
            let marked = Atom::new(marker.into(), args.clone());
            let head = std::mem::replace(&mut clause.head, marked);
            if !head.is_bottom() {
                clause.body.formula.push_conj(Formula::Atom(head).not());
            }
            self.clauses.push(Clause {
                origin: debug::origin::ClauseOrigin {
                    environment: Vec::new(),
                    body: Vec::new(),
                    head: debug::origin::Entry::described("marker of a goal".to_owned()),
                },
                vars,
                head: Atom::bottom(),
                body: Body::new(vec![Atom::new(marker.into(), args)], Formula::top()),
                debug_info: DebugInfo::default(),
            });
            markers.push((marker, id));
        }
        markers
    }
}
