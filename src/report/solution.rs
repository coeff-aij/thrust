//! The solver's model applied to the templates: the interpretation of each predicate variable,
//! and each template with its predicate variables replaced by theirs.

use std::collections::{HashMap, HashSet};

use crate::chc;

use super::formula::{self, map_atoms, show, Formula, Name, Term};
use crate::chc::answer::{self, Symbols};
use crate::chc::sexp::Sexp;

use super::sites::{Names, Site, SiteParam};

/// The solver's interpretation of a predicate variable.
pub(super) type Interpretation = answer::Definition<Name>;

/// The solver's interpretation of each predicate variable the report names.
pub(super) struct Solution {
    by_pred: HashMap<chc::PredVarId, Interpretation>,
    /// Whether it is that of some parts of the system only (`THRUST_SPLIT`).
    partial: bool,
    /// Why the unknowns of a part solved but not solved again for its model have none.
    unanswered: HashMap<chc::PredVarId, String>,
}

/// Why an unknown that only parts lacking a clause deriving it interpret has no solution.
const PART_LACKS_DERIVATION: &str =
    "no solution shown: each part solved that interprets it lacks a constraint deriving it";

/// Why a site of a refuted part has no solution.
const REFUTED_PART: &str = "no solution: the part of the constraints over it is refuted";

impl Solution {
    /// The interpretations of `model`, simplified by `z3`, which `run` runs (see
    /// [`super::simplify`]).
    pub(super) fn new(
        model: &Sexp,
        query: &str,
        symbols: &Symbols,
        names: &Names,
        run: impl Fn(&str) -> Option<String>,
    ) -> Self {
        let mut model = answer::definitions(model, symbols, Name::new);
        // Only the predicate variables the report names are shown. A solver may define others in
        // its model, such as those its preprocessing made.
        model.retain(|name, _| {
            symbols
                .pred(name)
                .is_some_and(|pred| names.preds.contains_key(&pred))
        });
        super::simplify::simplify(&mut model, query, symbols, run);
        let by_pred = model
            .into_iter()
            .map(|(name, interpretation)| (symbols.pred(&name).unwrap(), interpretation))
            .collect();
        Solution {
            by_pred,
            partial: false,
            unanswered: HashMap::new(),
        }
    }

    /// The solution of the parts each of `answers` solved, from those with a model, each read
    /// over its `symbols`; or why there is none, from the first. With `THRUST_SPLIT`, `asked`
    /// gives the parts of `system` the answers are of. `models_map_back` says whether a model of
    /// a query is one of the system ([`chc::passes::Options::models_map_back`]).
    pub(super) fn of_parts(
        answers: &[chc::Answer],
        asked: &[super::Asked],
        system: &chc::System,
        symbols: &[Symbols],
        names: &Names,
        models_map_back: bool,
    ) -> Result<Self, String> {
        // Whichever solver gave the model, `z3` simplifies it.
        let config = chc::Config::z3_in_place_of_solver();
        let deriving = system.deriving_clauses();
        let mut left_out = Vec::new();
        let solutions: Vec<Solution> = answers
            .iter()
            .zip(symbols)
            .enumerate()
            .filter_map(|(i, (answer, symbols))| {
                let (None, Some(model)) =
                    (solution_unavailable(answer, models_map_back), &answer.model)
                else {
                    return None;
                };
                let query = answer.query.as_deref().unwrap_or_default();
                let mut solution = Solution::new(model, query, symbols, names, |script| {
                    config.run_script(script)
                });
                // A part that lacks a clause deriving an unknown (a cone of
                // `THRUST_SPLIT_GOALS` with the unknown only in a head position) need not
                // interpret it as a model of the system does.
                if let Some(asked) = asked.get(i) {
                    let held: HashSet<chc::ClauseId> = asked.clauses.iter().copied().collect();
                    solution.by_pred.retain(|p, _| {
                        let whole = deriving.get(p).is_none_or(|cs| cs.is_subset(&held));
                        if !whole {
                            left_out.push(*p);
                        }
                        whole
                    });
                }
                Some(solution)
            })
            .collect();
        let mut solutions = solutions.into_iter();
        let first = solutions.next();
        let all_sat = answers.iter().all(|answer| answer.result.is_ok());
        if first.is_none() && (asked.is_empty() || all_sat) {
            let why = solution_unavailable(&answers[0], models_map_back);
            return Err(why.unwrap_or_else(|| "the solver gave none".to_owned()));
        }
        let mut solution = first.unwrap_or(Solution {
            by_pred: HashMap::new(),
            partial: true,
            unanswered: HashMap::new(),
        });
        // A predicate variable in several parts (the cones of `THRUST_SPLIT_GOALS`) is
        // interpreted by the conjunction of theirs, a model of the system (see `chc::passes::cones`).
        for other in solutions {
            for (pred, interpretation) in other.by_pred {
                match solution.by_pred.entry(pred) {
                    std::collections::hash_map::Entry::Vacant(entry) => {
                        entry.insert(interpretation);
                    }
                    std::collections::hash_map::Entry::Occupied(mut entry) => {
                        let both = entry.get_mut();
                        let args: Vec<Term> = both.params.iter().cloned().map(Term::Var).collect();
                        let other = interpretation.apply(&args);
                        if other != both.body {
                            both.body = formula::and(vec![both.body.clone(), other]);
                        }
                    }
                }
            }
        }
        solution.partial = !asked.is_empty();
        for p in left_out {
            if !solution.by_pred.contains_key(&p) {
                solution
                    .unanswered
                    .insert(p, PART_LACKS_DERIVATION.to_owned());
            }
        }
        for (answer, asked) in answers.iter().zip(asked) {
            if asked.refuted {
                continue;
            }
            let why = match solution_unavailable(answer, models_map_back) {
                None => continue,
                Some(why) if answer.result.is_ok() => format!("no solution: {why}"),
                Some(_) => format!(
                    "no solution: the second run, asked for a model, gave none ({})",
                    chc::verdict(&answer.result)
                ),
            };
            for p in system.pred_vars_of(&asked.clauses) {
                solution.unanswered.insert(p, why.clone());
            }
        }
        Ok(solution)
    }

    /// Why `site` has no solution, if it has none.
    pub(super) fn unsolved(&self, site: &Site) -> Option<&str> {
        if self.solves(site) {
            return None;
        }
        let unanswered = site.preds.iter().find_map(|p| self.unanswered.get(p));
        Some(unanswered.map_or(REFUTED_PART, String::as_str))
    }

    /// Whether the solution covers `site`: not when it is that of other parts only.
    pub(super) fn solves(&self, site: &Site) -> bool {
        !self.partial || site.preds.iter().any(|p| self.interprets(*p))
    }

    /// Whether the solver interprets `p`: not when the query leaves it out (see
    /// `crate::chc::passes::prune`).
    pub(super) fn interprets(&self, p: chc::PredVarId) -> bool {
        self.by_pred.contains_key(&p)
    }

    /// `f` with each predicate variable replaced by its interpretation.
    pub(super) fn apply(&self, f: &Formula) -> Formula {
        map_atoms(f.clone(), &|atom| {
            let chc::Pred::Var(p) = atom.pred else {
                return atom.into();
            };
            let Some(interpretation) = self.by_pred.get(&p) else {
                return atom.into();
            };
            let applied = interpretation.apply(&atom.args);
            match atom.guard {
                Some(guard) => guard.implies(applied),
                None => applied,
            }
        })
    }

    /// `name args := body` for each predicate variable of `site`.
    pub(super) fn lines(&self, site: &Site, names: &Names) -> Vec<String> {
        site.preds
            .iter()
            .filter_map(|p| Some((*p, names.preds.get(p)?)))
            .map(|(p, info)| {
                let unique =
                    |a: &String| info.args.iter().filter(|b| b.as_ref() == Some(a)).count() == 1;
                let shown: Vec<Term> = info
                    .args
                    .iter()
                    .enumerate()
                    .map(|(k, a)| match a {
                        Some(a) if unique(a) => Term::Var(Name::new(a)),
                        _ => Term::Var(Name::new(&format!("x{k}"))),
                    })
                    .collect();
                let args = names.unarrange(p, shown);
                let head = chc::Atom::new(p.into(), args.clone()).into();
                match self.by_pred.get(&p) {
                    Some(interpretation) => format!(
                        "{} := {}",
                        show(&head, names),
                        show(&interpretation.apply(&args), names)
                    ),
                    None => format!("{}: not in the query", show(&head, names)),
                }
            })
            .collect()
    }
}

/// Why there is no solution to show, if there is none.
pub(super) fn solution_unavailable(answer: &chc::Answer, models_map_back: bool) -> Option<String> {
    // What the solver answered instead is the verification error.
    if answer.result.is_err() {
        return Some("the solver gave none".to_owned());
    }
    if !models_map_back {
        return Some(
            "`THRUST_FLAT_PRED_ARGS` or `THRUST_DEDUP_PRED_ARGS` rewrites the arguments the solver \
             interprets"
                .to_owned(),
        );
    }
    if answer.model.is_none() {
        return Some("the solver gave no model after `(get-model)`".to_owned());
    }
    None
}

fn refined(param: &SiteParam, refinement: Formula, names: &Names) -> String {
    let refinement = formula::and(vec![refinement]);
    if refinement.is_top() {
        return param.ty.clone();
    }
    format!("{{{} | {}}}", param.ty, show(&refinement, names))
}

/// The template of a contract site as a signature, each refinement passed through `f`.
pub(super) fn signature(
    name: &str,
    site: &Site,
    names: &Names,
    f: &impl Fn(&Formula) -> Formula,
) -> String {
    let (ret, params) = site.params.split_last().unwrap();
    let params: Vec<String> = params
        .iter()
        .map(|p| format!("{}: {}", p.name, refined(p, f(&p.refinement), names)))
        .collect();
    format!(
        "fn {name}({}) -> {}",
        params.join(", "),
        refined(ret, f(&ret.refinement), names)
    )
}

/// The template of a block site as one formula over its variables, passed through `f`.
pub(super) fn invariant(site: &Site, names: &Names, f: &impl Fn(&Formula) -> Formula) -> String {
    let conjuncts = site.params.iter().map(|p| f(&p.refinement)).collect();
    show(&formula::and(conjuncts), names)
}

/// The template of a block site: the signature of the predicate variable that is the whole of it,
/// `main.loop#1(x: int, y: int)`, or else a closure over its variables, as `invariant!` takes it.
pub(super) fn block_template(site: &Site, names: &Names) -> String {
    match site.signature.and_then(|p| names.preds.get(&p)) {
        Some(info) => format!("{}({})", info.name, over(site)),
        None => format!(
            "|{}| {}",
            over(site),
            invariant(site, names, &Formula::clone)
        ),
    }
}

pub(super) fn over(site: &Site) -> String {
    let vars: Vec<String> = site
        .params
        .iter()
        .map(|p| format!("{}: {}", p.name, p.ty))
        .collect();
    vars.join(", ")
}
