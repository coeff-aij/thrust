//! What is done to a built system on its way to the solver, and how a part of it is solved on its
//! own: the analysis hands over the system and, for the candidate atoms, its loop heads
//! ([`LoopHead`]), and nothing here calls back into the analysis.
//!
//! The passes run in this order, each a system to a system:
//!
//! 1. [`add_candidate_atoms`]: the loop heads' candidate atoms (`THRUST_CANDIDATE_ATOMS`), on the
//!    system as built, before it is split into parts ([`System::components`] keeps a candidate
//!    atom with the unknown it is declared for);
//! 2. the parts (`THRUST_SPLIT`): the classes of clauses that share an unknown
//!    ([`components`]), the cones of the goals ([`cones`], `THRUST_SPLIT_GOALS`), each part
//!    solved on its own with a query that declares only what it uses ([`standalone`]);
//! 3. for each query ([`System::prepared`]): [`mod@unbox`]; [`flatten`] (`THRUST_FLAT_PRED_ARGS`);
//!    [`dedup`] (`THRUST_DEDUP_PRED_ARGS`); the entry atoms of the candidate atoms
//!    (`THRUST_CANDIDATE_ATOMS=2`); the clauses the query holds ([`prune`],
//!    `THRUST_EMIT_ALL_CLAUSES`), given to the printer as a selection so that every clause keeps
//!    its number;
//! 4. for a refutation, the clauses tagged and the goals marked ([`refutation`]).
//!
//! As in Eldarica's and Golem's preprocessors, a pass that changes the candidate atoms' predicate
//! variables rewrites the candidate atoms with them, and whether a model of the query is one of
//! the system is the pipeline's to say ([`Options::models_map_back`]).
//!
//! The solver and the external preprocessor (`THRUST_SOLVER`, `THRUST_PREPROCESSOR`) are run on
//! the query text by [`Config`], and the verdicts are kept by [`cache`].

use super::*;

mod candidate_atoms;
mod components;
mod cones;
mod dedup;
mod flatten;
mod prune;
mod refutation;
mod standalone;
mod unbox;

pub use candidate_atoms::{ContractConjunct, LoopHead};
pub use cones::NotHorn;
pub use prune::{derivable_clause_ids, pred_vars_of};
pub use unbox::{unbox, unbox_formula, unbox_sort};

/// The options of the passes, each read from its environment variable.
#[derive(Debug, Clone)]
pub struct Options {
    /// `THRUST_FLAT_PRED_ARGS` set: the tuple, `Box` and `Mut` arguments of the loop heads are
    /// split into their components ([`flatten`]).
    pub flatten_loop_args: bool,
    /// `THRUST_DEDUP_PRED_ARGS` set: the loop heads' arguments inductively equal to another are
    /// removed ([`dedup`]).
    pub dedup_loop_args: bool,
    pub candidate_atoms: CandidateAtomsMode,
    /// `THRUST_EMIT_ALL_CLAUSES=1`: the query holds every clause, for a solver that answers the
    /// whole system but not the clauses left after removing the others ([`prune`]). The two are
    /// equisatisfiable, so the verdict is the same and the option is sound.
    pub emit_all_clauses: bool,
    /// `THRUST_SPLIT`: the number of parts solved at a time, when the parts are solved on their
    /// own; `None` when unset, empty or `0`, and an error for anything but a number.
    pub split_jobs: Result<Option<usize>, String>,
    /// `THRUST_SPLIT_GOALS=1`: the parts are the cones of the goals, and a goal that is a
    /// conjunction is one goal per conjunct (see [`ClauseBuilder::head`]).
    pub split_goals: bool,
    /// `THRUST_PRETTY_OUTPUT`: the file the clauses of the whole query are written to, one per
    /// line, as the passes leave them.
    pub pretty_output: Option<String>,
}

/// Which candidate atoms loop heads get: `THRUST_CANDIDATE_ATOMS=1` from contracts,
/// `THRUST_CANDIDATE_ATOMS=2` also from the facts that hold where the loop is entered.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CandidateAtomsMode {
    Off,
    Contracts,
    ContractsAndEntry,
}

impl Options {
    pub fn from_env() -> Self {
        Options {
            flatten_loop_args: std::env::var_os("THRUST_FLAT_PRED_ARGS").is_some(),
            dedup_loop_args: std::env::var_os("THRUST_DEDUP_PRED_ARGS").is_some(),
            candidate_atoms: match std::env::var("THRUST_CANDIDATE_ATOMS").as_deref() {
                Ok("1") => CandidateAtomsMode::Contracts,
                Ok("2") => CandidateAtomsMode::ContractsAndEntry,
                _ => CandidateAtomsMode::Off,
            },
            emit_all_clauses: matches!(
                std::env::var("THRUST_EMIT_ALL_CLAUSES").as_deref(),
                Ok("1")
            ),
            split_jobs: split_jobs_from_env(),
            split_goals: split_goals_enabled(),
            pretty_output: std::env::var("THRUST_PRETTY_OUTPUT").ok(),
        }
    }

    /// Whether the analysis is to hand over its loop heads ([`LoopHead`]).
    pub fn wants_loop_heads(&self) -> bool {
        self.candidate_atoms != CandidateAtomsMode::Off
    }

    /// Whether a model of the query is one of the system: not when the loop heads' arguments are
    /// rewritten ([`flatten`], [`dedup`]), which have no inverse, so that the model interprets
    /// them over other arguments than the system's.
    pub fn models_map_back(&self) -> bool {
        !self.flatten_loop_args && !self.dedup_loop_args
    }
}

fn split_jobs_from_env() -> Result<Option<usize>, String> {
    let Ok(value) = std::env::var("THRUST_SPLIT") else {
        return Ok(None);
    };
    match value.trim() {
        "" => Ok(None),
        jobs => match jobs.parse::<usize>() {
            Ok(0) => Ok(None),
            Ok(n) => Ok(Some(n)),
            Err(_) => Err(format!("`THRUST_SPLIT`: `{jobs}` is no number of parts")),
        },
    }
}

/// [`Options::split_goals`], read alone for each goal a clause builder makes.
pub(super) fn split_goals_enabled() -> bool {
    std::env::var("THRUST_SPLIT_GOALS").is_ok_and(|value| value.trim() == "1")
}

/// Declares the candidate atoms of `heads` in `system`, the analysis's (the first pass).
pub fn add_candidate_atoms(system: &mut System, heads: Vec<LoopHead>, options: &Options) {
    if !options.wants_loop_heads() {
        return;
    }
    let entry_facts = options.candidate_atoms == CandidateAtomsMode::ContractsAndEntry;
    candidate_atoms::add_loop_head_atoms(system, heads, entry_facts);
}

/// What the parts of a split run are.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Parts {
    /// The classes of clauses that share an unknown (`THRUST_SPLIT`).
    Classes,
    /// The cone of each goal (`THRUST_SPLIT_GOALS`).
    GoalCones,
    /// The classes, with each goal of the functions marked `#[thrust::split_goals]` solved
    /// apart in its cone.
    GoalsApart,
}

/// The parts of a system to solve on their own.
#[derive(Debug)]
pub struct Split {
    pub parts: Vec<Vec<ClauseId>>,
    pub kind: Parts,
    /// Why the cones asked for are not taken, with what asked for them; the parts are then the
    /// classes.
    pub not_horn: Option<(NotHorn, Parts)>,
}

/// The parts of `system` to solve on their own: with `THRUST_SPLIT_GOALS=1`, the cone of each
/// goal when every clause is a definite Horn clause; otherwise the classes of clauses that share
/// an unknown, with each goal `apart` marks set apart in its cone (see
/// [`System::goals_apart`]). When the clauses are not definite, the parts are the classes.
pub fn split(system: &System, options: &Options, apart: impl Fn(ClauseId) -> bool) -> Split {
    let (cones, kind) = if options.split_goals {
        (system.goal_cones(), Parts::GoalCones)
    } else if system.clauses.indices().any(&apart) {
        (system.goals_apart(apart), Parts::GoalsApart)
    } else {
        return Split {
            parts: system.components(),
            kind: Parts::Classes,
            not_horn: None,
        };
    };
    match cones {
        Ok(parts) => Split {
            parts,
            kind,
            not_horn: None,
        },
        Err(why) => Split {
            parts: system.components(),
            kind: Parts::Classes,
            not_horn: Some((why, kind)),
        },
    }
}

/// `system` printed with the clauses the pruning keeps.
fn printed<'a>(
    system: &'a System,
    capabilities: Capabilities,
    options: &Options,
) -> smtlib2::System<'a> {
    let emitted = prune::emitted_clauses(system, options.emit_all_clauses);
    system.smtlib2(capabilities).emitting(emitted)
}

impl System {
    /// The query `config`'s solver is given, with the comments `config` decided on, holding the
    /// clauses the pruning keeps ([`prune::emitted_clauses`]).
    fn query(&self, config: &Config, options: &Options) -> smtlib2::System<'_> {
        printed(self, config.capabilities(), options).with_comments(config.comments)
    }

    /// Solves the CHC using an external SMT solver.
    ///
    /// This method first performs some optimization of the CHC,
    /// then formats it to SMT-LIB2, and finally calls the configured CHC solver.
    /// The solver and its arguments can be configured using environment
    /// variables
    /// (see <https://github.com/coord-e/thrust?tab=readme-ov-file#configuration>).
    pub fn solve(&self) -> Result<(), CheckSatError> {
        self.solve_with(Requests::default()).result
    }

    /// Solves the system, also asking the solver for the evidence `requests` names (see
    /// [`Config::answers`]).
    pub fn solve_with(&self, requests: Requests) -> Answer {
        let config = Config::from_env();
        let options = Options::from_env();
        let system = self.clone().prepared(&options);
        if let Some(file) = &options.pretty_output {
            let mut f = std::fs::File::create(file).unwrap();
            for (idx, c) in system.clauses.iter_enumerated() {
                use crate::pretty::PrettyDisplayExt as _;
                use std::io::Write as _;
                writeln!(f, "{:?}: {}", idx, c.display()).unwrap();
            }
        }
        let query = system.query(&config, &options).to_string();
        if let Err(err) = config.save_query("thrust_output.smt2", &[], &query) {
            return Answer::of(Err(err.into()));
        }
        self.answer(&config, query, requests)
    }

    /// Solves a part of the system (see [`System::part`]) once more for the evidence `requests`
    /// names. Its query was saved when its verdict was taken ([`System::solve_parts`]), so this
    /// writes no file.
    pub fn solve_part_with(&self, config: &Config, requests: Requests) -> Answer {
        let query = self.clone().part_query(config);
        self.answer(config, query, requests)
    }

    /// The query `config`'s solver is given for a part ([`System::part`]) and for a refutation,
    /// which declares only what its clauses use and numbers its names within it
    /// ([`standalone::standalone_query`]).
    fn part_query(self, config: &Config) -> String {
        let options = Options::from_env();
        standalone::standalone_query(&self.prepared(&options).query(config, &options).to_string())
    }

    /// The answer to `query`, the system's, with the evidence `requests` names.
    fn answer(&self, config: &Config, query: String, requests: Requests) -> Answer {
        // A verdict alone may be that of an earlier run (`THRUST_CACHE_DIR`); the cache keeps no
        // model or refutation.
        let mut answer = if config.answers(requests) {
            config.check_sat_with(&query, requests)
        } else {
            Answer::of(cache::solve(config, cache::Cache::from_env().as_ref(), &query).result)
        };
        if requests.model {
            answer.query = Some(query);
        }
        // The refutation is asked of a second run on the system with its goals marked, so that
        // the verdict is the one the query alone gets.
        let refuted = matches!(answer.result, Err(CheckSatError::Unsat));
        if requests.proof && refuted && config.answers(requests) {
            self.refute(config, &mut answer);
        }
        if refuted && config.asks_z3_to_refute(requests) {
            self.refute_by_z3(&mut answer);
        }
        answer
    }

    /// Asks `config`'s solver for the refutation of the system, which is refuted, with its
    /// clauses tagged and its goals marked. The query is made as a part's is
    /// ([`System::part_query`]), so a part is refuted on the text its verdict was taken of; a
    /// whole query left with fewer declarations is refuted whenever the whole one is.
    fn refute(&self, config: &Config, answer: &mut Answer) {
        let mut marked = self.clone();
        answer.clause_tags = marked.tag_clauses();
        answer.goal_markers = marked.mark_goals();
        match config.refute(marked.part_query(config)) {
            Ok(proof) => answer.proof = Some(proof),
            Err(refused) => answer.z3_refused = Some(refused),
        }
    }

    /// Asks `z3` for the refutation of the system, which another solver refuted (PCSat, which
    /// gives none), when `z3` reads its query.
    pub fn refute_by_z3(&self, answer: &mut Answer) {
        if !self.z3_reads_same_query() {
            return;
        }
        self.refute(&Config::z3_in_place_of_solver(), answer);
        answer.proof_by_z3 = true;
    }

    /// Solves each of `parts` on its own: the classes of clauses that share an unknown
    /// ([`System::components`]) or the cones of the goals ([`System::goal_cones`]), `jobs` at a
    /// time, reusing the verdicts `THRUST_CACHE_DIR` keeps. The system is satisfiable exactly when
    /// every part is. `THRUST_OUTPUT_DIR` gets each part's query as `thrust_output_part<i>.smt2`,
    /// numbered from 1 as the parts are named, with a `; goal: <location>` line for each of the
    /// locations in `goals[i]`, where the goals of part `i` are in the source.
    pub fn solve_parts(
        &self,
        jobs: usize,
        parts: Vec<Vec<ClauseId>>,
        goals: &[Vec<String>],
    ) -> Vec<Part> {
        let config = Config::from_env();
        let cache = cache::Cache::from_env();
        let solve = |i: usize| {
            let query = self.part(&parts[i]).part_query(&config);
            let file = format!("thrust_output_part{}.smt2", i + 1);
            let notes: Vec<String> = goals[i]
                .iter()
                .map(|goal| format!("goal: {goal}"))
                .collect();
            if let Err(err) = config.save_query(&file, &notes, &query) {
                return cache::Verdict {
                    result: Err(err.into()),
                    cached: false,
                };
            }
            cache::solve(&config, cache.as_ref(), &query)
        };
        let verdicts = in_parallel(jobs, parts.len(), solve);
        parts
            .into_iter()
            .zip(verdicts)
            .map(|(clauses, verdict)| Part {
                clauses,
                result: verdict.result,
                cached: verdict.cached,
            })
            .collect()
    }

    /// The system as the query states it: the passes run on it in order.
    fn prepared(mut self, options: &Options) -> System {
        self.populate_user_defined_pred_dependencies();
        let mut system = unbox(self);
        if options.flatten_loop_args {
            system = flatten::flatten_recursive_pred_args(system);
        }
        if options.dedup_loop_args {
            system = dedup::dedup_pred_args(system);
        }
        system.populate_user_defined_pred_dependencies();
        if options.candidate_atoms == CandidateAtomsMode::ContractsAndEntry {
            system.add_entry_candidate_atoms();
        }
        system
    }
}

/// `f` of `0..n`, `jobs` at a time, in that order.
pub fn in_parallel<T: Send + Sync>(jobs: usize, n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let results: Vec<std::sync::OnceLock<T>> = (0..n).map(|_| std::sync::OnceLock::new()).collect();
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..jobs {
            scope.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= n {
                    break;
                }
                let _ = results[i].set(f(i));
            });
        }
    });
    results
        .into_iter()
        .map(|result| result.into_inner().unwrap())
        .collect()
}

/// A part of the system solved on its own.
#[derive(Debug)]
pub struct Part {
    pub clauses: Vec<ClauseId>,
    pub result: Result<(), CheckSatError>,
    /// Whether the verdict was that of an earlier run (`THRUST_CACHE_DIR`).
    pub cached: bool,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn leaves_out_underivable_and_unused_clauses() {
        let mut system = System::default();
        let p = system.new_pred_var(vec![Sort::int()], DebugInfo::default());
        let q = system.new_pred_var(vec![Sort::int()], DebugInfo::default());
        let r = system.new_pred_var(vec![Sort::int()], DebugInfo::default());
        let x = || vec![Term::var(0usize.into())];
        let is_zero = Atom::new(
            Pred::Known(KnownPred::EQUAL),
            vec![Term::var(0usize.into()), Term::int(0)],
        );
        let clauses = [
            (Atom::new(Pred::Var(p), x()), Body::from(is_zero.clone())),
            (
                Atom::new(Pred::Var(r), x()),
                Atom::new(Pred::Var(p), x()).into(),
            ),
            (is_zero.clone(), Atom::new(Pred::Var(p), x()).into()),
            (is_zero, Atom::new(Pred::Var(q), x()).into()),
        ];
        for (head, body) in clauses {
            system.push_clause(Clause {
                origin: debug::origin::ClauseOrigin {
                    environment: Vec::new(),
                    body: Vec::new(),
                    head: debug::origin::Entry::described("test".to_owned()),
                },
                vars: [Sort::int()].into_iter().collect(),
                head,
                body,
                debug_info: DebugInfo::default(),
            });
        }

        let pcsat = Capabilities {
            dependency_aware_declarations: true,
        };
        let emitted = prune::emitted_clauses(&system, false);
        let smt = system.smtlib2(pcsat).emitting(emitted).to_string();
        assert_eq!(smt.matches("(assert ").count(), 2);
        assert_eq!(smt.matches("(declare-dep-exists-fun p0 ").count(), 1);
        assert!(!smt.contains("p1") && !smt.contains("p2"));
    }
}
