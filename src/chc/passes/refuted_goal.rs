//! Which goal of a refuted system fails, for a solver that refutes the system without saying
//! which (PCSat).
//!
//! A system of definite Horn clauses is refuted exactly when the cone of one of its goals is
//! ([`cones`]), so each cone is given to the solver on its own until it refutes one. The search
//! starts with a short limit on each goal and doubles it for those not decided within it, so that
//! a goal the solver cannot decide does not keep it from reaching the one it refutes.

use std::time::{Duration, Instant};

use super::*;

/// The limit on each goal in the first round.
const FIRST_LIMIT: Duration = Duration::from_secs(5);

/// The limit on the whole search when the solver has none.
const DEFAULT_LIMIT: Duration = Duration::from_secs(30);

impl System {
    /// Solves the goals of the system, which `config`'s solver refuted, apart until the solver
    /// refutes one, within its time limit for them all together. The answer comes with the cone
    /// of the goal it names. `None` when more than one goal stays undecided, or when the clauses
    /// are not definite.
    pub(super) fn refuted_goal(
        &self,
        config: &Config,
        options: &Options,
    ) -> Option<(GoalSearch, Vec<ClauseId>)> {
        let deadline = Instant::now() + config.solver.timeout.unwrap_or(DEFAULT_LIMIT);
        let cache = cache::Cache::from_env();
        let mut config = config.clone();
        // `THRUST_OUTPUT_DIR` keeps what the preprocessor made of the system's query.
        config.output_dir = None;
        let mut limit = FIRST_LIMIT;
        let mut goals = self.goals_with_cones().ok()?;
        if goals.len() == 1 {
            return goals
                .pop()
                .map(|(goal, cone)| (GoalSearch::Refuted(goal), cone));
        }
        // Those the solver answers without deciding: asked again, it would say the same.
        let mut unanswered = Vec::new();
        while !goals.is_empty() && goals.len() + unanswered.len() > 1 {
            let mut undecided = Vec::new();
            for (goal, cone) in goals {
                let left = deadline.checked_duration_since(Instant::now())?;
                config.solver.timeout = Some(limit.min(left));
                let query = self.part(&cone, options).part_query(&config, options);
                match cache::solve(&config, cache.as_ref(), &query.text).result {
                    Ok(()) => {}
                    Err(CheckSatError::Unsat) => return Some((GoalSearch::Refuted(goal), cone)),
                    Err(CheckSatError::Timeout(_)) => undecided.push((goal, cone)),
                    Err(_) => unanswered.push((goal, cone)),
                }
            }
            goals = undecided;
            limit *= 2;
        }
        goals.append(&mut unanswered);
        match goals.len() {
            0 => Some((GoalSearch::AllSatisfied, Vec::new())),
            1 => goals
                .pop()
                .map(|(goal, cone)| (GoalSearch::Left(goal), cone)),
            _ => None,
        }
    }
}
