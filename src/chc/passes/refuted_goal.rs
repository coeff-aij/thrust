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

/// A goal the solver refutes, with its cone: the clauses it is refuted by.
pub(super) struct RefutedGoal {
    pub(super) goal: ClauseId,
    pub(super) cone: Vec<ClauseId>,
}

impl System {
    /// The goal of the system, which `config`'s solver refuted, that the solver refutes on its
    /// own: the only one there is or that is left once the others are satisfied, or one found
    /// refuted within the solver's time limit for them all together. `None` also when the
    /// clauses are not definite.
    pub(super) fn refuted_goal(&self, config: &Config, options: &Options) -> Option<RefutedGoal> {
        let deadline = Instant::now() + config.solver.timeout.unwrap_or(DEFAULT_LIMIT);
        let cache = cache::Cache::from_env();
        let mut config = config.clone();
        let mut limit = FIRST_LIMIT;
        let mut goals = self.goals_with_cones().ok()?;
        while goals.len() > 1 {
            let mut undecided = Vec::new();
            for (goal, cone) in goals {
                let left = deadline.checked_duration_since(Instant::now())?;
                config.solver.timeout = Some(limit.min(left));
                let query = self.part(&cone, options).part_query(&config, options);
                match cache::solve(&config, cache.as_ref(), &query.text).result {
                    Ok(()) => {}
                    Err(CheckSatError::Unsat) => return Some(RefutedGoal { goal, cone }),
                    Err(CheckSatError::Timeout(_)) => undecided.push((goal, cone)),
                    // Asked again, the solver would say the same.
                    Err(_) => return None,
                }
            }
            goals = undecided;
            limit *= 2;
        }
        let (goal, cone) = goals.pop()?;
        Some(RefutedGoal { goal, cone })
    }
}
