//! A generic interface for running external command-line CHC solvers.
//!
//! This module provides the [`Config`] struct for configuring and running an external
//! CHC solver. It supports setting the solver command, arguments, and timeout, and can
//! be configured through environment variables.

use super::sexp::Sexp;

/// An error that can occur when solving a [`crate::chc::System`].
#[derive(Debug, thiserror::Error)]
pub enum CheckSatError {
    #[error("unsat")]
    Unsat,
    #[error("solver error: stdout: {stdout} stderr: {stderr}")]
    Error { stdout: String, stderr: String },
    #[error("unknown output: {stdout}")]
    Unknown { stdout: String },
    /// The solver answered `sat`, but only after rejecting one or more lines
    /// of the query as unsupported (a solver that does not implement one of
    /// `declare-forall-sort`/`declare-forall-fun`/`declare-dep-exists-fun`
    /// answers `unsupported` for it and carries on). A rejected line can be
    /// an assertion the query needed, so a `sat` reached this way is not
    /// trusted: see [`read_verdict`] for why `sat` and `unsat` are not
    /// symmetric here.
    #[error(
        "solver reported sat, but not before rejecting part of the query as unsupported \
         (rejected: {rejected:?}), so it is not trusted: {stdout}"
    )]
    UnsoundSat {
        stdout: String,
        rejected: Vec<String>,
    },
    /// Neither `sat`, `unsat`, nor `unknown` could be found as a standalone
    /// line anywhere in the solver's output (or more than one was found),
    /// which is different from the solver itself reporting `unknown`.
    #[error("no verdict found in solver output: {stdout}")]
    NoVerdict { stdout: String },
    #[error("timed out after {0:?}")]
    Timeout(std::time::Duration),
    #[error("io error")]
    Io(#[from] std::io::Error),
}

/// The name of a verdict: `sat`, `unsat`, `timeout`, `unknown` or `error`.
pub fn verdict(result: &Result<(), CheckSatError>) -> &'static str {
    match result {
        Ok(()) => "sat",
        Err(CheckSatError::Unsat) => "unsat",
        Err(CheckSatError::Timeout(_)) => "timeout",
        Err(CheckSatError::Unknown { .. }) => "unknown",
        Err(_) => "error",
    }
}

/// One of the three answers a solver can give `(check-sat)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Verdict {
    Sat,
    Unsat,
    Unknown,
}

/// Finds the solver's verdict in its raw stdout, tolerating whatever else got
/// printed around it, and separately reports every line that is not the
/// verdict (almost always `unsupported`, once per declaration the solver
/// would not process).
///
/// `(check-sat)` is always the last command Thrust sends, so on a solver that
/// implements everything the query uses, its answer is also the *entire*
/// output. A solver that rejects a `declare-forall-sort` / `declare-forall-fun`
/// / `declare-dep-exists-fun` line does not stop there, though: it prints
/// `unsupported` for that line and keeps processing the rest of the file, so
/// the verdict can be one line among several rather than the whole output.
///
/// Returns `None` when accounting for the output does not come out to
/// exactly one verdict-shaped line: zero means `(check-sat)` was never
/// answered, and more than one means some other line happens to read `sat`,
/// `unsat`, or `unknown`, which makes picking one a guess this function
/// declines to make.
///
/// This does not by itself decide whether a `sat`/`unsat` verdict reached
/// alongside rejected lines should be trusted; [`Config::check_sat`] does,
/// and the two directions are not symmetric. Every rejected line drops
/// whatever the query used it to assert, which can only *relax* the problem
/// (remove a constraint), never add one. Relaxing a problem can only make
/// `sat` easier to reach and `unsat` harder: an `unsat` verdict for the
/// relaxed problem holds for the original, stricter one too (adding back a
/// dropped constraint cannot turn an unsatisfiable problem satisfiable), but
/// a `sat` verdict for the relaxed problem says nothing about the original,
/// because the very constraint that got dropped could be the one the
/// witness violates. So an `unsat` reached this way is safe to accept
/// unconditionally, while a `sat` reached this way is not: accepting it
/// could turn an unprovable program into a verified one.
fn read_verdict(stdout: &str) -> Option<(Verdict, Vec<String>)> {
    let mut verdict = None;
    let mut rejected = Vec::new();
    for line in stdout.lines() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let this_line = match line {
            "sat" => Some(Verdict::Sat),
            "unsat" => Some(Verdict::Unsat),
            "unknown" => Some(Verdict::Unknown),
            _ => None,
        };
        match this_line {
            Some(v) if verdict.is_none() => verdict = Some(v),
            Some(_) => return None,
            None => rejected.push(line.to_owned()),
        }
    }
    verdict.map(|v| (v, rejected))
}

/// What the configured solver reads beyond plain CHC SMT-LIB2, derived once from [`Config`]
/// by [`Config::capabilities`] and carried to the emitter in
/// [`crate::chc::format_context::FormatContext`], so that no other code tests solver names.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Capabilities {
    /// The solver reads `declare-dep-exists-fun` (CoAR's PCSat), where a plain `declare-fun`
    /// means "depends on every forall pred declared before it". The default `z3` rejects the
    /// command, and there a plain `declare-fun` is already exact, since z3 has no forall preds.
    pub dependency_aware_declarations: bool,
}

/// A configuration for running a command-line CHC solver.
#[derive(Debug, Clone)]
pub struct CommandConfig {
    pub name: String,
    pub args: Vec<String>,
    pub timeout: Option<std::time::Duration>,
}

impl CommandConfig {
    /// Whether this is the default `z3` binary rather than a solver named by `THRUST_SOLVER`
    /// (in the tests, the PCSat wrapper).
    fn is_z3(&self) -> bool {
        self.name == "z3"
    }

    fn load_args(&mut self, env: &str) {
        if let Ok(args) = std::env::var(env) {
            self.args = args.split_whitespace().map(|s| s.to_owned()).collect();
        }
    }

    fn load_timeout(&mut self, env: &str) {
        if let Ok(timeout) = std::env::var(env) {
            let timeout_secs = timeout.parse().unwrap();
            if timeout_secs == 0 {
                self.timeout = None;
            } else {
                self.timeout = Some(std::time::Duration::from_secs(timeout_secs));
            }
        }
    }

    fn wait_child(
        &self,
        child: std::process::Child,
    ) -> Result<(std::process::Output, std::time::Duration), CheckSatError> {
        use process_control::{ChildExt as _, Control as _};

        let start = std::time::Instant::now();
        let pid = child.id();
        tracing::info!(timeout = ?self.timeout, pid, "waiting");
        let mut child = child.controlled_with_output();
        if let Some(timeout) = self.timeout {
            child = child.time_limit(timeout);
        }
        let output = match child.wait()? {
            None => {
                let pid = nix::unistd::Pid::from_raw(pid as i32);
                if let Err(err) = nix::sys::signal::kill(pid, nix::sys::signal::Signal::SIGTERM) {
                    tracing::error!(?pid, ?err, "failed to send SIGTERM to solver process");
                }
                return Err(CheckSatError::Timeout(self.timeout.unwrap()));
            }
            Some(output) => output,
        };
        let elapsed = std::time::Instant::now() - start;
        Ok((output.into_std_lossy(), elapsed))
    }

    fn run(
        &self,
        path_arg: impl AsRef<std::path::Path>,
        stdout: impl Into<std::process::Stdio>,
    ) -> Result<String, CheckSatError> {
        let path_arg = path_arg.as_ref();
        let child = std::process::Command::new(&self.name)
            .args(&self.args)
            .arg(path_arg)
            .stdout(stdout)
            .stderr(std::process::Stdio::piped())
            .spawn()?;
        tracing::info!(program = self.name, args = ?self.args, path = %path_arg.to_string_lossy(), pid = child.id(), "spawned");

        let (output, elapsed) = self.wait_child(child)?;
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        tracing::info!(status = %output.status, ?elapsed, "exited");
        if !output.status.success() {
            return Err(CheckSatError::Error {
                stdout: stdout.into_owned(),
                stderr: stderr.into_owned(),
            });
        }
        Ok(stdout.into_owned())
    }
}

/// A configuration for solving a [`crate::chc::System`].
///
/// This struct holds the configuration for the solver, including the solver command, its
/// arguments, and a timeout. It can also be configured to run a preprocessor on the SMT-LIB2
/// file before passing it to the solver.
///
/// The configuration can be loaded from environment variables using [`Config::from_env`].
#[derive(Debug, Clone)]
pub struct Config {
    pub solver: CommandConfig,
    pub preprocessor: Option<CommandConfig>,
    pub output_dir: Option<std::path::PathBuf>,
    /// The comments the queries carry, decided once by the thread that reads the configuration.
    pub(crate) comments: super::smtlib2::Comments,
}

impl Default for Config {
    fn default() -> Config {
        Config {
            solver: CommandConfig {
                name: "z3".to_owned(),
                // Without `fp.engine`, z3 picks its engine from the query, and takes a query over
                // bit-vectors alone for its finite-domain Datalog engine, which enumerates them.
                args: vec![
                    "fp.engine=spacer".to_owned(),
                    "fp.spacer.global=true".to_owned(),
                    "fp.validate=true".to_owned(),
                ],
                timeout: Some(std::time::Duration::from_secs(30)),
            },
            preprocessor: None,
            output_dir: None,
            comments: super::smtlib2::Comments::None,
        }
    }
}

impl Config {
    pub fn from_env() -> Config {
        let mut config = Config::default();
        if let Ok(solver) = std::env::var("THRUST_SOLVER") {
            config.solver.name = solver;
        }
        if !config.solver.is_z3() {
            config.solver.args.clear();
        }
        config.solver.load_args("THRUST_SOLVER_ARGS");
        config.solver.load_timeout("THRUST_SOLVER_TIMEOUT_SECS");
        if let Ok(preproc) = std::env::var("THRUST_PREPROCESSOR") {
            let mut preproc_config = CommandConfig {
                name: preproc,
                args: vec![],
                timeout: Some(std::time::Duration::from_secs(30)),
            };
            preproc_config.load_args("THRUST_PREPROCESSOR_ARGS");
            preproc_config.load_timeout("THRUST_PREPROCESSOR_TIMEOUT_SECS");
            config.preprocessor = Some(preproc_config);
        }
        if let Ok(dir) = std::env::var("THRUST_OUTPUT_DIR") {
            config.output_dir = Some(dir.into());
        }
        config.comments = super::smtlib2::Comments::from_log_level();
        config
    }

    /// The solver as a verdict depends on it: the command and the preprocessor with their
    /// arguments, and `THRUST_CACHE_SALT`, which the caller sets to what else decides the verdict,
    /// such as the build a solver command runs.
    pub fn identity(&self) -> String {
        let command = |c: &CommandConfig| format!("{} {}", c.name, c.args.join(" "));
        let preprocessor = self.preprocessor.as_ref().map(command).unwrap_or_default();
        let salt = std::env::var("THRUST_CACHE_SALT").unwrap_or_default();
        format!(
            "solver: {}; preprocessor: {preprocessor}; salt: {salt}",
            command(&self.solver)
        )
    }

    /// Writes `query` with its `(check-sat)` to `name` in `THRUST_OUTPUT_DIR`, if it is set,
    /// after one comment line for each of `notes`. The notes are not part of the query the solver
    /// reads or the cache keys.
    pub fn save_query(&self, name: &str, notes: &[String], query: &str) -> std::io::Result<()> {
        let Some(dir) = &self.output_dir else {
            return Ok(());
        };
        let notes: String = notes.iter().map(|note| format!("; {note}\n")).collect();
        std::fs::write(dir.join(name), format!("{notes}{query}\n(check-sat)\n"))
    }

    pub fn is_z3(&self) -> bool {
        self.solver.is_z3()
    }

    /// Whether `z3` is asked for the refutation of a query the solver refuted, which it gives
    /// none of: a refutation is asked for, and the solver is not `z3` alone (PCSat, or `z3`
    /// after a preprocessor).
    pub fn asks_z3_to_refute(&self, requests: Requests) -> bool {
        requests.proof && !self.asks_for_proof(requests)
    }

    pub fn capabilities(&self) -> Capabilities {
        Capabilities {
            dependency_aware_declarations: !self.solver.is_z3(),
        }
    }

    /// Whether the solver is asked for the model of the query it satisfies ([`Config::model`]):
    /// any solver that reads the query itself.
    pub fn asks_for_model(&self, requests: Requests) -> bool {
        requests.model && self.preprocessor.is_none()
    }

    /// Whether the solver is asked for the refutation of the query it refutes: only `z3` is
    /// ([`Config::refute`]).
    pub fn asks_for_proof(&self, requests: Requests) -> bool {
        requests.proof && self.solver.is_z3() && self.preprocessor.is_none()
    }

    /// Solves `problem`.
    pub fn check_sat(&self, problem: impl std::fmt::Display) -> Result<(), CheckSatError> {
        interpret_verdict(self.run_check_sat(problem)?)
    }

    /// The solver's model of `problem`, which it answers `sat`, asked for in a run of its own, so
    /// that a solver that does not take `(get-model)`, or does not end after it, keeps the verdict
    /// it gives the query alone. The run has the solver's time limit, or 30 s when it has none.
    /// Without a model, what the solver answered instead.
    pub fn model(&self, problem: impl std::fmt::Display) -> Result<Sexp, Refused> {
        let mut solver = self.solver.clone();
        solver.timeout = solver.timeout.or(Config::default().solver.timeout);
        let file = query_file(format_args!("{problem}\n(check-sat)\n(get-model)\n"))
            .map_err(|err| Refused::Failed(err.to_string()))?;
        let output = solver
            .run(file.path(), std::process::Stdio::piped())
            .map_err(|err| match err {
                CheckSatError::Error { stdout, stderr } => {
                    let error = stdout.lines().find(|line| line.starts_with("(error"));
                    let message = stderr.lines().next().or(error).unwrap_or("no message");
                    Refused::Failed(format!("error: {message}"))
                }
                err => Refused::Failed(format!("{err:?}")),
            })?;
        let (answered, evidence) = split_evidence(&output);
        let rejected = match read_verdict(&answered) {
            Some((Verdict::Sat, rejected)) => rejected,
            Some((Verdict::Unsat, _)) => return Err(Refused::Unsat),
            Some((Verdict::Unknown, _)) => return Err(Refused::Unknown),
            None => return Err(Refused::NoVerdict),
        };
        // Whatever else the solver prints, such as `(error …)` or that its solution fails its
        // check, leaves it unknown what the definitions are worth.
        match <[Sexp; 1]>::try_from(evidence) {
            Ok([model]) if rejected.is_empty() && super::answer::is_model(&model) => Ok(model),
            _ => Err(Refused::NoModel),
        }
    }

    /// What `z3` prints for `script`, when the solver is `z3`; also when some command of the script
    /// failed, which `z3` reports in its output.
    pub fn run_script(&self, script: &str) -> Option<String> {
        if !self.solver.is_z3() {
            return None;
        }
        let file = query_file(script).ok()?;
        match self.solver.run(file.path(), std::process::Stdio::piped()) {
            Ok(output) | Err(CheckSatError::Error { stdout: output, .. }) => Some(output),
            Err(_) => None,
        }
    }

    /// `z3`'s refutation of `problem`, which it answers `unsat`, by Spacer, whose refutations are
    /// hyper-resolutions. Its preprocessing would fold clauses into one another, and with them
    /// the facts the refutation derives, and drop the premises a fact makes true, so the
    /// transformations doing so are turned off.
    /// Without a refutation, what `z3` answered instead.
    pub fn refute(&self, problem: impl std::fmt::Display) -> Result<Sexp, Refused> {
        let file = query_file(format_args!("{problem}\n(check-sat)\n(get-proof)\n"))
            .map_err(|err| Refused::Failed(err.to_string()))?;
        let mut solver = self.solver.clone();
        solver.args.extend(
            [
                "proof=true",
                "fp.engine=spacer",
                "fp.xform.slice=false",
                "fp.xform.inline_linear=false",
                "fp.xform.inline_eager=false",
                "fp.xform.subsumption_checker=false",
            ]
            .map(str::to_owned),
        );
        let output = match solver.run(file.path(), std::process::Stdio::piped()) {
            Ok(output) | Err(CheckSatError::Error { stdout: output, .. }) => output,
            Err(err) => return Err(Refused::Failed(format!("{err:?}"))),
        };
        let (answered, evidence) = split_evidence(&output);
        match read_verdict(&answered) {
            Some((Verdict::Unsat, _)) => {}
            Some((Verdict::Sat, _)) => return Err(Refused::Sat),
            Some((Verdict::Unknown, _)) => return Err(Refused::Unknown),
            None => return Err(Refused::NoVerdict),
        }
        let proof = evidence.into_iter().find(|e| !e.is_error());
        proof.ok_or(Refused::NoRefutation)
    }

    /// `z3`, asked for the refutation of a query another solver refuted, with that solver's time
    /// limit (`THRUST_SOLVER_TIMEOUT_SECS`) when it sets one, and else its own 30 s: a solver
    /// without a limit (`0`) leaves `z3` its default.
    pub fn z3_in_place_of_solver() -> Config {
        let mut config = Config::default();
        let default = config.solver.timeout;
        config.solver.load_timeout("THRUST_SOLVER_TIMEOUT_SECS");
        config.solver.timeout = config.solver.timeout.or(default);
        config
    }

    fn run_check_sat(&self, problem: impl std::fmt::Display) -> Result<String, CheckSatError> {
        use std::io::{Seek as _, Write as _};
        let mut file = query_file(format_args!("{problem}\n(check-sat)\n"))?;

        if let Some(preproc) = &self.preprocessor {
            let output = preproc.run(file.path(), std::process::Stdio::piped())?;
            file.as_file_mut().set_len(0)?;
            file.rewind()?;
            write!(file, "{}", output)?;
            if let Some(dir) = &self.output_dir {
                std::fs::copy(&file, dir.join("preproc_output.smt2"))?;
            }
        }

        let output = self.solver.run(file.path(), std::process::Stdio::piped());
        drop(file);
        output
    }
}

/// A temporary file with `text`, for a solver to read.
fn query_file(text: impl std::fmt::Display) -> std::io::Result<tempfile::NamedTempFile> {
    use std::io::Write as _;
    let mut file = tempfile::Builder::new()
        .prefix("thrust_tmp_")
        .suffix(".smt2")
        .tempfile()?;
    write!(file, "{text}")?;
    file.flush()?;
    Ok(file)
}

/// What a solver, asked for a model or a refutation, answered instead of one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refused {
    Sat,
    Unsat,
    Unknown,
    /// It printed no verdict.
    NoVerdict,
    /// It answered `sat`, and then not a model alone.
    NoModel,
    /// It answered `unsat` without a refutation.
    NoRefutation,
    /// It could not be run, or did not answer in time (`Timeout(30s)`).
    Failed(String),
}

impl std::fmt::Display for Refused {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Refused::Sat => f.write_str("sat"),
            Refused::Unsat => f.write_str("unsat"),
            Refused::Unknown => f.write_str("unknown"),
            Refused::NoVerdict => f.write_str("no verdict"),
            Refused::NoModel => f.write_str("no model"),
            Refused::NoRefutation => f.write_str("no refutation"),
            Refused::Failed(why) => f.write_str(why),
        }
    }
}

/// What a caller wants besides the verdict.
#[derive(Debug, Clone, Copy, Default)]
pub struct Requests {
    /// The model of a `sat` answer: an interpretation of each predicate variable.
    pub model: bool,
    /// The refutation of an `unsat` answer.
    pub proof: bool,
}

/// What a solver that refutes a system says of its goals, each solved on its own.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GoalSearch {
    /// It refutes this one, or the system has no other.
    Refuted(crate::chc::ClauseId),
    /// It satisfies every other goal and does not decide this one.
    Left(crate::chc::ClauseId),
    /// It satisfies every goal, though it refutes the system.
    AllSatisfied,
}

impl GoalSearch {
    /// The goal that fails.
    pub fn goal(self) -> Option<crate::chc::ClauseId> {
        match self {
            GoalSearch::Refuted(goal) | GoalSearch::Left(goal) => Some(goal),
            GoalSearch::AllSatisfied => None,
        }
    }
}

/// The verdict, which is that of the query alone, with the model of a `sat` answer or the
/// refutation of an `unsat` one as the solver printed them in a run of their own, read as
/// s-expressions, if asked for and given.
#[derive(Debug)]
pub struct Answer {
    pub result: Result<(), CheckSatError>,
    pub model: Option<Sexp>,
    /// What the solver, asked for the model, answered instead.
    pub model_refused: Option<Refused>,
    pub proof: Option<Sexp>,
    /// The predicate variable marking each goal of the system in the query, when a refutation
    /// is asked for (see [`crate::chc::System::solve_with`]).
    pub goal_markers: Vec<(crate::chc::PredVarId, crate::chc::ClauseId)>,
    /// The predicate variable tagging each clause of the system in the refutation's query.
    pub clause_tags: Vec<(crate::chc::PredVarId, crate::chc::ClauseId)>,
    /// The query, when a model is asked for: its declarations are what the model's terms are
    /// over.
    pub query: Option<String>,
    /// Whether the refutation is `z3`'s, asked of a query another solver refuted.
    pub proof_by_z3: bool,
    /// What `z3`, asked for a refutation, answered instead.
    pub z3_refused: Option<Refused>,
    /// What solving the goals apart told, when no refutation names the one refuted (see
    /// [`crate::chc::System::explain_refutation`]).
    pub goal_search: Option<GoalSearch>,
    /// The clauses `z3` was asked to refute, when only those of the goal `goal_search` names.
    pub refuted_cone: Option<Vec<crate::chc::ClauseId>>,
}

impl Answer {
    /// The verdict `result`, without evidence.
    pub fn of(result: Result<(), CheckSatError>) -> Self {
        Answer {
            result,
            model: None,
            model_refused: None,
            proof: None,
            goal_markers: Vec::new(),
            clause_tags: Vec::new(),
            query: None,
            proof_by_z3: false,
            z3_refused: None,
            goal_search: None,
            refuted_cone: None,
        }
    }
}

/// Splits the solver's output into the part with the verdict and the s-expressions printed after
/// it, among them the answer to `(get-model)` or `(get-proof)`.
fn split_evidence(output: &str) -> (String, Vec<Sexp>) {
    let verdict_end = output
        .lines()
        .position(|line| matches!(line.trim(), "sat" | "unsat" | "unknown"));
    let Some(verdict_end) = verdict_end else {
        return (output.to_owned(), Vec::new());
    };
    let lines: Vec<&str> = output.lines().collect();
    let verdict = lines[..=verdict_end].join("\n");
    let rest = lines[verdict_end + 1..].join("\n");
    (verdict, super::sexp::parse_all(&rest))
}

fn interpret_verdict(output: String) -> Result<(), CheckSatError> {
    match read_verdict(&output) {
        Some((Verdict::Sat, rejected)) if rejected.is_empty() => Ok(()),
        Some((Verdict::Sat, rejected)) => {
            tracing::warn!(
                ?rejected,
                "solver reported sat after rejecting part of the query; not trusting it"
            );
            Err(CheckSatError::UnsoundSat {
                stdout: output,
                rejected,
            })
        }
        Some((Verdict::Unsat, rejected)) => {
            if !rejected.is_empty() {
                tracing::warn!(
                    ?rejected,
                    "solver reported unsat after rejecting part of the query; \
                         accepting it, since dropping constraints cannot turn an \
                         unsatisfiable problem satisfiable"
                );
            }
            Err(CheckSatError::Unsat)
        }
        Some((Verdict::Unknown, rejected)) => {
            if !rejected.is_empty() {
                tracing::warn!(?rejected, "solver reported unknown, alongside other output");
            }
            Err(CheckSatError::Unknown { stdout: output })
        }
        None => Err(CheckSatError::NoVerdict { stdout: output }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn evidence_follows_the_verdict() {
        let output = "sat\n(\n  (define-fun p0 ((x!0 Int)) Bool\n    (>= x!0 0))\n)\n(error \"line 9 column 0: proof is not available\")\n";
        let (verdict, evidence) = split_evidence(output);
        assert_eq!(verdict, "sat");
        assert_eq!(evidence.len(), 2);
        assert!(evidence[0].to_string().contains("define-fun p0"));
        assert!(evidence[1].is_error());
    }

    #[test]
    fn a_model_is_all_the_solver_prints_after_sat() {
        let model = |script: &str| {
            let mut config = Config::default();
            config.solver.name = "sh".to_owned();
            config.solver.args = vec!["-c".to_owned(), script.to_owned()];
            config.model("")
        };
        let defs = "((define-fun p0 () Bool true))";
        let given = model(&format!("echo sat; echo '{defs}'")).unwrap();
        assert_eq!(given.to_string(), defs);
        for (script, refused) in [
            ("echo sat", Refused::NoModel),
            (
                "echo sat; echo '(error \"model is not available\")'",
                Refused::NoModel,
            ),
            (
                "echo sat; echo '((define-fun p0 () Bool true))'; echo 'solution is invalid'",
                Refused::NoModel,
            ),
            ("echo unknown", Refused::Unknown),
            (
                "echo '(error \"no such command\")'; exit 1",
                Refused::Failed("error: (error \"no such command\")".to_owned()),
            ),
            ("echo '(error \"line 9: parse error\")'", Refused::NoVerdict),
        ] {
            assert_eq!(model(script), Err(refused), "{script}");
        }
    }

    #[test]
    fn clean_verdicts_have_nothing_rejected() {
        assert_eq!(read_verdict("sat\n"), Some((Verdict::Sat, vec![])));
        assert_eq!(read_verdict("unsat\n"), Some((Verdict::Unsat, vec![])));
        assert_eq!(read_verdict("unknown\n"), Some((Verdict::Unknown, vec![])));
    }

    #[test]
    fn verdict_can_follow_rejected_lines() {
        assert_eq!(
            read_verdict("unsupported\nunsupported\nsat\n"),
            Some((
                Verdict::Sat,
                vec!["unsupported".into(), "unsupported".into()]
            ))
        );
        assert_eq!(
            read_verdict("unsupported\nunsat\n"),
            Some((Verdict::Unsat, vec!["unsupported".into()]))
        );
    }

    #[test]
    fn no_verdict_line_is_not_a_verdict() {
        assert_eq!(read_verdict(""), None);
        assert_eq!(read_verdict("unsupported\n"), None);
        assert_eq!(read_verdict("(error \"boom\")\n"), None);
    }

    #[test]
    fn conflicting_verdict_lines_are_not_a_verdict() {
        assert_eq!(read_verdict("sat\nunsat\n"), None);
        assert_eq!(read_verdict("unsat\nunsat\n"), None);
    }
}
