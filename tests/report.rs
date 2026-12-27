use std::collections::{BTreeMap, BTreeSet};
use std::process::{Command, Output};

fn report(fixture: &str, items: &str) -> Output {
    report_with(fixture, items, &[])
}

fn report_with(fixture: &str, items: &str, env: &[(&str, &str)]) -> Output {
    report_command(fixture, items, env).output().unwrap()
}

fn report_command(fixture: &str, items: &str, env: &[(&str, &str)]) -> Command {
    let root = env!("CARGO_MANIFEST_DIR");
    let fixture = std::path::Path::new(root)
        .join("tests/report")
        .join(fixture);
    let mut command = Command::new(env!("CARGO_BIN_EXE_thrust-rustc"));
    command
        .args(["-Awarnings", "-C", "debug-assertions=off"])
        .arg(fixture)
        .current_dir(root)
        .env("THRUST_REPORT", items)
        .env_remove("THRUST_SOLVER")
        .env_remove("THRUST_OUTPUT_DIR")
        .env_remove("THRUST_SPLIT")
        .env_remove("THRUST_CACHE_DIR")
        .env_remove("THRUST_REPORT_FORMAT")
        .env_remove("THRUST_REPORT_FILE")
        .env_remove("THRUST_REPORT_ONLY")
        .env_remove("THRUST_REPORT_OUTCOME")
        .envs(env.iter().copied());
    command
}

/// The variables keep their names through the order a loop's unknown takes its arguments in, in
/// the constraints, the refuted goal and the run reaching it.
#[test]
fn report_names_the_variables_of_a_refuted_assertion() {
    let output = report("loop_fail.rs", "template,constraints,failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{stderr}");
    assert!(stderr.contains("main.loop#1(x: int, y: int)"), "{stderr}");
    assert!(
        stderr.contains("thrust: refuted: assertion in `main`"),
        "{stderr}"
    );
    assert!(stderr.contains("==> y >= 2"), "{stderr}");
    assert!(
        stderr.contains("(x = 1 ∧ y = 1) ==> main.loop#1(x, y)"),
        "{stderr}"
    );
    assert!(stderr.contains("main.loop#1(x = 1, y = 1)"), "{stderr}");
    assert!(stderr.contains("main.rand#1(rand#1, x, y)"), "{stderr}");
}

/// A refuted `ensures` is shown at the end of the body, where it fails, with the annotation it
/// checks labelled; JSON names the annotation's span.
#[test]
fn report_points_at_the_refuted_annotation() {
    let output = report("ensures_fail.rs", "failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("thrust: refuted: ensures in `next`"),
        "{stderr}"
    );
    assert!(
        stderr.contains("#[thrust_macros::ensures(result > x)]"),
        "{stderr}"
    );
    assert!(stderr.contains("the annotation it checks"), "{stderr}");
}

/// A failure whose run assumes a written contract at a call names that contract.
#[test]
fn report_names_the_written_contract_a_run_assumes() {
    let output = report("written_call.rs", "failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains(
            "it assumes the written contract of `natural` (tests/report/written_call.rs:2:26)"
        ),
        "{stderr}"
    );
}

/// `THRUST_REPORT=1` writes to a program what it shows a person: after the header, the verdict
/// and the functions, the failure, each step of its run with the obligation and the span deriving
/// it, spans as ranges relative to the root the header names, and no template or constraint
/// without a solution.
#[test]
fn json_report_shows_the_failure_alone() {
    let output = report_with("loop_fail.rs", "1", &[("THRUST_REPORT_FORMAT", "json")]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let kinds: Vec<&str> = stdout.lines().filter_map(|l| l.split('"').nth(3)).collect();
    assert_eq!(
        kinds,
        ["report", "verdict", "function", "function", "failure"],
        "{stdout}"
    );
    let root = env!("CARGO_MANIFEST_DIR");
    let header = format!(r#"{{"kind":"report","version":4,"root":"{root}","#);
    assert!(stdout.starts_with(&header), "{stdout}");
    let step = r#""via":"c0","obligation":"loop entry","span":{"file":"tests/report/loop_fail.rs","line":9,"column":5,"end_line":14,"end_column":6}"#;
    assert!(stdout.contains(step), "{stdout}");
    let premise = r#"{"text":"main.loop#1(x, y)","span":{"file":"tests/report/loop_fail.rs","line":9,"column":11,"end_line":9,"end_column":17}}"#;
    assert!(stdout.contains(premise), "{stdout}");
    // `rand`'s `ensures(true)` assumes nothing.
    assert!(stdout.contains(r#""assumes":[]"#), "{stdout}");
}

/// The JSON report states the crate's verdict, and a failure of the whole query says that
/// the solver refutes one obligation of it.
#[test]
fn report_states_the_verdict_and_one_refutation_per_query() {
    let json = report_with("loop_fail.rs", "1", &[("THRUST_REPORT_FORMAT", "json")]);
    let stdout = String::from_utf8_lossy(&json.stdout);
    assert!(
        stdout.contains(
            r#"{"kind":"verdict","verdict":"unsat","refutations":"one per query","message":null,"functions":null,"z3_answer":null,"no_failure":null}"#
        ),
        "{stdout}"
    );
    let human = report("loop_fail.rs", "failure");
    let stderr = String::from_utf8_lossy(&human.stderr);
    assert!(
        stderr.contains("the solver refutes one obligation of a query: others may fail too"),
        "{stderr}"
    );
}

/// A refuted precondition labels the `requires` it checks, not the `ensures` written after it,
/// and a goal over no unknown is shown without a run.
#[test]
fn report_labels_the_requires_a_call_breaks() {
    let output = report("requires_fail.rs", "failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("thrust: refuted: precondition of `withdraw` in `main`"),
        "{stderr}"
    );
    let label = stderr
        .lines()
        .skip_while(|l| !l.contains("#[thrust_macros::requires(amount <= balance)]"))
        .nth(1)
        .unwrap_or_default();
    assert!(label.contains("the annotation it checks"), "{stderr}");
    assert!(!stderr.contains("how the solver reaches it"), "{stderr}");
}

/// A write breaking a parameter's written refinement labels that refinement.
#[test]
fn report_labels_the_refinement_a_write_breaks() {
    let output = report("refinement_write.rs", "failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("thrust: refuted: refinement of `x` in `set`"),
        "{stderr}"
    );
    let label = stderr
        .lines()
        .skip_while(|l| !l.contains("#[thrust_macros::param(x: &mut { v: i64 | v >= 0 })]"))
        .nth(1)
        .unwrap_or_default();
    assert!(
        label.contains("------ the annotation it checks"),
        "{stderr}"
    );
}

/// A call to a std function without a specification stops the analysis with an error at the
/// call naming the function and how to give it a contract, not a panic.
#[test]
fn a_call_without_a_specification_is_an_error_at_the_call() {
    let output = report("no_spec.rs", "1");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!stderr.contains("panicked"), "{stderr}");
    assert!(
        stderr.contains(
            "error: thrust: no specification of `core::num::<impl i64>::pow`, which `main` calls\n \
             --> "
        ),
        "{stderr}"
    );
    assert!(
        stderr.contains("tests/report/no_spec.rs:2:13\n"),
        "{stderr}"
    );
    assert!(stderr.contains("`#[thrust::trusted]`"), "{stderr}");
    assert_eq!(output.status.code(), Some(1), "{stderr}");
}

/// The line of the refuted constraint and that of its values.
fn refuted_lines(fixture: &str) -> (String, String) {
    let output = report(fixture, "failure");
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    let line = |prefix: &str| {
        let found = stderr.lines().find(|l| l.contains(prefix));
        found.unwrap_or_default().to_owned()
    };
    (line("= note: c"), line("where it fails:"))
}

/// A variable is never named for a value it no longer holds: after a loop with a written
/// invariant, a variable assigned again shows its new value, and the value it held at the loop
/// is unnamed; so is one a shadowing `let` hides and one moved out.
#[test]
fn a_name_stands_only_for_the_value_the_variable_holds() {
    let (constraint, values) = refuted_lines("name_after_reassign.rs");
    assert!(
        constraint.contains("(k >= n ∧ i = 5 ∧ k != n + 1) ==> k < 0"),
        "{constraint}"
    );
    assert!(values.contains("i = 5"), "{values}");
    let (constraint, _) = refuted_lines("name_after_shadow.rs");
    assert!(!constraint.contains(" i >= n"), "{constraint}");
    assert!(constraint.contains("__tmp_chc_"), "{constraint}");
    let (constraint, _) = refuted_lines("name_after_moved.rs");
    assert!(!constraint.contains(" b >= n"), "{constraint}");
    assert!(constraint.contains("__tmp_chc_"), "{constraint}");
    // A variable written again after its value was moved out holds the new value.
    let (_, values) = refuted_lines("name_after_move_then_assign.rs");
    assert!(values.contains("b = 7"), "{values}");
}

/// A refuted `assert!(a != b)` reads as its condition, not as the boolean term the MIR compares
/// with `false`.
#[test]
fn report_reads_a_boolean_condition_as_a_formula() {
    let output = report("take_max_same.rs", "failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("==> a != b\n"), "{stderr}");
}

/// The run shows a `&mut` by its current and final values, `*x` and `°x`, and leaves out the
/// arguments the program does not name.
#[test]
fn report_shows_a_mutable_reference_by_its_two_values() {
    let output = report("swap_half.rs", "failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("swap.post(*x = 1, °x = 3, *y = 3, °y = 3)"),
        "{stderr}"
    );
    assert!(!stderr.contains("= <"), "{stderr}");
}

/// The warnings of compiling `fixture` with its lints on, without the report.
fn warnings_of(fixture: &str) -> String {
    let root = env!("CARGO_MANIFEST_DIR");
    let output = Command::new(env!("CARGO_BIN_EXE_thrust-rustc"))
        .args(["-C", "debug-assertions=off"])
        .arg(format!("tests/report/{fixture}"))
        .current_dir(root)
        .env_remove("THRUST_REPORT")
        .env_remove("THRUST_SPLIT")
        .env_remove("THRUST_SOLVER")
        .env_remove("THRUST_OUTPUT_DIR")
        .output()
        .unwrap();
    String::from_utf8_lossy(&output.stderr).into_owned()
}

/// The lints of the program are its own: none come from the injected `std.rs`.
#[test]
fn no_warning_comes_from_the_injected_std() {
    let stderr = warnings_of("unused_local.rs");
    assert!(stderr.contains("unused variable: `unused`"), "{stderr}");
    assert!(!stderr.contains("thrust std injected"), "{stderr}");
}

/// With the report, the refutation is the verification error, at the obligation, so an editor
/// that drops a diagnostic without a span shows it, and it is the one error; in JSON, the error
/// is at that obligation.
#[test]
fn the_verification_error_is_the_refutation() {
    let output = report("loop_fail.rs", "failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    let error = stderr
        .split("error: verification error: Unsat (thrust: refuted: assertion in `main`)\n  --> ")
        .nth(1)
        .unwrap_or_default();
    assert!(error.contains("loop_fail.rs:15:5\n"), "{stderr}");
    assert!(
        stderr.contains("aborting due to 1 previous error"),
        "{stderr}"
    );
    let json = report_with(
        "loop_fail.rs",
        "failure",
        &[("THRUST_REPORT_FORMAT", "json")],
    );
    let stderr = String::from_utf8_lossy(&json.stderr);
    let error = stderr
        .split("error: verification error: Unsat\n  --> ")
        .nth(1)
        .unwrap_or_default();
    assert!(error.contains("loop_fail.rs:15:5\n"), "{stderr}");
}

/// Each clause of a `closure!` contract is labelled by its formula, and so is a specification
/// attribute's; JSON gives the spans as the failure's `annotation`.
#[test]
fn report_labels_each_clause_by_its_formula() {
    let output = report("closure_two_clauses.rs", "failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    let labelled = |clause: &str| {
        let mut lines = stderr.lines().skip_while(|l| !l.contains(clause));
        lines
            .nth(1)
            .unwrap_or_default()
            .contains("a clause of the annotation it checks")
    };
    assert!(labelled("ensures(result >= x)"), "{stderr}");
    assert!(labelled("ensures(result == x + 2)"), "{stderr}");
    let json = report_with(
        "ensures_fail.rs",
        "failure",
        &[("THRUST_REPORT_FORMAT", "json")],
    );
    let stdout = String::from_utf8_lossy(&json.stdout);
    let annotation = r#""annotation":[{"file":"tests/report/ensures_fail.rs","line":2,"column":26,"end_line":2,"end_column":36}]"#;
    assert!(stdout.contains(annotation), "{stdout}");
}

/// A run through a call to a function of the injected `std.rs` names no written contract of the
/// program's.
#[test]
fn report_names_no_contract_of_the_injected_std() {
    let output = report("std_replace.rs", "failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("after call to `std::mem::replace`"),
        "{stderr}"
    );
    assert!(!stderr.contains("it assumes"), "{stderr}");
}

/// The premises of a constraint are those its formula shows: two bounds by one value are one
/// equation in both, and a premise the refinements of a `&mut` repeat is shown once. In JSON an
/// unknown applied is at the code of its template, the entry block's at the signature; another
/// premise has no span.
#[test]
fn premises_are_the_formula_s_and_each_is_once() {
    let output = report_with(
        "bounds.rs",
        "failure,constraints",
        &[("THRUST_REPORT_FORMAT", "json")],
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let check = stdout
        .lines()
        .find(|l| l.contains(r#""fn":"check""#) && l.contains("assertion"))
        .unwrap_or_default();
    assert!(
        check.contains(
            r#""premises":[{"text":"check.bb0(x, old(x) ← x)","span":{"file":"tests/report/bounds.rs","line":2,"column":1,"end_line":2,"end_column":17}},{"text":"x = 0","span":null}]"#
        ),
        "{stdout}"
    );
    let identity = stdout
        .lines()
        .find(|l| l.contains(r#""kind":"failure""#) && l.contains(r#""fn":"identity""#))
        .unwrap_or_default();
    assert_eq!(
        identity.matches(r#""text":"°x >= 0""#).count(),
        1,
        "{stdout}"
    );
}

/// A constraint applies an unknown as the run shows a fact: each argument by the variable of the
/// template it is (`name ← term`, apart from the `:=` of a solution), a `&mut` as `*x` and `°x`,
/// also where its term is a variable, never as a `<current, final>` pair.
#[test]
fn constraints_name_the_arguments_of_an_unknown() {
    let output = report_with(
        "swap_half.rs",
        "constraints",
        &[("THRUST_REPORT_FORMAT", "json")],
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let swap: Vec<&str> = stdout
        .lines()
        .filter(|l| l.contains(r#""fn":"swap""#))
        .collect();
    assert!(
        swap.iter().any(|l| l.contains("swap.bb0(*x ← ")),
        "{stdout}"
    );
    assert!(swap.iter().all(|l| !l.contains('<')), "{stdout}");
    assert!(
        swap.iter().any(|l| l.contains("swap.pre(*x, °x, *y, °y)")),
        "{stdout}"
    );
}

/// A refuted loop entry or preservation labels the `invariant!` it checks.
#[test]
fn report_labels_the_invariant_a_loop_checks() {
    let output = report("invariant_fail.rs", "failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("thrust: refuted: loop entry in `count_to`"),
        "{stderr}"
    );
    let label = stderr
        .lines()
        .skip_while(|l| !l.contains("thrust_macros::invariant!(|i: i64| i >= 1);"))
        .nth(1)
        .unwrap_or_default();
    assert!(label.contains("the annotation it checks"), "{stderr}");
}

/// A law, its proof restated as a law on the impl, and the parameters a lemma's contract reads
/// raise no lint.
#[test]
fn laws_and_lemmas_raise_no_warning() {
    let stderr = warnings_of("law_proof.rs");
    assert!(!stderr.contains("warning"), "{stderr}");
}

/// The program's own lints survive: an empty method of a trait impl and a lemma with a body
/// warn of what they leave unused.
#[test]
fn ordinary_warnings_survive() {
    let stderr = warnings_of("ordinary_warnings.rs");
    assert!(stderr.contains("unused variable: `node`"), "{stderr}");
    assert!(stderr.contains("unused variable: `unused`"), "{stderr}");
    // A parameter its contract names only as a closure's binder is not read.
    assert!(stderr.contains("unused variable: `n`"), "{stderr}");
}

/// The JSON header states how columns count as values, each step of a run gives its unknown and
/// arguments apart from the fact's text, and a verdict that is no answer says what it was.
#[test]
fn json_states_columns_facts_and_the_solver_s_limit() {
    let json = report_with("loop_fail.rs", "1", &[("THRUST_REPORT_FORMAT", "json")]);
    let stdout = String::from_utf8_lossy(&json.stdout);
    assert!(
        stdout.contains(r#""columns":{"base":1,"unit":"char","end":"exclusive"}"#),
        "{stdout}"
    );
    let step = r#""pred":"main.loop#1","args":[{"name":"x","value":"1"},{"name":"y","value":"1"}]"#;
    assert!(stdout.contains(step), "{stdout}");

    let solver = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/solvers/slow-sat.sh");
    let slow = report_with(
        "loop_fail.rs",
        "1",
        &[
            ("THRUST_REPORT_FORMAT", "json"),
            ("THRUST_SOLVER", solver),
            ("THRUST_SOLVER_TIMEOUT_SECS", "1"),
        ],
    );
    let stdout = String::from_utf8_lossy(&slow.stdout);
    // A whole query without an answer names the functions of its clauses, as a part does.
    let verdict = r#"{"kind":"verdict","verdict":"timeout","refutations":"one per query","message":"Timeout(1s)","functions":[{"fn":"main","span":{"file":"tests/report/loop_fail.rs","line":6,"column":1,"end_line":16,"end_column":2}}],"z3_answer":null,"no_failure":null}"#;
    assert!(stdout.contains(verdict), "{stdout}");
}

/// A generic function is analyzed over its type parameters and at each type it is called at. The
/// report shows it by the first of these in every run.
#[test]
fn a_generic_function_is_shown_by_the_same_instance_in_every_run() {
    for _ in 0..3 {
        let json = report_with("instances.rs", "all", &[("THRUST_REPORT_FORMAT", "json")]);
        let stdout = String::from_utf8_lossy(&json.stdout);
        let block = r#""over":"shape: a0, old(shape): a0","template":"area_of.bb0("#;
        assert!(stdout.contains(block), "{stdout}");
    }
}

/// When `z3` cannot read a query that has sequences or forall sorts, the error says that PCSat
/// can.
#[test]
fn an_unreadable_query_points_to_pcsat() {
    let stderr = warnings_of("for_range_needs_pcsat.rs");
    assert!(
        stderr.contains("help: the query has forall sorts or sequences, which `z3` does not read"),
        "{stderr}"
    );
}

/// The PCSat help is only for a query `z3` reports it cannot read, not for another failure.
#[test]
fn other_failures_get_no_pcsat_help() {
    let stderr = warnings_of("loop_fail.rs");
    assert!(stderr.contains("verification error: Unsat"), "{stderr}");
    assert!(!stderr.contains("PCSat"), "{stderr}");
    let root = env!("CARGO_MANIFEST_DIR");
    let output = Command::new(env!("CARGO_BIN_EXE_thrust-rustc"))
        .args([
            "-C",
            "debug-assertions=off",
            "tests/report/for_range_needs_pcsat.rs",
        ])
        .current_dir(root)
        .env_remove("THRUST_REPORT")
        .env_remove("THRUST_SPLIT")
        .env_remove("THRUST_SOLVER")
        .env("THRUST_SOLVER_ARGS", "-bogusflag")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!stderr.contains("PCSat"), "{stderr}");
}

/// A user predicate is applied as an unknown is, `p(x, y)`, not curried.
#[test]
fn a_user_predicate_is_applied_with_parentheses() {
    let output = report("predicate_fail.rs", "failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("::is_double(*old(self), °old(self))"),
        "{stderr}"
    );
}

/// A refuted loop preservation labels the `invariant!` it checks, as a loop entry does.
#[test]
fn report_labels_the_invariant_a_preservation_checks() {
    let output = report("invariant_not_preserved.rs", "failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("thrust: refuted: loop preservation in `main`"),
        "{stderr}"
    );
    let label = stderr
        .lines()
        .skip_while(|l| !l.contains("thrust_macros::invariant!(|p: &mut i64| *p >= 1);"))
        .nth(1)
        .unwrap_or_default();
    assert!(label.contains("the annotation it checks"), "{stderr}");
}

/// `#[thrust_macros::law]` on an impl item must implement a law of its trait.
#[test]
fn a_restated_law_must_be_one() {
    let stderr = warnings_of("law_not_a_law.rs");
    assert!(
        stderr.contains("`#[thrust_macros::law]` on a method that implements no law of a trait"),
        "{stderr}"
    );
}

/// A run's step for a return value is at the closing brace, apart from the function's entry; the
/// error of a refuted `ensures` is at the signature.
#[test]
fn a_return_is_at_the_closing_brace() {
    let output = report("swap_half.rs", "failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("return value, tests/report/swap_half.rs:3:1]"),
        "{stderr}"
    );
    assert!(
        stderr.contains("function entry, tests/report/swap_half.rs:1:1]"),
        "{stderr}"
    );
}

/// A solution defines an unknown with `:=`; an unknown's argument is given with `←`, and one of
/// no template variable as `_ ← term` unless another argument shows that term, so they read
/// apart; a 1-tuple reads `(x,)`, and a unit value is not listed where a goal fails.
#[test]
fn solutions_and_arguments_read_apart() {
    let output = report("loop_fail.rs", "constraints");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("main.loop#1(x ← "), "{stderr}");
    assert!(!stderr.contains(" := "), "{stderr}");
    let solved = report("inferred_pass.rs", "solution,constraints");
    let stderr = String::from_utf8_lossy(&solved.stderr);
    assert!(stderr.contains("double.pre(x) := x = 2"), "{stderr}");
    // An argument of no template variable is left out where another argument shows its term.
    let call = report("take_max_same.rs", "constraints");
    let stderr = String::from_utf8_lossy(&call.stderr);
    assert!(stderr.contains("main.take_max#1(*m, °m, a ← "), "{stderr}");
    assert!(!stderr.contains("_ ← a,"), "{stderr}");
}

/// The constraint of a law proved by an empty body is at the law's `ensures`, which it checks,
/// not at the empty body; and JSON places a refuted `ensures` where the error is, at the
/// signature.
#[test]
fn a_law_proof_and_a_refuted_ensures_are_where_they_are_read() {
    let output = report("law_proof.rs", "constraints");
    let stderr = String::from_utf8_lossy(&output.stderr);
    let law = stderr
        .lines()
        .find(|l| l.contains("ensures (") && l.contains("count_nonneg"))
        .unwrap_or_default();
    assert!(
        law.contains("ensures (tests/report/law_proof.rs:10:"),
        "{stderr}"
    );
    let json = report_with(
        "ensures_fail.rs",
        "failure",
        &[("THRUST_REPORT_FORMAT", "json")],
    );
    let stdout = String::from_utf8_lossy(&json.stdout);
    let at = r#""obligation":"ensures""#;
    let failure = stdout.lines().find(|l| l.contains(at)).unwrap_or_default();
    assert!(
        failure.contains(r#""span":{"file":"tests/report/ensures_fail.rs","line":3,"column":1,"#),
        "{stdout}"
    );
}

/// A parameter read only inside a formula macro of a lemma's contract (`pre!`, `post!`) is read;
/// one only a closure's binder names is not.
#[test]
fn parameters_read_inside_formula_macros_raise_no_warning() {
    let stderr = warnings_of("macro_mentions.rs");
    for read in ["`f`", "`x`", "`y`"] {
        assert!(
            !stderr.contains(&format!("unused variable: {read}")),
            "{stderr}"
        );
    }
    assert!(stderr.contains("unused variable: `n`"), "{stderr}");
}

/// A query z3 cannot read (its forall sorts) is an error with the PCSat help, with the report as
/// without it: the error lines before z3's verdict are not taken for the failed evidence the
/// report asks for after it.
#[test]
fn an_unreadable_query_is_an_error_with_the_report_too() {
    let plain = warnings_of("law_fails_at_impl.rs");
    assert!(
        plain.contains("error: verification error: Error"),
        "{plain}"
    );
    assert!(plain.contains("which `z3` does not read"), "{plain}");
    let output = report("law_fails_at_impl.rs", "1");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("error: verification error: Error"),
        "{stderr}"
    );
    assert!(stderr.contains("which `z3` does not read"), "{stderr}");
}

/// A 1-tuple reads as Rust writes it, and a unit result is not among the values.
#[test]
fn tuples_and_units_read_as_rust_writes_them() {
    let output = report("predicate_fail.rs", "failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    let values = stderr
        .lines()
        .find(|l| l.contains("where it fails"))
        .unwrap_or_default();
    assert!(values.contains(",)") && !values.contains(", )"), "{stderr}");
    assert!(!values.contains("= ()"), "{stderr}");
}

/// The `function` lines of a JSON report of `fixture`, by the function they name.
fn function_lines(fixture: &str, env: &[(&str, &str)]) -> Vec<(String, String)> {
    let mut env = env.to_vec();
    env.push(("THRUST_REPORT_FORMAT", "json"));
    let output = report_with(fixture, "1", &env);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stdout)
    );
    let lines = function_lines_of(&output);
    lines
        .into_iter()
        .map(|(name, line)| (name, without_calls(&line)))
        .collect()
}

/// The line without its `calls`, the last field, for the tests of the other fields.
fn without_calls(line: &str) -> String {
    let at = line.find(r#","calls":"#).unwrap();
    format!("{}}}", &line[..at])
}

fn function_lines_of(output: &Output) -> Vec<(String, String)> {
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter(|line| line.starts_with(r#"{"kind":"function","#))
        .map(|line| {
            let name = line.split(r#""fn":""#).nth(1).unwrap();
            let name = name.split('"').next().unwrap().to_owned();
            (name, line.to_owned())
        })
        .collect()
}

fn function_line<'a>(lines: &'a [(String, String)], name: &str) -> &'a str {
    let found = lines.iter().find(|(n, _)| n == name);
    &found
        .unwrap_or_else(|| panic!("no line for `{name}`: {lines:?}"))
        .1
}

/// Each function of the crate gets a line saying what the analysis did with its body, a checked
/// one with the verdict of the query holding its clauses; a specification function gets none.
#[test]
fn each_function_says_what_was_done_with_its_body() {
    let lines = function_lines("function_bodies.rs", &[]);
    let names: Vec<&str> = lines.iter().map(|(n, _)| n.as_str()).collect();
    assert_eq!(
        names,
        [
            "log",
            "inc",
            "double",
            "twice",
            "twice::{closure#0}",
            "main"
        ],
        "{lines:?}"
    );
    let checked = r#""body":"checked","reason":null,"parts":null,"verdict":"sat","entered":true}"#;
    for name in ["double", "twice", "twice::{closure#0}", "main"] {
        assert!(function_line(&lines, name).ends_with(checked), "{lines:?}");
    }
    let main = r#"{"kind":"function","fn":"main","span":{"file":"tests/report/function_bodies.rs","line":29,"column":1,"end_line":33,"end_column":2},"#;
    assert!(function_line(&lines, "main").starts_with(main), "{lines:?}");
    let trusted = r##""body":"trusted","reason":"#[thrust::trusted]","parts":null,"verdict":null,"entered":null}"##;
    assert!(function_line(&lines, "inc").ends_with(trusted), "{lines:?}");
    let unreachable = r##""body":"trusted","reason":"#[thrust::unreachable]","parts":null,"verdict":null,"entered":null}"##;
    assert!(
        function_line(&lines, "log").ends_with(unreachable),
        "{lines:?}"
    );
}

/// Outside `THRUST_VERIFY_ONLY`, a function with a written contract is unselected and one left
/// to inference is checked; split, a checked body names the parts of its clauses, and a generic
/// function analyzed only at its instances, which no call reaches, is not analyzed.
#[test]
fn a_function_line_says_why_a_body_is_not_checked() {
    let lines = function_lines("function_bodies.rs", &[("THRUST_VERIFY_ONLY", "main")]);
    let unselected = r#""body":"unselected","reason":"outside THRUST_VERIFY_ONLY, its written contract assumed","#;
    assert!(
        function_line(&lines, "double").contains(unselected),
        "{lines:?}"
    );
    assert!(
        function_line(&lines, "twice").contains(r#""body":"checked""#),
        "{lines:?}"
    );

    let lines = function_lines("function_bodies.rs", &[("THRUST_SPLIT", "2")]);
    let double = function_line(&lines, "double");
    assert!(double.contains(r#""parts":["#), "{lines:?}");
    assert!(
        double.ends_with(r#""verdict":"sat","entered":true}"#),
        "{lines:?}"
    );

    let lines = function_lines(
        "uncalled_generic.rs",
        &[("THRUST_PER_INSTANCE_GENERICS", "1")],
    );
    let id = r#""body":"not_analyzed","reason":"generic, analyzed at each instance a call reaches, and none does","#;
    assert!(function_line(&lines, "id").contains(id), "{lines:?}");
}

/// A checked body is `entered` when a clause made at it is derivable, so that a goal in it would
/// be in the query: functions with no contract that only call each other are not, one that is
/// called is, also when no goal depends on its result, and so is one that no other code names,
/// which `THRUST_CHECK_UNCALLED_FNS` checks as an entry.
#[test]
fn a_function_line_says_whether_the_body_is_entered() {
    let lines = function_lines("entered.rs", &[("THRUST_CHECK_UNCALLED_FNS", "1")]);
    let checked = |entered: bool| {
        format!(
            r#""body":"checked","reason":null,"parts":null,"verdict":"sat","entered":{entered}}}"#
        )
    };
    let never = checked(false);
    let entered = checked(true);
    assert!(
        function_line(&lines, "uncalled").ends_with(&never),
        "{lines:?}"
    );
    assert!(
        function_line(&lines, "entry").ends_with(&entered),
        "{lines:?}"
    );
    assert!(
        function_line(&lines, "called").ends_with(&entered),
        "{lines:?}"
    );
    assert!(
        function_line(&lines, "unused_result").ends_with(&entered),
        "{lines:?}"
    );
    assert!(
        function_line(&lines, "main").ends_with(&entered),
        "{lines:?}"
    );
    let whole = [("THRUST_CHECK_UNCALLED_FNS", "1")];
    let split = [("THRUST_CHECK_UNCALLED_FNS", "1"), ("THRUST_SPLIT", "1")];
    for (env, uncalled) in [
        (&whole[..], "`uncalled`: checked, never entered (sat)"),
        (
            &split,
            "`uncalled`: checked, never entered, in part 1 (sat)",
        ),
    ] {
        let output = report_with("entered.rs", "functions", env);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains(uncalled), "{stderr}");
        assert!(
            stderr.contains("6 functions: 6 checked (2 never entered)"),
            "{stderr}"
        );
    }
}

/// The human report says the same in one note, a line at each function's signature.
#[test]
fn the_human_report_lists_the_functions() {
    let output = report("function_bodies.rs", "1");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("note: thrust: 6 functions: 4 checked, 2 trusted"),
        "{stderr}"
    );
    assert!(
        stderr.contains("`inc`: trusted: #[thrust::trusted]"),
        "{stderr}"
    );
    assert!(stderr.contains("`main`: checked (sat)"), "{stderr}");
}

/// An enum, its constructors and its values are named by their Rust paths, in the constraints
/// and in the values the solver gives.
#[test]
fn enums_read_by_their_paths() {
    let output = report("enum_fail.rs", "template,constraints,failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("fn area(s: {Shape | area.pre(s)})"),
        "{stderr}"
    );
    assert!(stderr.contains("Shape::Rect(2, 3)"), "{stderr}");
    assert!(stderr.contains("std::option::Option::Some(6)"), "{stderr}");
    assert!(!stderr.contains("d_Shape_"), "{stderr}");
}

/// A checked function whose body, or a closure in it, has an `assume!` says how many it is
/// checked under, and JSON gives their spans; the summary counts them. One in a nested `fn` item
/// is that item's alone.
#[test]
fn the_functions_report_lists_the_assumptions() {
    let lines = function_lines("assume.rs", &[]);
    let at = |line, column, end_column| {
        format!(
            r#"{{"file":"tests/report/assume.rs","line":{line},"column":{column},"end_line":{line},"end_column":{end_column}}}"#
        )
    };
    let fixed = format!(
        r#""verdict":"sat","entered":true,"assumes":[{}]}}"#,
        at(3, 5, 44)
    );
    assert!(
        function_line(&lines, "fixed").ends_with(&fixed),
        "{lines:?}"
    );
    let closure = format!(
        r#""verdict":"sat","entered":true,"assumes":[{}]}}"#,
        at(9, 9, 47)
    );
    assert!(
        function_line(&lines, "with_closure").ends_with(&closure),
        "{lines:?}"
    );
    assert!(
        function_line(&lines, "with_closure::{closure#0}").ends_with(&closure),
        "{lines:?}"
    );
    for name in ["outer", "main"] {
        assert!(
            function_line(&lines, name).ends_with(r#""verdict":"sat","entered":true}"#),
            "{lines:?}"
        );
    }
    let inner = format!(
        r#""verdict":"sat","entered":true,"assumes":[{}]}}"#,
        at(19, 9, 48)
    );
    assert!(
        function_line(&lines, "outer::inner").ends_with(&inner),
        "{lines:?}"
    );

    let output = report("assume.rs", "functions");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("note: thrust: 6 functions: 6 checked; 3 `assume!`s"),
        "{stderr}"
    );
    assert!(
        stderr.contains("`fixed`: checked under 1 assumption (sat)"),
        "{stderr}"
    );
    assert!(
        stderr.contains("`with_closure::{closure#0}` assumes this unchecked"),
        "{stderr}"
    );
    assert!(!stderr.contains("`with_closure` assumes"), "{stderr}");
}

/// A function a `macro_rules!` macro writes is listed when it holds an `assume!`, so that the
/// assumption is counted.
#[test]
fn the_functions_report_lists_a_macro_written_function_with_an_assumption() {
    let output = report("assume_in_macro.rs", "functions");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("note: thrust: 2 functions: 2 checked; 1 `assume!`"),
        "{stderr}"
    );
    assert!(
        stderr.contains("`get`: checked under 1 assumption (sat)"),
        "{stderr}"
    );
}

/// A `function` line lists the functions its body calls: a direct call, a trait method called
/// through a type parameter (the trait's method, and the impl's where the body is analyzed at an
/// instance), a closure called through `Fn` (the closure; the calls in its body are its own), a
/// lemma applied in `use_lemma!`, and none for a function nothing calls.
#[test]
fn a_function_line_lists_the_functions_its_body_calls() {
    // The solver cannot read the query over the type parameter, which does not matter here: the
    // calls are those of the analysis, whatever the verdict.
    let output = report_with(
        "function_calls.rs",
        "1",
        &[("THRUST_REPORT_FORMAT", "json")],
    );
    let lines = function_lines_of(&output);
    let at = |line, column, end_line, end_column| {
        format!(
            r#"{{"file":"tests/report/function_calls.rs","line":{line},"column":{column},"end_line":{end_line},"end_column":{end_column}}}"#
        )
    };
    let callee = |name: &str, span: String| format!(r#"{{"fn":"{name}","span":{span}}}"#);
    let calls = |callees: Vec<String>| format!(r#""calls":[{}]}}"#, callees.join(","));
    let helper = callee("helper", at(17, 1, 19, 2));
    let area = callee("Shape::area", at(2, 5, 2, 27));
    let impl_area = callee("<Square as Shape>::area", at(8, 5, 10, 6));
    let apply = callee("apply", at(38, 1, 40, 2));
    let passed_closure = callee("passes_closure::{closure#0}", at(47, 11, 47, 29));
    let expected = [
        ("through_parameter", calls(vec![impl_area, area])),
        (
            "through_closure",
            calls(vec![callee(
                "through_closure::{closure#0}",
                at(26, 15, 26, 33),
            )]),
        ),
        ("through_closure::{closure#0}", calls(vec![helper.clone()])),
        (
            "through_lemma",
            calls(vec![callee("trivial", at(15, 1, 15, 16))]),
        ),
        ("uncalled", calls(vec![])),
        // A function item or a closure passed on, or cast to a pointer, is reached too.
        ("passes_item", calls(vec![apply.clone(), helper.clone()])),
        ("passes_closure", calls(vec![apply, passed_closure])),
        ("passes_closure::{closure#0}", calls(vec![helper.clone()])),
        ("through_pointer", calls(vec![helper.clone()])),
        // A closure that only states a formula is not code the body runs.
        ("states_formula", calls(vec![])),
        (
            "main",
            calls(vec![
                helper,
                callee("passes_closure", at(46, 1, 48, 2)),
                callee("passes_item", at(42, 1, 44, 2)),
                callee("states_formula", at(55, 1, 58, 2)),
                callee("through_closure", at(25, 1, 28, 2)),
                callee("through_lemma", at(30, 1, 32, 2)),
                callee("through_parameter", at(21, 1, 23, 2)),
                callee("through_pointer", at(50, 1, 53, 2)),
            ]),
        ),
    ];
    for (name, calls) in expected {
        let line = function_line(&lines, name);
        assert!(line.ends_with(&calls), "{name}: {line}");
    }
}

/// A specification that uses a type without a model says which impl gives it one, as it is written
/// in any module, and only for a type of the program: Thrust cannot analyze every other type.
#[test]
fn a_struct_without_a_model_is_told_the_impl_to_write() {
    let output = report("no_model.rs", "1");
    let stderr = String::from_utf8_lossy(&output.stderr);
    for ty in ["bank::Account", "f64"] {
        let note = format!(
            "note: if `{ty}` is a struct or enum of yours, \
             `impl crate::thrust_models::Model for {ty} {{ type Ty = Self; }}`"
        );
        assert!(stderr.contains(&note), "{stderr}");
    }
}

/// The settings of a solver without refutations that refutes a query of several goals, and answers
/// one of a single goal by `answers`: the first when the number 70707 is in it, the second when
/// not.
fn refutes_together(answers: &str) -> [(&str, &str); 2] {
    let solver = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/solvers/refute-goals-together.sh"
    );
    [("THRUST_SOLVER", solver), ("THRUST_SOLVER_ARGS", answers)]
}

/// Of a query refuted by a solver that gives no refutation, and that `z3` does not read, the goal
/// refuted is found by solving the goals apart, and is the error, without values or a run.
#[test]
fn the_goal_is_named_without_a_refutation() {
    let env = refutes_together("unsat sat");
    let human = report_with("goal_without_refutation.rs", "failure", &env);
    let json_env = [env[0], env[1], ("THRUST_REPORT_FORMAT", "json")];
    let json = report_with("goal_without_refutation.rs", "failure", &json_env);
    let stderr = String::from_utf8_lossy(&human.stderr);
    assert!(
        stderr.contains("verification error: Unsat (thrust: refuted: assertion in `main`)"),
        "{stderr}"
    );
    assert!(
        stderr.contains("tests/report/goal_without_refutation.rs:5:5"),
        "{stderr}"
    );
    assert!(
        stderr.contains("no values or run to show: the solver gives no refutation, and `z3`"),
        "{stderr}"
    );
    let stdout = String::from_utf8_lossy(&json.stdout);
    let failure = stdout.lines().last().unwrap_or_default();
    assert!(
        failure.contains(r#""line":5,"column":5,"#) && failure.contains(r#""run":[]"#),
        "{stdout}"
    );
    let why = r#""no_run":"the solver gives no refutation, and `z3`"#;
    assert!(failure.contains(why), "{stdout}");
}

/// A goal the solver does not decide, here the first asked, does not hide the one it refutes.
#[test]
fn an_undecided_goal_does_not_end_the_search() {
    let env = refutes_together("unknown unsat");
    let output = report_with("goal_without_refutation.rs", "failure", &env);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("tests/report/goal_without_refutation.rs:4:5"),
        "{stderr}"
    );
    assert!(!stderr.contains("by elimination"), "{stderr}");
}

/// The one goal the solver does not decide, the others being satisfied, is named, as what is left.
#[test]
fn a_goal_found_by_elimination_is_said_to_be() {
    let env = refutes_together("unknown sat");
    let output = report_with("goal_without_refutation.rs", "failure", &env);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("tests/report/goal_without_refutation.rs:5:5"),
        "{stderr}"
    );
    assert!(stderr.contains("note: found by elimination"), "{stderr}");
}

/// A solver that satisfies each goal of a query it refutes contradicts itself, which is said.
#[test]
fn a_solver_against_its_own_refutation_is_told() {
    let env = refutes_together("sat sat");
    let human = report_with("goal_without_refutation.rs", "failure", &env);
    let json_env = [env[0], env[1], ("THRUST_REPORT_FORMAT", "json")];
    let json = report_with("goal_without_refutation.rs", "failure", &json_env);
    let told = "on its own the solver satisfies every obligation, against its `unsat`";
    let stderr = String::from_utf8_lossy(&human.stderr);
    assert!(stderr.contains(told), "{stderr}");
    let stdout = String::from_utf8_lossy(&json.stdout);
    assert!(stdout.contains(told), "{stdout}");
}

/// The search leaves `THRUST_OUTPUT_DIR` as the run without the report does: the preprocessor's
/// output there is that of the whole query.
#[test]
fn the_search_does_not_overwrite_the_preprocessor_s_output() {
    let dir = tempfile::tempdir().unwrap();
    let [solver, answers] = refutes_together("unsat sat");
    let written = |items: &str| {
        let out = dir.path().join(format!("out-{items}"));
        std::fs::create_dir(&out).unwrap();
        let env = [
            solver,
            answers,
            ("THRUST_PREPROCESSOR", "cat"),
            ("THRUST_OUTPUT_DIR", out.to_str().unwrap()),
        ];
        let output = report_with("goal_without_refutation.rs", items, &env);
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
        let query = std::fs::read_to_string(out.join("preproc_output.smt2")).unwrap();
        (query, stderr)
    };
    let (searched, stderr) = written("failure");
    assert!(stderr.contains("refuted: assertion in `main`"), "{stderr}");
    assert_eq!(searched, written("functions").0);
}

/// A failure in a function the report does not list, one a macro writes or one outside
/// `THRUST_REPORT_ONLY`, is shown where it is.
#[test]
fn a_failure_in_an_unlisted_function_is_at_its_place() {
    let refuted = "Unsat (thrust: refuted: assertion in `over_five`)";
    let place = "tests/report/failure_in_macro_fn.rs:15:1\n";
    let output = report("failure_in_macro_fn.rs", "1");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains(refuted), "{stderr}");
    assert!(stderr.contains(place), "{stderr}");
    assert!(stderr.contains("over_five.bb0(x = 1"), "{stderr}");
    assert!(stderr.contains("2 functions: 2 checked"), "{stderr}");
    let only = [("THRUST_REPORT_ONLY", "innocent")];
    let output = report_with("failure_in_macro_fn.rs", "template,failure", &only);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains(place), "{stderr}");
    assert!(!stderr.contains("thrust: `over_five`"), "{stderr}");
}

/// The run of a goal whose clauses `z3` reads is `z3`'s, though `z3` does not read the query.
#[test]
fn z3_gives_the_run_of_a_goal_found_apart() {
    let env = refutes_together("unsat sat");
    let output = report_with("goal_z3_reads.rs", "failure", &env);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("verification error: Unsat (thrust: refuted: ensures in `twice`)"),
        "{stderr}"
    );
    assert!(stderr.contains("where it fails: "), "{stderr}");
    assert!(
        stderr.contains("how `z3` (asked for the run, as the solver gives none) reaches it"),
        "{stderr}"
    );
}

/// A solver that gives no model leaves the inferred contracts and invariants out: the report
/// names the functions they are of and says why, once, rather than nothing.
#[test]
fn contracts_the_solver_gives_no_model_of_are_named() {
    let solver = concat!(env!("CARGO_MANIFEST_DIR"), "/scripts/answer-sat.sh");
    let output = report_with("inferred_pass.rs", "1", &[("THRUST_SOLVER", solver)]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    let note = "note: thrust: what the solver inferred for `uncalled`, `double` is not shown: the \
                solver gave no model (only `z3` is asked for one)";
    assert_eq!(stderr.matches(note).count(), 1, "{stderr}");
}

/// The contract of an impl's method that does not refine the trait's, which a std trait's
/// `#[thrust::callable]` spec leaves to the impl, fails at the method, with the annotation the
/// clause checks: its own `requires`.
#[test]
fn a_contract_not_refining_the_traits_is_reported_at_the_method() {
    let goals = [("THRUST_SPLIT", "2"), ("THRUST_SPLIT_GOALS", "1")];
    let output = report_with("impl_refinement.rs", "failure", &goals);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("refuted: the trait's `requires` implying the impl's in `<Count as "),
        "{stderr}"
    );
    assert!(
        stderr.contains("tests/report/impl_refinement.rs:17:5\n"),
        "{stderr}"
    );
    assert!(
        stderr.contains("16 |     #[thrust_macros::requires(i > 10)]\n"),
        "{stderr}"
    );
}

/// The check of a logic function's definition is at the function, not at the code whose use of
/// it first defined it.
#[test]
fn a_logic_function_outside_its_type_is_reported_at_the_function() {
    let output = report("logic_fn_result.rs", "failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("refuted: result within its type in `one_less`)"),
        "{stderr}"
    );
    assert!(
        stderr.contains("tests/report/logic_fn_result.rs:2:4\n"),
        "{stderr}"
    );
    assert!(
        stderr.contains("where it fails: n = 0, result = -1"),
        "{stderr}"
    );
}

/// The range of an unsigned difference is an obligation of its own kind, not a mere statement.
#[test]
fn an_underflow_is_an_overflow_check() {
    let output = report("underflow.rs", "failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("refuted: overflow check in `previous`"),
        "{stderr}"
    );
    assert!(stderr.contains("where it fails: n = 0"), "{stderr}");
}

/// The precondition that an array of function pointers cannot keep is named with what keeps it.
#[test]
fn a_function_pointer_in_an_array_is_named() {
    let output = report("fn_pointer_in_array.rs", "failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains(
            "refuted: a function pointer in an array, whose elements' type states no precondition"
        ),
        "{stderr}"
    );
    assert!(
        stderr.contains("tests/report/fn_pointer_in_array.rs:8:"),
        "{stderr}"
    );
}

/// A report of other items leaves a failure without its obligation, so the option showing it is
/// named; one that shows failures does not name it.
#[test]
fn the_option_showing_failures_is_named_until_it_is_set() {
    for (items, named) in [
        ("functions", true),
        ("inferred", true),
        ("failure", false),
        ("1", false),
    ] {
        let output = report("underflow.rs", items);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr.contains("thrust: set `THRUST_REPORT=1`"),
            named,
            "{items}: {stderr}"
        );
    }
}

/// The keys of a report's objects, by the object's place in its line (`failure.run[].span`).
type Keys = BTreeMap<String, BTreeSet<String>>;

/// Adds the keys of each object in `value`, which is at the place `at`.
fn add_keys(at: &str, value: &serde_json::Value, keys: &mut Keys) {
    match value {
        serde_json::Value::Array(items) => {
            for item in items {
                add_keys(&format!("{at}[]"), item, keys);
            }
        }
        serde_json::Value::Object(fields) => {
            let own = keys.entry(at.to_owned()).or_default();
            own.extend(fields.keys().cloned());
            for (name, field) in fields {
                add_keys(&format!("{at}.{name}"), field, keys);
            }
        }
        _ => {}
    }
}

/// The version a JSON report gives and the keys of its objects.
fn format_of(report: &str) -> (serde_json::Value, Keys) {
    let mut keys = Keys::new();
    let mut version = serde_json::Value::Null;
    for line in report.lines() {
        let line: serde_json::Value = serde_json::from_str(line).unwrap();
        let kind = line["kind"].as_str().unwrap().to_owned();
        if kind == "report" {
            version = line["version"].clone();
        }
        add_keys(&kind, &line, &mut keys);
    }
    (version, keys)
}

/// The reports `editors/vscode` keeps for its tests have the fields Thrust writes, so that those
/// tests check the format of this Thrust.
#[test]
fn the_extension_s_captured_reports_have_this_format() {
    let fixtures =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("editors/vscode/test/fixtures");
    // Together every kind of line `THRUST_REPORT=1` writes.
    for (program, case, split) in [("safe.rs", "safe", "0"), ("unsafe.rs", "split", "2")] {
        let output = report_with(
            fixtures.join(program).to_str().unwrap(),
            "1",
            &[("THRUST_REPORT_FORMAT", "json"), ("THRUST_SPLIT", split)],
        );
        let captured = std::fs::read_to_string(fixtures.join(case).join("report.jsonl")).unwrap();
        let (version, keys) = format_of(&String::from_utf8_lossy(&output.stdout));
        let (captured_version, captured_keys) = format_of(&captured);
        let help = "the report's format changed: capture the reports again with \
                    editors/vscode/test/capture.sh and capture-cargo.sh, run the extension's tests \
                    and change editors/vscode/src/format.ts as they say";
        assert_eq!(version, captured_version, "{case}: {help}");
        // An object only one of the two runs has (a value of the solver's) tells nothing; one of
        // a new field is in the keys of the object holding it.
        let lines = |keys: &Keys| -> Vec<String> {
            keys.keys()
                .filter(|at| !at.contains('.'))
                .cloned()
                .collect()
        };
        assert_eq!(lines(&keys), lines(&captured_keys), "{case}: {help}");
        for (at, own) in &keys {
            if let Some(captured) = captured_keys.get(at) {
                assert_eq!(own, captured, "{case}: `{at}`: {help}");
            }
        }
    }
}

/// The failure in `fixture`, with what it shows of the program when `outcome` is asked for, as
/// `THRUST_CALL_RESULT_DIRECT` is unset and set, which decides whether the goals of a loop entered
/// from a call are about the call's result itself.
fn failures_in_both_modes(fixture: &str, overflow_checks: &str, outcome: bool) -> [String; 2] {
    [None, Some(("THRUST_CALL_RESULT_DIRECT", "1"))].map(|direct| {
        let asked = outcome.then_some(("THRUST_REPORT_OUTCOME", "1"));
        let env: Vec<_> = direct.into_iter().chain(asked).collect();
        let mut command = report_command(fixture, "failure", &env);
        command.args(["-C", overflow_checks]);
        String::from_utf8_lossy(&command.output().unwrap().stderr).into_owned()
    })
}

/// The program is said to fail only when the refutation is a run of it. A contract or invariant
/// that says nothing, not even that it assumes something, still stands between the two.
#[test]
fn only_a_refutation_that_is_a_run_is_said_to_fail() {
    for (fixture, said) in [
        ("outcome/wrong_program.rs", "`main()` panics here"),
        // Nothing calls it with 100, so the program as a whole may be right.
        (
            "outcome/wrong_function.rs",
            "`small(100_i64)` panics here, so the function is wrong or its `requires` allows too \
             much",
        ),
        (
            "outcome/broken_contract.rs",
            "the written contract this checks is broken in the run of `main()`, which need not \
             panic",
        ),
    ] {
        let said = format!("likely wrong, not confirmed by a run: {said}");
        for stderr in failures_in_both_modes(fixture, "overflow-checks=off", true) {
            assert!(stderr.contains(&said), "{stderr}");
        }
    }
    for (fixture, weak) in [
        ("outcome/weak_contract.rs", "the contract of `five`"),
        ("outcome/weak_invariant.rs", "a loop invariant"),
    ] {
        for stderr in failures_in_both_modes(fixture, "overflow-checks=off", true) {
            assert!(!stderr.contains("likely wrong"), "{stderr}");
            assert!(stderr.contains("the program may be right"), "{stderr}");
            assert!(stderr.contains(weak), "{stderr}");
            assert!(stderr.contains("a run of `main()` tells"), "{stderr}");
        }
    }
}

/// The constraints go on after a check of rustc's that fails, and the run panics there: a contract
/// refuted past one may be kept.
#[test]
fn no_contract_is_said_to_be_broken_past_a_check() {
    for (fixture, overflow_checks, check) in [
        (
            "ensures_after_overflow_check.rs",
            "on",
            "overflow check of Add",
        ),
        (
            "requires_after_overflow_check.rs",
            "on",
            "overflow check of Add",
        ),
        (
            "ensures_after_division_check.rs",
            "on",
            "overflow check of Div",
        ),
        (
            "ensures_after_division_check.rs",
            "off",
            "overflow check of Div",
        ),
    ] {
        let fixture = format!("outcome/{fixture}");
        let overflow_checks = format!("overflow-checks={overflow_checks}");
        for stderr in failures_in_both_modes(&fixture, &overflow_checks, true) {
            assert!(!stderr.contains("likely wrong"), "{fixture}: {stderr}");
            let rests_on = format!("the {check}, where the run may panic first");
            assert!(stderr.contains(&rests_on), "{fixture}: {stderr}");
        }
    }
}

/// A panic past a check of rustc's is said to be there or at the check, and JSON has the check;
/// that of the check itself, a goal of its own here, is there.
#[test]
fn a_panic_past_a_check_may_be_at_the_check() {
    for direct in ["0", "1"] {
        let env = [
            ("THRUST_REPORT_OUTCOME", "1"),
            ("THRUST_CALL_RESULT_DIRECT", direct),
            ("THRUST_SPLIT", "2"),
            ("THRUST_SPLIT_GOALS", "1"),
        ];
        let run = |format| {
            let env = [&env[..], &[("THRUST_REPORT_FORMAT", format)]].concat();
            let fixture = "outcome/panic_after_overflow_check.rs";
            let mut command = report_command(fixture, "failure", &env);
            command.args(["-C", "overflow-checks=on"]).output().unwrap()
        };
        let output = run("human");
        let stderr = String::from_utf8_lossy(&output.stderr);
        for said in ["panics here\n", "panics here or at a check before it\n"] {
            assert_eq!(stderr.matches(said).count(), 1, "{said}: {stderr}");
        }

        let output = run("json");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let lines = stdout.lines().filter(|l| l.contains(r#""kind":"failure""#));
        let mut checks_before: Vec<(String, usize)> = lines
            .map(|line| {
                let failure: serde_json::Value = serde_json::from_str(line).unwrap();
                assert_eq!(failure["outcome"]["conclusion"], "program_fails", "{line}");
                let checks = failure["outcome"]["checks_before"].as_array().unwrap();
                (
                    failure["obligation"].as_str().unwrap().to_owned(),
                    checks.len(),
                )
            })
            .collect();
        checks_before.sort();
        let expected = [("assertion", 1), ("overflow check of Add", 0)];
        assert_eq!(checks_before, expected.map(|(o, n)| (o.to_owned(), n)));
    }
}

/// What a refutation shows is said only when it is asked for.
#[test]
fn the_outcome_is_an_option() {
    let json = |outcome: &str| {
        let env = [
            ("THRUST_REPORT_FORMAT", "json"),
            ("THRUST_REPORT_OUTCOME", outcome),
        ];
        let output = report_with("outcome/weak_contract.rs", "failure", &env);
        let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
        let failure = stdout.lines().find(|l| l.contains(r#""kind":"failure""#));
        let mut failure: serde_json::Value = serde_json::from_str(failure.unwrap()).unwrap();
        let outcome = failure.as_object_mut().unwrap().remove("outcome");
        (failure, outcome)
    };
    let (failure, outcome) = json("1");
    let outcome = outcome.unwrap();
    assert_eq!(outcome["conclusion"], "not_proved");
    assert_eq!(outcome["rests_on"][0]["what"], "the contract of `five`");
    assert_eq!(outcome["start"]["call"], "main()");
    assert_eq!(json("0"), (failure, None));
    for stderr in failures_in_both_modes("outcome/weak_contract.rs", "overflow-checks=off", false) {
        assert!(stderr.contains("thrust: refuted: assertion"), "{stderr}");
        assert!(!stderr.contains("not proved"), "{stderr}");
    }
}

/// What a goal checks is the invariant of the loop entered, also where the code before the loop
/// ends in a call or in an assertion of rustc's.
#[test]
fn a_loop_entered_from_a_call_or_an_assertion_checks_its_invariant() {
    for fixture in [
        "loop_after_weak_result.rs",
        "loop_after_ensures_result.rs",
        "loop_after_division.rs",
        "loop_after_division_in_main.rs",
        "loop_after_addition_in_main.rs",
    ] {
        for stderr in failures_in_both_modes(fixture, "overflow-checks=on", true) {
            assert!(!stderr.contains("likely wrong"), "{fixture}: {stderr}");
            assert!(stderr.contains("not proved:"), "{fixture}: {stderr}");
            assert!(
                stderr.contains("refuted: loop entry in"),
                "{fixture}: {stderr}"
            );
        }
    }
}
