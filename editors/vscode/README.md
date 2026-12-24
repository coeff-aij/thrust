# Thrust for VS Code (prototype)

Runs Thrust on the Rust file in the editor, or with `cargo check` on the cargo workspace it
belongs to, and shows its report (`THRUST_REPORT=1`, `THRUST_REPORT_FORMAT=json`) where the
code is.

## Install

Quick start: build Thrust (`cargo build` at the repository root), install z3, set `thrust.command`
(see Settings) to run the built `thrust-rustc` through `rustup run nightly-2025-09-08`, open a
Rust file or a cargo workspace and save it: the Testing view then lists each function as passed
(green) or failed (red, with the diagnostic at the failing clause), and the status bar shows the
verdict.

To build the extension, in this directory:

```sh
npm install
npm run compile
npm test
```

Then either:

- run it from this directory: `code --extensionDevelopmentPath="$PWD" <folder>` opens a window of
  VS Code with it, installing nothing; or
- package and install it: `npm run package` (vsce, which needs Node 20 or later) writes
  `thrust-vscode-0.0.1.vsix`, which `code --install-extension thrust-vscode-0.0.1.vsix` (or
  "Extensions: Install from VSIX...") installs.

The extension runs the programs its settings name, which a workspace's `.vscode/settings.json` can
set, so it is off in a workspace that is not trusted.

## What it shows

- a refuted obligation as an error at its span, with the values where it fails, the constraint
  and its part, and as related information the annotation it checks (an `ensures`, or the
  callee's `requires` of a precondition), the written contracts the run assumes at calls, the
  premises of the refuted constraint at the code they were made at, and the facts of the run
  reaching it at the code of the constraint that derived each; an obligation the solver gives no
  refutation of says why it has no values and no run (`no_run`), and whether it is only found by
  elimination (`by_elimination`: the solver satisfies every other one, and does not decide it);
- a part of the constraints without an answer (a timeout) as a warning at the first line of each
  of its functions, or with `thrust.splitGoals` at the obligation, with what the solver answered
  (`Timeout(30s)`, the part line's `message`), and a whole query without an answer alike;
- a query or a part refuted with no failing obligation to show, as an error with the report's
  reason (`no_failure`), and what z3 answered when asked of it (`z3_answer`);
- rustc's own errors at their spans; its `verification error` is left out, since the report
  places the same failure;
- the inferred contract of each function and invariant of each loop as an inlay hint at the end
  of its line, and in full (template, solution) on hover;
- the counterexample's facts as inlay hints on the lines of the constraints that derived them,
  each variable once with its values from the last fact back (`i = 1 ← 0`), so a loop header
  shows its iterations, and the facts in full on hover;
- the status of each function in the Testing view, as Dafny's extension shows its methods: an
  item per file or crate with the run's verdict, and under it an item per function of the
  report's `function` lines, with the gutter icons the Testing view puts at each. A function
  passes only when its body is `checked` and entered and its query or parts are `sat`; it fails
  at each refutation of its own (in its span and in no function inside it, a closure's counting
  for the function around it too); a checked body with neither is errored (no answer, or a
  refutation elsewhere in its query); a body not checked (`trusted`, `unselected`,
  `not_analyzed`), or checked but entered by nothing analyzed, so that no obligation in it was
  decided, is skipped with the reason as the item's description, and so is a file or a crate no
  function of which was verified. A crate of the workspace the check did not reach (a crate it
  depends on failed) is skipped with its functions; where the last run left findings in it, a
  warning says that it has no result. The item of a function defined inside another cannot be run
  on its own;
- the verdict of the run in the status bar, with the name of the file, the workspace or the
  function run and how many functions were not checked (`safe, 1 never entered · main.rs`), and on
  hover what decided it and the functions verified, per crate. It is `safe` only when Thrust, or
  cargo, ended with success, every crate it was asked about left a report that was read whole and
  is `sat`, and some function was verified. Otherwise it is the worst of the crates' (`unsafe`,
  then `error`, then `unknown`): a refutation; a compile error, a crash of Thrust with its
  message, or a report that cannot be read; no answer, or a crate not reached. A run of one
  function has that function's status, or the error that kept it from one. Clicking it opens the
  run's command and output.

Saving a file marks what its workspace's last run (or that of the files run on their own beside
it) shows as outdated until the next run: the Testing view's results, the diagnostics' source,
the hints and the status bar.

A code lens "Verify this function" above each function (but those compiled for tests only, under
`#[cfg(test)]` or `#[test]`, which `cargo check` leaves out), and the run button of a function's
item in the Testing view, run Thrust with `THRUST_VERIFY_ONLY` set to that function's path (`f`,
`m::f`, `m::Type::method`; an impl is named by its self type, see `src/analyze/selection.rs`), so
only its body is checked and its callees' written contracts are trusted. Such a run updates the
status of that function's item from the `function` line of its name whose span starts at its
`fn` line; without one (a function not compiled) the item errs. When its report can be
read, it replaces the diagnostics and hints on the function's lines and rustc's diagnostics in
its crate's files; otherwise (a compile error, an entry selecting nothing) it keeps them and adds
its errors. Nothing is run while a Rust file of the run's workspace (or of the file's directory)
has unsaved changes, since Thrust checks the files as saved, and a run's result is dropped when
one of them changed during it. A run of the whole checks every function, whatever
`THRUST_VERIFY_ONLY` `thrust.env` sets.

It reads version 4 of the report, the `version` of its first line, with columns counted as that
line's `columns` says, `{"base":1,"unit":"char","end":"exclusive"}`, and resolves the report's
files against the `root` that line gives. A report without that line, of another version, with
other columns, or without a field the extension reads (`src/format.ts`) is shown as an error and
not read.

## Files and cargo workspaces

When the workspace folder has a `Cargo.toml` and the file is under a lib or bin target of the
workspace (`cargo metadata --no-deps`), a run is `cargo check --workspace --keep-going
--message-format=json`, and a function's run `cargo check -p <package> --lib` (or `--bin
<name>`) with `THRUST_VERIFY_ONLY` for that target's crate. `RUSTC` is
`bin/thrust-rustc-cargo`, which runs `thrust.command` with cargo's arguments and then
`thrust.extraArgs`, as the `README.md` and `tests/cargo.rs` of this repository set `RUSTC` to
`thrust-rustc`, and in addition, for each crate:

- writes the JSON report Thrust prints on standard output (it is run without
  `THRUST_REPORT_FILE`) to `<package>.<crate>.<crate type>.jsonl` in `target/thrust/reports`;
- sets `THRUST_VERIFY_ONLY` for the selected crate only, so a function's run of a binary leaves
  the package's library (built as its dependency) whole;
- writes into the crate's dep-info as `env-dep` lines, as rustc does for `env!`, what decides a
  verdict that Thrust does not record itself: the command and the size and modification time of
  its files (another build behind the same path of a binary Thrust records), the extra
  arguments, the size and modification time of the solver binary `THRUST_SOLVER` names (`z3`),
  and the variables of `thrust.env` that are not Thrust's, with the values cargo ran it with.

Thrust records its `THRUST_` variables, its binary and thrust-macros in the dep-info and writes
a crate's metadata when it verifies, so a crate using another of the workspace compiles, and
cargo finds a crate fresh at the next check when nothing it reads changed; its report from the
check that made it so stays. The wrapper changes no variable Thrust reads but the selected
crate's `THRUST_VERIFY_ONLY`, as cargo compares the recorded values with its own; the extension
runs cargo without `THRUST_REPORT_FILE` and refuses one in `thrust.env`.

The extension reads the report of each crate cargo's messages name (told apart by package),
with the crate's own diagnostics from those messages; in a function's run only the selected
target's. cargo has no message of a crate whose compiler crashed or was killed; it is the one its
standard error says it `could not compile`. A crate cargo did not compile though its report is
`sat` is an error; a build script's errors are shown as its own. The build goes to `target/thrust`, apart from the workspace's own builds, as Kani's (`target/kani`)
and Flux's (`target/flux`) do. Any other file is run on its own, as `thrust-rustc <file>` from
its directory, with the file's name as the last argument after `--error-format=json --out-dir
<temporary directory>`, so rustc's output files do not land next to the source.

## Settings

- `thrust.command`: the program and its leading arguments. `thrust-rustc` needs the
  toolchain's libraries, so outside `cargo run` call it through `rustup`, with the toolchain of
  `rust-toolchain.toml`:
  `["rustup", "run", "nightly-2025-09-08", "/path/to/thrust/target/debug/thrust-rustc"]`.
- `thrust.cargoCommand` (default `["cargo"]`): the program running cargo, such as `["cargo",
  "+nightly-2025-09-08"]`.
- `thrust.extraArgs` (default `-Awarnings -C debug-assertions=off`): arguments before the file,
  such as `--crate-type lib` for a file without `main`; in a cargo workspace they follow cargo's
  arguments of each crate, so they must not name the crate type.
- `thrust.env`: further variables, such as `THRUST_SOLVER_TIMEOUT_SECS`.
- `thrust.split`, `thrust.cacheDir`: `THRUST_SPLIT` and `THRUST_CACHE_DIR` (relative to the
  workspace folder), to solve the parts on their own and keep their verdicts between saves.
- `thrust.splitGoals` (default off): `THRUST_SPLIT_GOALS`, with `thrust.split`, to solve each
  obligation on its own: every refuted one is shown, not one per query or part, and one without
  an answer is a warning at its own place.
- `thrust.verifyOnSave` (default on), `thrust.timeoutSecs` (default 300), `thrust.inlayHints`
  (default on), `thrust.codeLens` (default on).

The command "Thrust: Verify current file" runs it by hand: the file, or the cargo workspace.

## Tests

`npm test` compiles and runs the unit tests under plain `node --test`. They read outputs of real
Thrust runs with `z3`, kept in `test/fixtures/<case>/` (the report, rustc's JSON diagnostics on
standard error and the exit status) for the programs next to them: `safe`, `safe-split`
(`THRUST_SPLIT=2`, inferred contracts per part), `unsafe` (one refutation of an `ensures`),
`split` (`THRUST_SPLIT=2`, a refutation per refuted part, a loop's iterations), `unknown` (the
whole query times out), `unknown-split` (a part times out), `unknown-goals` (a goal of
`THRUST_SPLIT_GOALS` times out), `uncalled` (a function nothing analyzed enters), `contracts` (an assertion relying on
a written contract), `precondition` (a refuted `requires`), `eliminated`, `no-run`, `no-failure` and
`no-failure-split` (`goals.rs` with stand-in solvers that refute it without a refutation), `broken`
(a compile error) and `crash` (a panic of Thrust), with
synthetic variants of them (another version or column unit, each verdict, a refuted part without
a refutation, run steps of several unknowns on one line), and runs of one function
(`THRUST_VERIFY_ONLY`): `only-main` and `only-main-split` (`main` of `safe.rs`, in one query and
split), of `trusted.rs`, `only-trusted` and `only-trusted-split` (a `#[thrust::trusted]`
function with a broken `ensures`) and `only-twin-split` (a function with a `#[cfg(test)]` twin),
and of `nested.rs`, `only-nested` and `only-nested-split` (a trusted function with a function
defined inside it, which is checked).
`test/capture.sh <thrust-rustc command>` captures them again, writing the report's root as `.`.
The test `the_extension_s_captured_reports_have_this_format` of `tests/report.rs` runs Thrust on
two of the programs and fails when its report has other fields than the captured ones; captured
again, a field `src/format.ts` does not know fails `npm test`.

`test/fixtures/cargo/workspace` is a workspace of three packages, `arith` (a library with a
module, an inherent and a trait impl, all verified), `app` (a binary using `arith`, with a
refuted `ensures`) and `both` (a library and a binary). `test/capture-cargo.sh <thrust-rustc
command>` captures its `cargo metadata` and, through `bin/thrust-rustc-cargo`, cargo's
messages, exit status and reports of `check` (the workspace), `check-again` (the same check
again: the verified crates fresh), `check-split` (`THRUST_SPLIT=2`), `only` (`Pair::scale` in
`arith`), `only-bin` (`helper` in the binary of `both`), `check-after-only` (the workspace
again: the crates checked under a selection run, `both`'s library stays fresh) and `check-crash`
(with the feature of `app` that has a function Thrust panics on), one after the other on one target and report directory, writing the workspace as `/workspace`. The tests read the crates' runs, verdicts and functions' statuses from them, the
wrapper is run with a stand-in compiler (`test/fake-rustc.js`), and the functions of a file and
their paths are read from the fixture's sources and from synthetic ones.

The runners' tests replay the cases through `test/fake-thrust.js` and `test/fake-cargo.js`.
`test/extension.test.ts` runs the compiled extension under a stub of the VS Code API
(`test/vscode-stub.js`) on a copy of the workspace with the fake cargo, and on single files with
the fake Thrust: a run of the workspace, of one function, one not reaching a crate, one without a
report, one Thrust panics in, one cargo fails, one without `thrust-rustc`, a report without a
field, an unsaved file, a file changed during a run, invalidation on save and at a run's start,
a run stopped from the Testing view, the status bar of a function's run, a nested function's
item, rustc's diagnostics replaced, and "run all". The wrapper's escaping is tested with each awk
and sed installed (mawk, busybox here). `node test/drive-real.js <thrust-rustc> [split]` drives
it the same way with a real `thrust-rustc` on the workspace and on `unsafe.rs`, `trusted.rs` and
`nested.rs`, and prints the Testing view's states and the diagnostics after each step; it is not part of `npm
test`. None of these starts VS Code.

`npm run test:host` runs `host-test/suite.ts` in the extension host of a real VS Code, on `safe.rs`
and `unsafe.rs`: the diagnostics, the inlay hints and the code lenses the editor gets. Without a
display, `xvfb-run -a npm run test:host`. It needs Node 24.5 and downloads the VS Code
`host-test/run.ts` names to `.vscode-test`, or takes the one
`VSCODE_EXECUTABLE` names (`/usr/share/code/code`), and replays the captured runs, or with
`THRUST_RUSTC=<thrust-rustc>` runs Thrust.

## Limits

- A crate calling a function of another crate fails with ``no specification of `arith::inc` ``:
  Thrust does not carry a crate's contracts to the crates using it. A crate using another's
  types compiles. A crate whose verification fails writes no metadata, so the crates using it
  are not checked (skipped).
- The solver behind a script (a container's image) is not told apart; change
  `THRUST_CACHE_SALT` with it.
- The functions for the code lens are read from the text, not by the compiler: functions in
  function bodies or made by macros have no lens, a module file is placed by its path (`#[path]`
  is not read), a module file shared by a library and a binary in one directory is taken as the
  library's, and an impl of a type alias is named by the alias where Thrust names the type.
- A function's run also checks the bodies of the other functions without a written contract, but
  only the selected function's lines are updated. In one query (without `thrust.split`) a
  refutation decides only its own function; the others of the query are undecided.
- In a cargo workspace, dependencies outside the workspace are verified too, without a report,
  as Thrust verifies every crate it compiles.
- A failing `ensures` is at the function's signature, as the report's `failure` span and
  rustc's error give it, not at the `return` that breaks it; the annotation is related
  information.
- A premise without an unknown has no span; only those with one are related information.
- Refutations and inferred contracts come only with `z3`; with PCSat only the verdicts and the
  parts are shown.
- Hints and hovers stay at the lines of the run when the file is edited; they are replaced at the
  next run. A file changed outside VS Code marks nothing outdated.
- Two files run on their own that share a module (`mod m;`) share its diagnostics and hints: a run
  of one replaces those the other left there.
- A file of a cargo package outside its lib and bin targets (`tests/`, `examples/`, `benches/`,
  `build.rs`) is run as a crate of its own, without the package's dependencies, so it may give
  compile errors `cargo` does not.
