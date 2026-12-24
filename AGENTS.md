# AGENTS.md

Everything about the project itself is documented for humans, starting from `README.md`;
read it, the Development section in particular, rather than looking for it here. This file
records only what is easy to get wrong.

## Adding test cases

UI tests live in `tests/ui/`.

Add a test as a pair of files sharing one name: `tests/ui/pass/<name>.rs` headed by
`//@check-pass`, and `tests/ui/fail/<name>.rs` headed by `//@error-in-other-file: Unsat`.
The `fail` file is the `pass` file with the verified property broken as narrowly as
possible, so that the pair pins down both directions of the check.

Format a new test's specifications with `cargo run -p thrust-spec-fmt -- <file>`: CI checks
their layout, and `tests/ui.rs` denies three of the spec-style lints in every test (README,
Specification style).

Do not add tests merely to cover every changed code path or fixed bug. Add a test only
when it protects behavior that could plausibly regress without an obviously incorrect
code change. Similar implementations do not each need separate tests when one
representative case sufficiently exercises the behavior.

## Before adding or extending a feature

List what already exists before writing new code, so that a near copy is merged into one
implementation first. Build the rustdoc JSON once
(`cargo rustdoc --lib -- -Z unstable-options --output-format json --document-private-items`),
then run `scripts/similar_functions.py <terms describing the feature>` (or `--like <existing
function>`), and read the top candidates and the module tree it prints; `--groups` lists the
clusters of similar functions across the crate. The pull request description names the existing
functions checked and says what was reused or merged.

## Specifications in `std.rs`

`std.rs` is injected into every crate Thrust verifies, so a specification there must be
general: it states the function's behaviour faithfully and serves every call site.
A weaker contract that only one proof needs goes in that test's own file, as an extern-spec
wrapper or a local trusted helper, not in `std.rs`.

## Names

A name a change adds or renames (an option or environment variable, an attribute, a module, a
type, a function, a variable) says what the thing is for to its user or caller, so that a reader
can tell without reading the implementation; the technique it uses belongs in its doc comment.
Names nearby that the change adds follow the same choice. Existing names are renamed only in a
change of their own.

## Comments

Fewer comments are better. A code comment means the code itself isn't self-explanatory
and should be rewritten if possible.

## Matches over `Term`, `Formula` and `Sort`

A match whose job is to handle each node lists every variant, with no catch-all arm, so that a new
variant needs a decision there: the one-level child primitives, visit walks, rewrites that rebuild a
node, printers of a whole node, and the code that splits a sort into columns or declares the
datatypes a sort needs. A match that asks about one or a few shapes, such as whether a node needs
parentheses, ends in a catch-all whose default (`None`, `false`, unchanged, the generic branch) is
evidently right.

## Panics on unsupported input

Thrust is under active development, and it is fine for an unsupported or unexpected
construct to reach a `panic!`, an `unimplemented!`, or a failing `unwrap`. Reporting one as
a proper diagnostic instead is fine too. What is not wanted is working around an existing
ICE path: validation passes, `Result` plumbing, or extra layers of processing added only to
keep from reaching it.

## Running the tests on claude.ai/code

Neither prerequisite of `cargo test` is set up in the session container. Install Z3 at the
version `.github/actions/setup-z3` pins for CI.

Without Docker the ui tests that name a CoAR wrapper cannot run; set `THRUST_UI_SKIP_COAR=1`,
as CI does, to run the others.

## Automated review

`.github/workflows/claude-review.yml` reviews a pull request with the Claude API (README, CI).
Each comment is marked `blocking`, `check` or `suggestion`.

The review reads the diff and the code around it and runs nothing. It covers what reading
shows: agreement with the README and this file, design and maintainability, a soundness gap
visible in the code, a test that does not check what it says, at a small fraction of what an
agent's audit costs (each review records its tokens). What needs Thrust or the solver to run
stays with the developer and is not delegated to the review:

- the ui tests the change affects, run locally, including those that name a CoAR wrapper;
- for a change to the analysis or the emitted constraints, an audit by an agent that did not
  write the change: it compares the design with how other verifiers handle the case, writes
  probe programs that try to make Thrust accept a wrong program, and runs them;
- no full `cargo test --test ui` with the CoAR wrappers for the change alone. Pull requests merge
  into `develop` after an independent audit or review and green CI, each feature as its own merge
  commit. `develop` reaches `main` through a release pull request, opened when the maintainer decides on a release:
  - Before it, the full ui suite with the CoAR wrappers and the case-study roots run once on
    `develop`'s head, and the run is compared with the baseline recorded at the previous release.
    A failure is traced from its logs, then the features are run one by one.
  - Its body has one entry per feature merged since the previous release: the background, what
    changed, a small example, the audit and test evidence, and the pull requests that must stay
    together (a stack that only builds as a unit).
  - The maintainer picks the features. One not picked is reverted on `develop` (a revert pull
    request of its merge commit, `git revert -m 1`, or of its whole dependent group) before the
    release pull request merges, so that `main` equals `develop`'s head after the merge. A fix or
    a rework comes back later as a new pull request into `develop`.
  - After the merge, `main` is tagged `release-<YYYY-MM-DD>.<n>` (`n` counts that day's releases from 1) and the run is recorded as the next
    baseline. Only a merged release gets that number: a release pull request, its branch and the
    run of a candidate are named by the `develop` commit they pin. `main` is not run again for a comparison.

Without Docker (claude.ai/code), the CoAR runs go to the person who merges; say in the pull
request which of them did not run.

The Review freshness check fails while the latest review has not seen the pull request's
current `src/`, `thrust-macros/`, `std.rs` or `.github/` (a rebase counts), or while a `blocking`
or `check` comment has no reply (a finding on a file the PR does not change is posted as a
comment on a changed file); its message says which, and a new review or a reply runs it again.

When developing with an agent, use the review as a loop at the points where a coherent set of
commits is pushed, not after every commit; a run with no new commit and no new reply stops
before calling the API. An audit runs alongside the loop or after it, and its fixes go through
the next round:

1. Request a review with `gh workflow run claude-review.yml -f pr=<n>` and wait for the run
   (`gh run list -w claude-review.yml -L 1`, then `gh run watch <id>`).
2. Read the reviews and the comments with their replies:
   `gh api repos/{owner}/{repo}/pulls/<n>/reviews --paginate --jq '.[] | {id, commit_id, body}'` and
   `gh api repos/{owner}/{repo}/pulls/<n>/comments --paginate --jq '.[] | {id, in_reply_to_id, user: .user.login, path, line, body}'`.
3. Check each open comment against the code before acting on it; the reviewer can be wrong.
   Fix a `blocking` comment that holds, confirm or refute a `check`, and take a `suggestion`
   only when it is small and inside the change. Do not edit code outside the change only to
   satisfy a comment. With many comments, give each to its own subagent.
4. Reply to every comment, so the next review knows how it was settled:
   `gh api repos/{owner}/{repo}/pulls/<n>/comments/<id>/replies -f body='Fixed in <pushed sha>: <what changed, path:line>'`
   (written after the push), `Fixed in the description`, `Declined: <reason>`, or
   `Refuted: <evidence>`. A `Fixed in <sha>` reply that names no file and line leaves the comment open. Evidence the
   reviewer can read is a file and line: of this repository, or of the standard library's source
   (`core/src/iter/adapters/zip.rs:305`) for a claim about std; a run's result is evidence it can
   only take as reported.
5. Push and request again. Stop when a review raises no open `blocking` or `check` comment, or
   after three rounds, and leave what remains, the CoAR runs that could not run, and the merge,
   to a person. When the third round still finds the same mechanism broken, take the design to an
   audit or a person instead of patching again. Do not request reviews on duplicate PRs. When a PR
   is abandoned or superseded, copy its open `blocking` findings into its issue or record. After a
   round with nothing open, request another only when later commits change what Thrust does
   (`src/`, `thrust-macros/`, the meaning of a `std.rs` specification) or the review scripts
   (`.github/`), not for
   tests, documentation or ignore reasons.
