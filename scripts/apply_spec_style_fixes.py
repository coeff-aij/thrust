#!/usr/bin/env python3
"""Applies the machine-applicable suggestions of the `thrust::` spec-style lints.

usage: scripts/apply_spec_style_fixes.py [--list] [--source-dir DIR]... <thrust-rustc> <rustc arguments...>

- Compiles the crate as `<thrust-rustc> --error-format=json -W thrust::negated_implication
  -W thrust::noncanonical_bounds <rustc arguments...>` and rewrites the source files by the
  suggestions of those two lints, in rounds until a compilation brings none; the same sources
  give the same result. Run it once per root of the crate; a file shared by several roots is
  fixed by the first. `LD_LIBRARY_PATH` must name the toolchain's `lib`, as for any run of
  `thrust-rustc`.
- Suggestions of any other diagnostic are ignored. A suggestion is taken only if its span is in
  a real file under a source directory (by default the directory of the root `.rs` file among
  the arguments; `--source-dir` adds others) and is not from a macro expansion, so the `std.rs`
  the driver injects is never edited.
- The compilation runs with `THRUST_SOLVER=scripts/answer-sat.sh`, which answers `sat` to every
  query: no solver runs and no verdict comes out of it. A compilation that exits with a non-zero
  status stops the script without editing in that round; edits of earlier rounds stay applied
  (each is a valid rewrite). After the last round one more compilation must exit 0 with no
  suggestion.
- `--list` writes nothing and prints the edits of the first round as `file:start-end replacement`.
- `python3 -m unittest discover scripts` tests the filter and the parsing.
"""
import json
import os
import subprocess
import sys
import tempfile

LINT_CODES = ["thrust::negated_implication", "thrust::noncanonical_bounds"]
MAX_ROUNDS = 10
ANSWER_SAT = os.path.join(os.path.dirname(os.path.realpath(__file__)), "answer-sat.sh")


def inside(file, source_dirs):
    """Whether `file` is a real file under one of the source directories."""
    path = os.path.realpath(file)
    return os.path.isfile(path) and any(
        os.path.commonpath([path, d]) == d for d in source_dirs
    )


def lint_edits(diagnostic, source_dirs):
    """The (file, start, end, replacement) edits a spec-lint diagnostic offers."""
    if (diagnostic.get("code") or {}).get("code") not in LINT_CODES:
        return
    for child in diagnostic.get("children", []):
        for span in child.get("spans", []):
            if span.get("suggestion_applicability") != "MachineApplicable":
                continue
            if span.get("expansion") is not None:
                continue
            if not inside(span["file_name"], source_dirs):
                continue
            yield (
                os.path.realpath(span["file_name"]),
                span["byte_start"],
                span["byte_end"],
                span["suggested_replacement"],
            )


def parse_diagnostics(stderr):
    """The JSON diagnostics among the lines of rustc's stderr; other lines are skipped."""
    for line in stderr.splitlines():
        if not line.startswith("{"):
            continue
        try:
            diagnostic = json.loads(line)
        except json.JSONDecodeError:
            continue
        if diagnostic.get("$message_type") == "diagnostic":
            yield diagnostic


def compile_crate(command, source_dirs):
    """The set of edits of the lints; exits if the compilation does not succeed."""
    environment = dict(os.environ, THRUST_SOLVER=ANSWER_SAT)
    result = subprocess.run(command, capture_output=True, text=True, env=environment)
    if result.returncode != 0:
        sys.exit(
            f"the compilation exited with status {result.returncode}; edits of earlier rounds "
            f"stay applied, none was made in this one\n{result.stderr[-2000:]}"
        )
    edits = set()
    for diagnostic in parse_diagnostics(result.stderr):
        edits.update(lint_edits(diagnostic, source_dirs))
    return edits


def rewrite(file, data):
    """Replaces the file by `data` through a temporary file in its directory."""
    directory = os.path.dirname(file)
    with tempfile.NamedTemporaryFile("wb", dir=directory, delete=False) as out:
        out.write(data)
    os.replace(out.name, file)


def apply_edits(edits):
    """Applies the edits of each file from its end, skipping an edit that overlaps a later one."""
    by_file = {}
    for file, start, end, text in edits:
        by_file.setdefault(file, []).append((start, end, text))
    for file, file_edits in sorted(by_file.items()):
        with open(file, "rb") as source:
            data = source.read()
        limit = len(data) + 1
        for start, end, text in sorted(file_edits, reverse=True):
            if end > limit:
                continue
            data = data[:start] + text.encode() + data[end:]
            limit = start
        rewrite(file, data)


def parse_arguments(arguments):
    list_only = False
    source_dirs = []
    while arguments and arguments[0].startswith("--"):
        option = arguments.pop(0)
        if option == "--list":
            list_only = True
        elif option == "--source-dir" and arguments:
            source_dirs.append(os.path.realpath(arguments.pop(0)))
        else:
            sys.exit(__doc__)
    if len(arguments) < 2:
        sys.exit(__doc__)
    if not source_dirs:
        roots = [a for a in arguments[1:] if a.endswith(".rs")]
        if not roots:
            sys.exit("no root .rs file among the arguments; give --source-dir")
        source_dirs = [os.path.dirname(os.path.realpath(roots[-1]))]
    return list_only, source_dirs, arguments


def list_edits(command, source_dirs):
    for file, start, end, text in sorted(compile_crate(command, source_dirs)):
        print(f"{file}:{start}-{end} {text!r}")


def apply_in_rounds(command, source_dirs):
    """Applies rounds of edits; whether a compilation brought none within MAX_ROUNDS."""
    for _ in range(MAX_ROUNDS):
        edits = compile_crate(command, source_dirs)
        if not edits:
            return True
        apply_edits(edits)
    return False


def check_no_suggestions_remain(command, source_dirs):
    """After MAX_ROUNDS rounds: one more compilation must bring no suggestion."""
    if compile_crate(command, source_dirs):
        sys.exit(
            f"suggestions remain after {MAX_ROUNDS} rounds; the edits of those rounds "
            "stay applied (each is a valid rewrite)"
        )


def main():
    list_only, source_dirs, arguments = parse_arguments(sys.argv[1:])
    flags = [f"-W{code}" for code in LINT_CODES]
    command = [arguments[0], "--error-format=json", *flags, *arguments[1:]]
    if list_only:
        list_edits(command, source_dirs)
        return
    if not apply_in_rounds(command, source_dirs):
        check_no_suggestions_remain(command, source_dirs)


if __name__ == "__main__":
    main()
