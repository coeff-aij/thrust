#!/usr/bin/env python3
"""Applies the machine-applicable suggestions of the `thrust::` spec-style lints.

usage: scripts/apply_spec_style_fixes.py [--list] [--source-dir DIR]... <thrust-rustc> <rustc arguments...>

Compiles the crate as `<thrust-rustc> --error-format=json -W thrust::negated_implication
-W thrust::noncanonical_bounds <rustc arguments...>` and rewrites the source files by the
suggestions of those two lints, in rounds until a compilation brings none. Suggestions of any
other diagnostic are ignored. A suggestion is taken only if its span is written in a file under
a source directory (by default the directory of the root `.rs` file among the arguments; give
`--source-dir` for modules outside it) and is not the result of a macro expansion, so the
`std.rs` the driver injects is never edited. A round that has an error stops without editing, and
after the last round one more compilation must have no suggestion and no error. With `--list`
nothing is written: the edits of the first round are printed as `file:start-end replacement`.
The lints need no solver: set `THRUST_SOLVER=scripts/answer-sat.sh`, which answers `sat` to every query. Run it once per root of the crate; a file
shared by several roots is fixed by the first.
"""
import json
import os
import subprocess
import sys
import tempfile

LINT_CODES = ["thrust::negated_implication", "thrust::noncanonical_bounds"]
MAX_ROUNDS = 10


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


def compile_crate(command, source_dirs):
    """The set of edits of the lints and whether the compilation reported an error."""
    result = subprocess.run(command, capture_output=True, text=True)
    edits = set()
    has_error = False
    for line in result.stderr.splitlines():
        if not line.startswith("{"):
            continue
        try:
            diagnostic = json.loads(line)
        except json.JSONDecodeError:
            continue
        if diagnostic.get("$message_type") != "diagnostic":
            continue
        has_error |= diagnostic.get("level") in ("error", "error: internal compiler error")
        edits.update(lint_edits(diagnostic, source_dirs))
    return edits, has_error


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


def main():
    list_only, source_dirs, arguments = parse_arguments(sys.argv[1:])
    flags = [f"-W{code}" for code in LINT_CODES]
    command = [arguments[0], "--error-format=json", *flags, *arguments[1:]]
    for _ in range(MAX_ROUNDS):
        edits, has_error = compile_crate(command, source_dirs)
        if has_error:
            sys.exit("the compilation has an error; nothing was edited this round")
        if list_only:
            for file, start, end, text in sorted(edits):
                print(f"{file}:{start}-{end} {text!r}")
            return
        if not edits:
            break
        apply_edits(edits)
    edits, has_error = compile_crate(command, source_dirs)
    if has_error or edits:
        sys.exit("suggestions or errors remain after the last round")


if __name__ == "__main__":
    main()
