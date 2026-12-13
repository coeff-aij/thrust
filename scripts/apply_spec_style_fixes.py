#!/usr/bin/env python3
"""Applies the machine-applicable suggestions of the `thrust::` spec-style lints.

usage: scripts/apply_spec_style_fixes.py <thrust-rustc> <rustc arguments...>

Compiles the crate as `<thrust-rustc> --error-format=json -W thrust::negated_implication
-W thrust::noncanonical_bounds <rustc arguments...>`, rewrites the source files by the
suggestions marked machine-applicable (overlapping ones are left for the next round), and
repeats until a compilation brings none. Only the lints' suggestions are applied, so the result
is the same for the same sources. The solver is not needed for the lints: set `THRUST_SOLVER=true`.
Run it once per root of the crate; a file shared by several roots is fixed by the first.
"""
import json
import subprocess
import sys

LINTS = ["thrust::negated_implication", "thrust::noncanonical_bounds"]
MAX_ROUNDS = 10


def suggestions(diagnostic):
    """The (file, start, end, replacement) edits a diagnostic offers as machine-applicable."""
    for child in diagnostic.get("children", []):
        for span in child.get("spans", []):
            if span.get("suggestion_applicability") != "MachineApplicable":
                continue
            yield span["file_name"], span["byte_start"], span["byte_end"], span["suggested_replacement"]
    for span in diagnostic.get("spans", []):
        if span.get("suggestion_applicability") == "MachineApplicable":
            yield span["file_name"], span["byte_start"], span["byte_end"], span["suggested_replacement"]


def collect_edits(command):
    result = subprocess.run(command, capture_output=True, text=True)
    edits = set()
    for line in result.stderr.splitlines():
        if not line.startswith("{"):
            continue
        edits.update(suggestions(json.loads(line)))
    return edits


def apply_edits(edits):
    """Applies the edits of each file from its end, skipping an edit that overlaps a later one."""
    by_file = {}
    for file, start, end, text in edits:
        by_file.setdefault(file, []).append((start, end, text))
    for file, file_edits in sorted(by_file.items()):
        data = open(file, "rb").read()
        limit = len(data) + 1
        for start, end, text in sorted(file_edits, reverse=True):
            if end > limit:
                continue
            data = data[:start] + text.encode() + data[end:]
            limit = start
        open(file, "wb").write(data)


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    flags = [f"-W{lint}" for lint in LINTS]
    command = [sys.argv[1], "--error-format=json", *flags, *sys.argv[2:]]
    for _ in range(MAX_ROUNDS):
        edits = collect_edits(command)
        if not edits:
            return
        apply_edits(edits)
    sys.exit(f"suggestions remain after {MAX_ROUNDS} rounds")


main()
