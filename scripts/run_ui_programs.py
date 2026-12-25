#!/usr/bin/env python3
"""Compile the programs of the ui tests without verifying them, run each, and list those that panic.

usage: LD_LIBRARY_PATH=$(rustc --print sysroot)/lib
       scripts/run_ui_programs.py --rustc <thrust-rustc> --tests <dir> --out <dir>
           [--overflow-checks on|off] [--jobs N] [--only SUBSTRING] [--list]

A program that Thrust verifies must not panic, so a test under `tests/ui/pass` that panics here is
an error of Thrust, of the solver or of a specification, unless the test means it: its assertion
rests on an `assume!`, a trusted contract or a function `THRUST_VERIFY_ONLY` leaves out, or it
reaches the `unimplemented!()` of a trusted stub. This check shares no code with the encoding, and
a run without a panic proves nothing.

Every `*.rs` file under --tests whose `main` is not empty is compiled as the ui harness does, with
`THRUST_COMPILE_ONLY=1`. A trusted stub that may return any integer or `bool` (`ensures(true)`, no
parameter, `unimplemented!()`) returns a small random value instead, and its program runs 20 times.
`<out>/results.tsv` gets a line per program: path, outcome, first error. The lines of those that panic
are printed too. `--list` only prints the programs that would run.
"""
import argparse
import collections
import concurrent.futures
import os
import pathlib
import re
import shlex
import subprocess

HEADER = re.compile(r"^//@ ?([a-z-]+): ?(.*)$", re.M)
MAIN_THAT_RUNS = re.compile(r"^\s*(pub )?fn main\(\)[^{]*\{(?!\s*\})", re.M)
STUB = re.compile(
    r"(ensures\(true\)\]\s*(?:#\[[^\]]*\]\s*)*(?:pub )?fn \w+\(\) -> (bool|[iu](?:8|16|32|64|128|size)) )"
    r"\{\s*unimplemented!\(\)\s*\}"
)
RANDOM = "::std::hash::BuildHasher::hash_one(&::std::hash::RandomState::new(), 0_u8) % 16"
RUNS_WITH_RANDOM_VALUES = 20


def with_random_stubs(text):
    def random_stub(match):
        signature, result = match[1], match[2]
        if result == "bool":
            return f"{signature}{{ {RANDOM} < 8 }}"
        lowest = 8 if result[0] == "i" else 0
        return f"{signature}{{ ({RANDOM}) as {result} - {lowest} }}"

    return STUB.sub(random_stub, text)


def compile_command(text, source, binary, options):
    headers = HEADER.findall(text)
    flags = [flag for key, value in headers if key == "compile-flags" for flag in shlex.split(value)]
    variables = dict(value.strip().split("=", 1) for key, value in headers if key == "rustc-env")
    edition = next((value.strip() for key, value in headers if key == "edition"), "2021")
    command = [options.rustc, f"--edition={edition}", "-A", "warnings", "-C", "debug-assertions=off", *flags]
    command += ["-C", f"overflow-checks={options.overflow_checks}", "--crate-name", "program"]
    return command + [str(source), "-o", str(binary)], {**os.environ, **variables, "THRUST_COMPILE_ONLY": "1"}


def first_error(output):
    """The first error rustc reports, or where the program panicked, with the line after it."""
    lines = output.splitlines()
    start = next((i for i, line in enumerate(lines) if re.search(r"^thread|\berror\b", line)), None)
    return "" if start is None else " | ".join(lines[start : start + 2])[:300]


def run_program(program, options):
    """The outcome of compiling and running `program`, and its first error."""
    text = program.read_text()
    changed = with_random_stubs(text)
    binary = options.out / "bin" / str(program.relative_to(options.tests)).replace("/", "__").removesuffix(".rs")
    source = program if changed == text else binary.with_suffix(".rs")
    if source != program:
        source.write_text(changed)
    command, env = compile_command(text, source, binary, options)
    try:
        compiled = subprocess.run(command, env=env, capture_output=True, text=True, timeout=300)
        if compiled.returncode != 0:
            return "not compiled", first_error(compiled.stderr)
        for _ in range(1 if source == program else RUNS_WITH_RANDOM_VALUES):
            run = subprocess.run([str(binary)], capture_output=True, text=True, timeout=10, stdin=subprocess.DEVNULL)
            if run.returncode != 0:
                outcome = "panicked" if run.returncode == 101 else f"exit {run.returncode}"
                return outcome, first_error(run.stderr)
        return "ran", ""
    except subprocess.TimeoutExpired as expired:
        return "time limit", pathlib.Path(expired.cmd[0]).name
    finally:
        binary.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--rustc", required=True, type=os.path.abspath)
    parser.add_argument("--tests", required=True, type=pathlib.Path)
    parser.add_argument("--out", required=True, type=pathlib.Path)
    parser.add_argument("--overflow-checks", choices=["on", "off"], default="on")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--only", default="", metavar="SUBSTRING", help="only paths that contain it")
    parser.add_argument("--list", action="store_true")
    options = parser.parse_args()

    programs = [path for path in sorted(options.tests.rglob("*.rs"))
                if options.only in str(path) and MAIN_THAT_RUNS.search(path.read_text())]
    if options.list:
        print(*programs, sep="\n")
        return
    (options.out / "bin").mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
        results = list(pool.map(lambda program: run_program(program, options), programs))
    with open(options.out / "results.tsv", "w") as table:
        for program, (outcome, error) in zip(programs, results):
            line = f"{program.relative_to(options.tests)}\t{outcome}\t{error}"
            print(line, file=table)
            if outcome == "panicked":
                print(line)
    counts = collections.Counter(outcome for outcome, _ in results)
    print(f"{len(programs)} programs:", ", ".join(f"{n} {outcome}" for outcome, n in counts.most_common()))


if __name__ == "__main__":
    main()
