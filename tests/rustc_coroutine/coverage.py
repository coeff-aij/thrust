#!/usr/bin/env python3
"""Which root of the rustc coroutine case study checks which function.

usage: tests/rustc_coroutine/coverage.py reports --emission-diff <scripts dir> --binary <thrust-rustc> --out <dir> [--jobs N]
       tests/rustc_coroutine/coverage.py list <reports dir>
       tests/rustc_coroutine/coverage.py check <reports dir>

`reports` compiles every root under tests/ui/pass/rustc_coroutine/ (the probes included) the way
the ui harness does, with `THRUST_REPORT=functions` and a stub solver, so nothing is solved, and
writes one JSON-lines report per root to <out>. It reuses thrust-research's
`scripts/emission_diff.py` (`--emission-diff` names the directory that holds it).

`list` prints, for every function defined in the case study's sources (compiler/ and thrust/),
the roots that check its body, and the functions no running root checks with the reason. It
writes no file. `check` prints only those functions and exits 1 if any is a gap.

A function that no running root checks is one of
- unselectable: it has no body a root can check: a recursive lemma's `_thrust_lemma_rec_`
  companion (its lemma's root checks the lemma), a trusted raw-pointer cast (ALLOWED_TRUSTED) or
  the ignored `Debug::fmt` of a type;
- parked: only a root headed `//@ignore-on-host` (a draft whose goals the solver does not
  answer yet) checks it;
- a gap: anything else. A new function that a change adds without a root selecting it is a gap.
"""

import argparse
import json
import sys
from pathlib import Path

CASE_STUDY = Path(__file__).resolve().parent
PASS_ROOTS = CASE_STUDY.parent / 'ui' / 'pass' / 'rustc_coroutine'
SOURCE_DIRS = ('compiler/', 'thrust/')
# Trusted bodies the case study allows: a cast through a raw pointer, which Thrust does not analyze.
ALLOWED_TRUSTED = ('IndexSlice::<I, T>::from_raw', 'IndexSlice::<I, T>::from_raw_mut')


def source_path(file):
    """The span's file relative to tests/rustc_coroutine/, or None outside the case study."""
    normalized = str(Path(file))
    marker = 'rustc_coroutine/'
    if marker not in normalized:
        return None
    path = Path(normalized.split('tests/' + marker)[-1] if 'tests/' + marker in normalized else normalized.split(marker)[-1])
    relative = str(Path(*[part for part in path.parts if part != '..']))
    return relative if relative.startswith(SOURCE_DIRS) else None


def is_parked_root(report_name):
    """Whether the root a report came from is headed `//@ignore-on-host`."""
    root = PASS_ROOTS / (report_name.replace('__', '/') + '.rs')
    return any(line.startswith('//@ignore-on-host') for line in root.read_text().splitlines()[:5])


def read_report(path):
    for line in path.read_text().splitlines():
        if line.startswith('{"kind":"function"'):
            yield json.loads(line)


def read_functions(reports_dir):
    """{(fn, file, line): {'checked_by': [root], 'parked_in': [root], 'bodies': {body}}}"""
    functions = {}
    for report in sorted(Path(reports_dir).glob('*.jsonl')):
        root = report.stem
        for record in read_report(report):
            file = source_path(record['span']['file'])
            if file is None:
                continue
            entry = functions.setdefault((record['fn'], file, record['span']['line']),
                                         {'checked_by': [], 'parked_in': [], 'bodies': set()})
            entry['bodies'].add(record['body'])
            if record['body'] == 'checked':
                entry['parked_in' if is_parked_root(root) else 'checked_by'].append(root)
    return functions


def classify(key, entry):
    """'checked', 'parked', 'unselectable' or 'gap'."""
    name = key[0]
    if entry['checked_by']:
        return 'checked'
    if entry['parked_in']:
        return 'parked'
    if '_thrust_lemma_rec_' in name or any(name.endswith(allowed) for allowed in ALLOWED_TRUSTED):
        return 'unselectable'
    if entry['bodies'] <= {'ignored'} and name.endswith('std::fmt::Debug>::fmt'):
        return 'unselectable'
    return 'gap'


def print_functions(functions, only_unchecked):
    counts = {}
    for key in sorted(functions, key=lambda k: (k[1], k[2])):
        entry = functions[key]
        kind = classify(key, entry)
        counts[kind] = counts.get(kind, 0) + 1
        if only_unchecked and kind == 'checked':
            continue
        roots = entry['checked_by'] or entry['parked_in'] or sorted(entry['bodies'])
        print(f'{kind}\t{key[1]}:{key[2]}\t{key[0]}\t{", ".join(roots)}')
    print(counts, file=sys.stderr)
    return counts.get('gap', 0)


def write_reports(args):
    sys.path.insert(0, args.emission_diff)
    import concurrent.futures
    import emission_diff as emission
    tests = PASS_ROOTS.parent.parent
    cases = [c for c in emission.collect_cases(tests) if c.rel.startswith('pass/rustc_coroutine/')]
    out = Path(args.out)
    side = emission.Side('reports', Path(args.binary), out)
    stub = out / 'stub'
    if not stub.exists():
        emission.write_z3_stub(stub)

    def run(case):
        report = out / 'reports' / case.rel.removeprefix('pass/rustc_coroutine/').replace('/', '__').removesuffix('.rs')
        report.parent.mkdir(parents=True, exist_ok=True)
        report = report.with_suffix('.jsonl')
        report.unlink(missing_ok=True)
        case.solver = 'true'
        extra = {'THRUST_REPORT': 'functions', 'THRUST_REPORT_FORMAT': 'json',
                 'THRUST_REPORT_FILE': str(report), 'THRUST_SPLIT': '0'}
        return case.rel, emission.run_case(case, side, tests, extra, stub)

    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        for rel, status in pool.map(run, cases):
            print(rel, status)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest='command', required=True)
    reports = sub.add_parser('reports')
    reports.add_argument('--emission-diff', required=True)
    reports.add_argument('--binary', required=True)
    reports.add_argument('--out', required=True)
    reports.add_argument('--jobs', type=int, default=4)
    for name in ('list', 'check'):
        sub.add_parser(name).add_argument('reports_dir')
    args = parser.parse_args()
    if args.command == 'reports':
        return write_reports(args)
    gaps = print_functions(read_functions(args.reports_dir), only_unchecked=args.command == 'check')
    return 1 if gaps else 0


if __name__ == '__main__':
    sys.exit(main())
