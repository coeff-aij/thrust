"""Unit test of the filter of apply_spec_style_fixes.py: only a spec lint's suggestion in a real
source file, outside a macro expansion, is taken. Run: python3 -m unittest discover scripts"""
import os
import tempfile
import json
import unittest
from unittest import mock

import apply_spec_style_fixes as fixes


def diagnostic(code, file, expansion=None, applicability="MachineApplicable"):
    span = {
        "file_name": file,
        "byte_start": 1,
        "byte_end": 2,
        "suggested_replacement": "r",
        "suggestion_applicability": applicability,
        "expansion": expansion,
    }
    return {"code": {"code": code}, "children": [{"spans": [span]}]}


class FilterTest(unittest.TestCase):
    def setUp(self):
        self.dir = os.path.realpath(tempfile.mkdtemp())
        self.file = os.path.join(self.dir, "a.rs")
        with open(self.file, "w"):
            pass

    def edits(self, d):
        return list(fixes.lint_edits(d, [self.dir]))

    def test_lint_suggestion_is_taken(self):
        self.assertEqual(
            self.edits(diagnostic("thrust::negated_implication", self.file)),
            [(self.file, 1, 2, "r")],
        )

    def test_other_lint_is_left_untouched(self):
        for code in ["unused_mut", "unused_parens", None]:
            self.assertEqual(self.edits(diagnostic(code, self.file)), [])

    def test_unsafe_spans_are_left_untouched(self):
        lint = "thrust::noncanonical_bounds"
        self.assertEqual(self.edits(diagnostic(lint, self.file, expansion={})), [])
        self.assertEqual(self.edits(diagnostic(lint, "/nonexistent/std.rs")), [])
        self.assertEqual(self.edits(diagnostic(lint, self.file, applicability="MaybeIncorrect")), [])

    def test_edits_apply_from_the_end(self):
        with open(self.file, "w") as f:
            f.write("abcdef")
        fixes.apply_edits({(self.file, 0, 1, "X"), (self.file, 3, 5, "YY")})
        with open(self.file) as f:
            self.assertEqual(f.read(), "XbcYYf")


class InjectedAttributeTest(unittest.TestCase):
    """The driver compiles a text with `#[thrust_macros::context]` inserted; edits go to the file."""

    ATTRIBUTE = fixes.INJECTED_ATTRIBUTE

    def edit_of(self, original, shown, line, column_start, column_end):
        directory = os.path.realpath(tempfile.mkdtemp())
        file = os.path.join(directory, "a.rs")
        with open(file, "w") as f:
            f.write(original)
        span = {
            "file_name": file,
            "byte_start": 999,
            "byte_end": 999,
            "line_start": line,
            "line_end": line,
            "column_start": column_start,
            "column_end": column_end,
            "text": [{"text": shown}],
            "suggested_replacement": "r",
            "suggestion_applicability": "MachineApplicable",
            "expansion": None,
        }
        d = {"code": {"code": "thrust::negated_implication"}, "children": [{"spans": [span]}]}
        [(_, start, end, _)] = fixes.lint_edits(d, [directory])
        return start, end

    def test_attribute_before_the_item_on_the_line(self):
        original = "fn a() {}\nfn \u00e9(x: u8) { !(a ==> b) }\n"
        shown = self.ATTRIBUTE + " fn \u00e9(x: u8) { !(a ==> b) }"
        column = shown.index("!(") + 1
        start, end = self.edit_of(original, shown, 2, column, column + 10)
        self.assertEqual(original.encode()[start:end].decode(), "!(a ==> b)")

    def test_attribute_at_the_end_of_the_line_before(self):
        original = "fn a() {}\nfn g(x: u8) { !(a ==> b) }\n"
        shown = "fn g(x: u8) { !(a ==> b) }"
        start, end = self.edit_of(original, shown, 2, 15, 25)
        self.assertEqual(original[start:end], "!(a ==> b)")

    def test_line_without_attribute_is_unchanged(self):
        self.assertEqual(fixes.injected_ranges("fn f() {}"), [])
        self.assertEqual(fixes.original_column("fn f() {}", 4), 4)

    def test_marks_before_the_item_and_at_the_end_of_the_line(self):
        line = self.ATTRIBUTE + " impl A { fn f() {} } " + self.ATTRIBUTE
        n = len(self.ATTRIBUTE) + 1
        end = len(line) - n
        self.assertEqual(fixes.injected_ranges(line), [(0, n), (end, n)])
        # a column after the leading mark and before the trailing one
        self.assertEqual(fixes.original_column(line, n + 5), 5)
        # a column after both marks (the end of the line)
        self.assertEqual(fixes.original_column(line, len(line) + 1), len(line) + 1 - 2 * n)

    def test_mark_is_the_one_of_the_driver(self):
        root = os.path.dirname(os.path.dirname(os.path.realpath(__file__)))
        with open(os.path.join(root, "src", "context_inject.rs")) as source:
            text = source.read()
        mark = self.ATTRIBUTE.split("context", 1)[1][:-1]
        self.assertIn(f'"{mark}"', text)

    def test_attribute_at_the_end_of_the_line(self):
        line = "fn a() {} " + self.ATTRIBUTE
        self.assertEqual(fixes.original_column(line, 5), 5)
        self.assertEqual(fixes.injected_ranges(line), [(9, len(self.ATTRIBUTE) + 1)])


class ParsingTest(unittest.TestCase):
    def test_malformed_and_non_diagnostic_lines_are_skipped(self):
        good = json.dumps({"$message_type": "diagnostic", "level": "warning"})
        other = json.dumps({"$message_type": "artifact"})
        stderr = "\n".join(["plain text", "{not json", other, good])
        self.assertEqual(list(fixes.parse_diagnostics(stderr)), [json.loads(good)])


class ExitStatusTest(unittest.TestCase):
    def test_non_zero_exit_stops_the_script(self):
        failed = mock.Mock(returncode=101, stderr="panicked", stdout="")
        with mock.patch.object(fixes.subprocess, "run", return_value=failed):
            with self.assertRaises(SystemExit) as stop:
                fixes.compile_crate(["thrust-rustc"], [])
        self.assertIn("101", str(stop.exception))

    def test_success_without_diagnostics_has_no_edits(self):
        ok = mock.Mock(returncode=0, stderr="", stdout="")
        with mock.patch.object(fixes.subprocess, "run", return_value=ok):
            self.assertEqual(fixes.compile_crate(["thrust-rustc"], []), set())


if __name__ == "__main__":
    unittest.main()
