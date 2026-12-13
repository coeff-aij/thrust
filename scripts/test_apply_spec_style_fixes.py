"""Unit test of the filter of apply_spec_style_fixes.py: only a spec lint's suggestion in a real
source file, outside a macro expansion, is taken. Run: python3 -m unittest discover scripts"""
import os
import tempfile
import unittest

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
        open(self.file, "w").close()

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
        self.assertEqual(open(self.file).read(), "XbcYYf")


if __name__ == "__main__":
    unittest.main()
