"""Small regression cases for the text comparison, independent of a Lean install."""
from collections import Counter
from contextlib import redirect_stdout
import io
import unittest
from unittest.mock import patch

from tools import lean_report


class ReportChecks(unittest.TestCase):
    def run_report(self, lines):
        with patch.object(lean_report, 'requests', return_value=Counter({"A.f'": 2, "A.g": 1})):
            with redirect_stdout(io.StringIO()) as output:
                lean_report.check(lines)
        return output.getvalue()

    def setUp(self):
        self.lines = [
            "info: A.lean:1:0: 'A.f'' depends on axioms: [propext, Quot.sound]",
            "info: A.lean:2:0: 'A.g' does not depend on any axioms",
            "info: A.lean:3:0: 'A.f'' depends on axioms: [propext, Quot.sound]",
        ]

    def test_no_axioms_primes_and_repeated_reports(self):
        self.assertIn("3 reports for 2 distinct declarations", self.run_report(self.lines))

    def test_missing_or_repeated(self):
        for bad in (self.lines[:-1], self.lines + self.lines[:1]):
            with self.assertRaises(ValueError):
                self.run_report(bad)

    def test_unexpected_dependency(self):
        self.lines[2] = self.lines[2].replace("propext", "sorryAx")
        with self.assertRaisesRegex(ValueError, "sorryAx"):
            self.run_report(self.lines)


if __name__ == "__main__":
    unittest.main()
