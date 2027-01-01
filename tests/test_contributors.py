"""Exercise the contributor tools in an isolated repository, without network access."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


class ContributorChecks(unittest.TestCase):
    def setUp(self):
        home = TemporaryDirectory()
        self.addCleanup(home.cleanup)
        self.root = Path(home.name)
        self.problems = self.root / "problems"
        self.problems.mkdir()
        original = Path(__file__).resolve().parents[1]
        for subdir in ("tools", "templates"):
            shutil.copytree(original / subdir, self.root / subdir)
        for filename in ("README.md", "CONTRIBUTING.md"):
            (self.root / filename).touch()
        self.new_problem("first")

    def tool(self, *argv, success=True):
        proc = subprocess.run([sys.executable, "-B", *argv], cwd=self.root,
                              capture_output=True, text=True)
        self.assertEqual(proc.returncode == 0, success, proc.stderr)
        return proc

    def new_problem(self, slug, success=True):
        return self.tool("tools/start.py", "problem", slug, "--title", "Example " + slug,
                         "--source", "https://example.com/math", "--question", "Is this true?",
                         success=success)

    def connect(self, a, b):
        p = self.problems / a / "problem.json"
        data = json.loads(p.read_text())
        data["related"][b] = "A shared counting argument."
        p.write_text(json.dumps(data))

    def test_scaffold_and_updates(self):
        self.tool("tools/index.py")
        self.tool("tools/index.py", "--check")
        args = ("tools/start.py", "attempt", "first", "a-test", "--title", "A refuted lemma")
        self.tool(*args)
        self.tool("tools/index.py", "--check", success=False)
        path = self.problems / "first/attempts/a-test.md"
        path.write_text("# Counterexample\n\nOur own text.")
        self.tool(*args, success=False)
        self.assertIn("Our own text.", path.read_text())
        self.tool("tools/index.py")
        self.assertIn("Counterexample", (self.root / "ATTEMPTS.md").read_text())
        self.tool("tools/index.py", "--check")

    def test_invalid_slugs_and_clobbering(self):
        for bad in ("../outside", "UPPER", "two words", "first"):
            self.new_problem(bad, success=False)
        self.assertFalse((self.root / "outside").exists())

    def test_connections(self):
        self.connect("first", "second")
        self.tool("tools/index.py", success=False)
        self.new_problem("second")
        self.tool("tools/index.py")
        self.assertIn("A shared counting argument.", (self.root / "INDEX.md").read_text())
        self.connect("second", "first")
        self.tool("tools/index.py", success=False)

    def test_broken_link(self):
        (self.root / "README.md").write_text("[stale](missing.md)")
        self.tool("tools/index.py", success=False)

    def test_confirmation_needs_source(self):
        p = self.problems / "first/problem.json"
        data = json.loads(p.read_text())
        data["status"] = "confirmed"
        p.write_text(json.dumps(data))
        self.tool("tools/index.py", success=False)
        data["confirmation"] = "https://example.org/result"
        p.write_text(json.dumps(data))
        self.tool("tools/index.py")


if __name__ == "__main__":
    unittest.main()
