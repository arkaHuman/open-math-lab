"""Cross-check the lab's explicit #print axioms requests against a Lean build log.

This complements a successful Lake build. It does not invoke Lean, check the
kernel or independently demonstrate that the input log is authentic.
"""
from collections import Counter
from pathlib import Path
import argparse
import re

PROJECT = Path(__file__).resolve().parents[1] / "problems/p-vs-np"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
OUTPUT = re.compile(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")


def requests():
    files = [PROJECT / "PvsNP.lean", *(PROJECT / "PvsNP").rglob("*.lean")]
    names = Counter()
    for path in files:
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.startswith("#print axioms "):
                names[line.split()[2]] += 1
    if not names:
        raise ValueError("No axiom requests in this checkout")
    return names


def check(log):
    expected = requests()
    found, counts = Counter(), Counter()
    for raw in log:
        line = re.sub(r"\x1b\[[0-9;]*m", "", raw)
        match = OUTPUT.search(line)
        if not match or match[1] not in expected:
            continue
        name = match[1]
        axioms = {a.strip() for a in (match[2] or "").split(",") if a.strip()}
        if axioms - ALLOWED:
            raise ValueError(f"{name}: unexpected axioms {sorted(axioms - ALLOWED)}")
        found[name] += 1
        counts[tuple(sorted(axioms))] += 1
    if found != expected:
        raise ValueError(f"Missing reports: {(expected-found).most_common(5)}. "
                         f"Extra reports: {(found-expected).most_common(5)}.")
    print(f"Matched {sum(found.values())} reports for {len(found)} distinct declarations.")
    for group, count in sorted(counts.items()):
        print(count, ", ".join(group) or "no axioms")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("log", type=argparse.FileType("r", encoding="utf-8"))
    try:
        check(cli.parse_args().log)
    except ValueError as error:
        raise SystemExit(str(error))
