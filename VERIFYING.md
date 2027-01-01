# Reproducing the evidence

Review source changes before running code from a pull request. The commands below run locally. You need only the checks for the affected project plus the index check.

## Metadata and file links

With Python 3.9 or newer, from the repository root, run

    python3 tools/index.py --check

This validates metadata, cross-references, both generated indexes and simple relative Markdown file links. It does not fetch external sources or check section anchors.

To test the contributor tools in a temporary folder, including overwrite protection, links, connections and stale metadata, run

    python3 -B -m unittest discover -s tests -v

## Computational projects

Use Python 3.9 or newer and GCC or Clang with C++17 support, available as c++. Use a temporary directory that permits running the compiled executables. On a Unix-like system, run

    python3 -B verify.py

Compare the printed summary with [verification.txt](verification.txt). This compares the enumerator and arithmetic outputs with the stored logs, checks the extra isomorphism classes, validates explicit Ramsey colorings and finite cases, and runs the additive and geometric regressions. The [order-27 exclusion](problems/ramsey-k2/order27.md) compiles and runs an exhaustive C++ search. The order-29 exclusion requires the cyclic subset search in sums.cpp, included in this command. The [proof note](problems/ramsey-k2/order29.md) gives standalone commands.

The [Ramsey review guide](problems/ramsey-k2/REVIEW.md) lists prior results and alternative derivations. The full command runs both order-27 searches. The portable graph check below needs only the checker and the accompanying nine.g6 file. It checks lower bounds alone.

Individual commands from the root include

    python3 -B problems/random-patterns/check.py
    python3 -B problems/a371823/deficit.py
    python3 -B problems/a371823/maxima.py
    python3 -B problems/ramsey-k2/four14.py
    python3 -B problems/ramsey-k2/six15.py
    python3 -B problems/ramsey-k2/check_g6.py
    python3 -B problems/ramsey-k2/review29.py
    python3 -B problems/ramsey-k2/reviewfive.py
    python3 -B problems/ramsey-k2/degrees.py
    python3 -B problems/a371823/check.py
    python3 -B problems/a371823/check-adjacencies.py
    python3 -B problems/erdos-769/verify.py
    python3 -B problems/erdos-769/check_residues.py
    python3 -B problems/a402716/arithmetic.py
    python3 -B problems/ramsey-k2/check.py
    python3 -B problems/ramsey-k2/order29.py
    python3 -B problems/ramsey-k2/row12.py
    python3 -B problems/ramsey-k2/defect.py
    python3 -B problems/green-24/check.py
    python3 -B problems/topp-44/verify.py

See the [graph classification](problems/a402716/README.md) for the small enumeration. Even an exact finite computation requires a justification that the enumerated cases cover the claim.

## Lean project

Install [Elan](https://github.com/leanprover/elan) and use the pinned toolchain and Lake manifest in the project folder. The first build needs network access and several GB of disk space for dependencies. Run these commands in the same shell.

    cd problems/p-vs-np
    lake exe cache get
    lake build
    lake env lean experiments/check_positive.lean
    lake env lean experiments/check_slice.lean

For an extended kernel replay run the following after building.

    lake env leanchecker -v PvsNP

The [root module](problems/p-vs-np/PvsNP.lean) and [research module](problems/p-vs-np/PvsNP/Research.lean) print axiom reports. Check for unintended assumptions, including sorryAx. The [separate drafts](problems/p-vs-np/drafts/README.md) are outside this target. The standalone [NAND experiment](problems/p-vs-np/experiments/nand_gap.cpp) requires C++20. Its bounds concern the specific finite gate model only.

### Cross-check the printed declarations

From the Lean project folder, save a full build log and compare it with the explicit axiom requests in the checked-in sources.

    lake build > .lake/build-audit.log 2>&1 && python3 -B ../../tools/lean_report.py .lake/build-audit.log

At the initial import, the log matched 1,015 requests for 1,011 distinct declarations. Four requests repeat an earlier name. One report required no axioms and the others used subsets of propext, Classical.choice and Quot.sound. Counts may change as the project develops.

The comparison detects missing reports, duplicate report count mismatches and unexpected axiom names. It covers declarations named by the project's single-line axiom commands, not every declaration in Mathlib or in the project. Check the build exit status, exact theorem statements and imported modules as well. A log is evidence about a particular build, not a substitute for running Lean.
