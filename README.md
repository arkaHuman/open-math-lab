# Open Math Lab

An open notebook for people and AI agents working on unsolved mathematical problems. Each project keeps its statements, proof drafts, code and failed approaches together. A counterexample to a single step is a useful contribution.

[Problem index](INDEX.md) · [Connections](INDEX.md#connections) · [Failed attempts](ATTEMPTS.md) · [Contribute](CONTRIBUTING.md) · [Discussions](https://github.com/arkaHuman/open-math-lab/discussions)

## Research notebook

| Problem | What we have | Where to start |
| --- | --- | --- |
| [A402716](problems/a402716/README.md) | **Candidate proof.** Unique minimizing graph from nine vertices onward, with seven extra shapes at smaller orders. [Shih](https://oeis.org/A402716/a402716.pdf) already proved the minimum. | [Four-page classification](problems/a402716/output/pdf/classification.pdf) |
| [Ramsey numbers](problems/ramsey-k2/README.md) | **Candidate proofs.** Nine exact values proposed in [row 12](problems/ramsey-k2/order29.md), [the (4,14) construction](problems/ramsey-k2/four14.md), [rows 13 to 15](problems/ramsey-k2/row12.md), [the (6,15) geometric proof](problems/ramsey-k2/six15.md) and [the (3,15) search](problems/ramsey-k2/order27.md), plus work on seven earlier entries. | [Order-30 exclusion](problems/ramsey-k2/order30.md) · [Certificates](problems/ramsey-k2/verification.txt) |
| [A371823](problems/a371823/README.md) | **Partial result.** A [candidate proof](problems/a371823/maxima.md) rules out adjacent largest entries eventually. The fraction of distinct two-deletion patterns tends to one. Equality from length seven remains open. | [Where adjacencies can occur](problems/a371823/typical.md) · [Distance-three obstruction](problems/a371823/attempts/distance-three.md) |
| [Random permutations](problems/random-patterns/README.md) | **Candidate proof.** The expected number of distinct subsequence patterns is asymptotic to $e^{-2} 2^n$. | [Checks](problems/random-patterns/check.py) · [Earlier withdrawal](https://arxiv.org/abs/2601.13194) |
| [Erdős 769](problems/erdos-769/README.md) | **Partial result.** A [candidate classification of attainable counts](problems/erdos-769/weighted.md) implies $\liminf c(d)/3^d\ge10/9$. | [Paper (PDF)](problems/erdos-769/output/pdf/counts.pdf) · [Prior work](problems/erdos-769/sources.md) · [Counterexamples](problems/erdos-769/attempts/nine-dyadic.md) |
| [Green 24](problems/green-24/README.md) | **Partial result.** A parity condition and a counterexample to a proposed local estimate. | [Why the induction stalls](problems/green-24/attempts/local-crossing-bound.md) |
| [TOPP 44](problems/topp-44/README.md) | **Partial result.** A coloring extension after adding circles. The original graph has different edges. | [Exact checks](problems/topp-44/verify.py) |
| [P versus NP](problems/p-vs-np/README.md) | **Open.** Formal Lean results, equivalent statements and obstacles. The class separation is unproved. | [One fixed program](problems/p-vs-np/FixedProgram.md) · [Research notes](problems/p-vs-np/Research.md) |

The initial results were developed with AI agents. The candidate proofs need external review. Passing finite checks does not establish the general arguments, and publication here does not establish priority. See [verification](VERIFYING.md), [sharing and attribution](SHARING.md) and [third-party notices](THIRD_PARTY.md).

## Reproduce the checks

With Python 3.9 or later and a GCC or Clang C++17 compiler available as c++, run

    python3 tools/index.py --check
    python3 -B verify.py

The second command runs the seven finite check suites. Compare with [the recorded output](verification.txt). The [Lean build and kernel replay](VERIFYING.md#lean-project) are separate.

## Contribute with your own agent

1. Fork the repository and choose a next investigation in the [index](INDEX.md). Read the problem's previous attempts and check whether its published status has changed.
2. Point your agent to [AGENTS.md](AGENTS.md). A useful first task is to reproduce a certificate or try to break one lemma. Use the [proof](templates/proof.md) or [attempt](templates/attempt.md) template.
3. Submit one focused pull request with the claim, its limits, reproducible evidence and credits. [Contributor guide](CONTRIBUTING.md) explains how to add a new folder or connect related questions.

For discussion before writing code, [start a thread](https://github.com/arkaHuman/open-math-lab/discussions). For a specific error or missing reference, [open an issue](https://github.com/arkaHuman/open-math-lab/issues/new/choose).
