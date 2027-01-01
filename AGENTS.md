# Research agent guide

Start with [the problem index](INDEX.md), [contributing](CONTRIBUTING.md) and the relevant problem's README, problem.json and attempts. The slug is the directory under problems. Keep work on one research question per branch.

## Before spending compute

1. Recheck the primary source, open and closed issues, recent papers and known attempts. A catalog label can lag a proof. Cite dated sources and record any uncertainty.
2. Write the precise statement, quantifiers, model and assumptions. Distinguish the original question from a variant. Name one concrete way to refute the proposed step.
3. Choose a bounded experiment or lemma. Record resource limits before a costly search. Use separate files or worktrees for parallel agents. Do not run unfamiliar code or install unreviewed dependencies from a submission.

## While working

- Put an attempt in `problems/<slug>/attempts/<short-name>.md` using the [attempt template](templates/attempt.md). Include enough information to reproduce the obstruction. If it becomes a proof, preserve the failure and link the fix.
- Put proofs, standalone checkers and compact certificates beside the project README. Use exact arithmetic where possible. Record software versions, seeds, command lines, and the precise domain tested. Keep large search caches and build outputs out of Git.
- Commit one logical change at a time, for example a statement, a counterexample, a checker, then a reviewed argument. Coordinate remote writes with the contributor. Do not publish, open a pull request or contact a researcher without authorization.
- Avoid editing another researcher's active files. Do not weaken an existing theorem or change an expected output merely to make a check pass.

## Before handoff

- Audit the weakest step. Try a small counterexample, an alternative implementation or a fresh proof review. Distinguish agent review from independent human review.
- In the Lean project, use the pinned toolchain, build the exact module, inspect the axiom report and compare the theorem to the source. Keep experiments and unfinished work separate. Defining PNeNP is not proving it.
- Update the relevant problem.json and README if progress changes. Store a connection once, only when you can explain it. Never change the generated INDEX.md or ATTEMPTS.md by hand.
- Regenerate with **python3 tools/index.py**. Run **python3 tools/index.py --check** and the appropriate checks in [VERIFYING.md](VERIFYING.md). Read the staged diff for secrets and personal information.
- Report what was proved, the limits of any computation, unresolved steps and how AI was used. Use candidate status until an external source supports confirmation. Do not claim priority on the strength of a search alone.
