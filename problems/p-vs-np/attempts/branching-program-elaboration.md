# Two Lean failures in a branching-program argument

This was a proof-script problem in a separate draft. It did not disprove the mathematical statement or affect the default PvsNP build.

## The first version

The [initial draft](https://github.com/arkaHuman/open-math-lab/blob/b8f9c118bb029351f6d20a157d779da7f4fc2c2e/problems/p-vs-np/drafts/NoncommABP.lean#L215-L238) stopped in two places under the pinned Lean toolchain.

- At line 215, a simplification could close a goal before the following arithmetic tactic. Lean reported **No goals to be solved**.
- At line 232, the equality between the coefficient matrix and a permuted identity matrix left a conditional equality unresolved after simplification. The pretty-printed sides looked identical.

## Revision

The [revised draft](../drafts/NoncommABP.lean) lets the simplification succeed on its own when there is no arithmetic goal left. It also closes the conditional equality by congruence. The revision includes further determinant and permanent arguments.

To check the file after the default build, run this in the P versus NP project folder.

    lake env lean drafts/NoncommABP.lean

Check the exact revision you are using. This command covers one draft file only.

[Drafts](../drafts/README.md) · [All attempts](../../../ATTEMPTS.md)
