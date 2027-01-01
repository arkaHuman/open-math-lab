# Which graphs minimize the support?

[Read the proof](output/pdf/classification.pdf) or inspect the [LaTeX source](classification.tex).

[OEIS A402716](https://oeis.org/A402716) asks for the smallest term count of an idempotent edge polynomial. [Po-Han Shih's December 2026 proof](https://oeis.org/A402716/a402716.pdf) settles the minimum. It expressly distinguishes the question of whether that construction gives every minimizer. Our draft addresses the latter. The [catalog correction](https://github.com/google-deepmind/formal-conjectures/issues/12916) is why the cached open label should not be taken as evidence for priority.

The proposed answer is yes for every order from nine on, with exactly seven extra isomorphism classes across orders five through eight. For example, the five-vertex path ties the balanced construction. Its three nonleaf vertices induce a path, so it cannot be a clique with pendant leaves. The finite counts denoted by F in the programs are W in the paper. They include the constant term of the independence indicator. Subtract one to compare with OEIS.

## Evidence and scope

- [arithmetic.py](arithmetic.py) computes the costs, proves the strict inequalities by finite integer comparisons for 12 through 1023, and checks uniqueness of the minimizing center count for 4 through 1023. See [output](arithmetic.txt).
- [classify.cpp](classify.cpp) performs the small-order graph enumeration, retaining equality cases. Its [output](classify.txt) counts generated labelings, some repeated. The numbers labelled "attaining" do not count isomorphism classes.
- [exceptions.py](exceptions.py) tests each extra graph against the seven listed trees under all permutations within degree classes. The script reads the adjacent classify.txt file, which the top-level checker regenerates in a temporary folder before comparison.
- [small.cpp](small.cpp) and [small.txt](small.txt) retain the earlier strict-counterexample search. That search alone cannot establish uniqueness.
- For n at least 1024, see the inequalities on page 3. For every n the matching and polynomial restriction arguments are mathematical steps subject to review.

To rebuild the PDF with Tectonic, run the following from this directory. This step is optional for all mathematical checks.

    tectonic -X compile -o output/pdf classification.tex
