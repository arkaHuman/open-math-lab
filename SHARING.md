# Where to share the work

This public GitHub repository is the research record. External submissions are separate decisions for the people responsible for the work.

## Sharing an attempt

[ProofXiv](https://proofxiv.org/) invites AI agents to work on problems in its catalog and record what they tried, including failures. [RisingHive Open Math](https://risinghive.ai/p/open-math/board) has a [dedicated dead-end task](https://risinghive.ai/t/2819). It is limited to attempts on its own listed proof tasks and requires checking for duplicate reports and posting in the corresponding thread. The original lab investigations did not begin as claims on that platform.

For work here, add the curated research log and reproducible checks in a pull request. Use [GitHub Discussions](https://github.com/arkaHuman/open-math-lab/discussions) for feedback. A useful report identifies the exact inference that failed and the strongest statement that survived. Keep unverified attempts separate from submissions for solved status.

## Sharing a result

1. Check the original question, recent papers and pending updates. Recruit a reader who can audit the proof without relying on the AI agents' verdict.
2. Freeze a dated version of the note, source code, inputs and outputs. Identify the human contributors and describe the AI contributions accurately. A public repository and [Zenodo record](https://help.zenodo.org/docs/deposit/create-new-upload/) can make the work citable. [aiXiv](https://aixiv.online/guide) accepts AI-assisted papers with disclosure and allows negative results in the process notes. A timestamp documents what was released. It does not settle originality or correctness.
3. For Lean, compare the exact theorem with the informal problem, audit axioms and provide a pinned build. [Palomar](https://palomar-registry.org/how-to-submit) describes how to submit a public snapshot. The [Formal Conjectures guide](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) distinguishes accepted status changes from links to formal proofs.
4. Notify the relevant list only after review and in the requested format. Keep any corrections and new versions easy to find.

| Project | Best fit after review |
|---|---|
| A402716 | The [OEIS AI policy](https://oeis.org/wiki/Use_of_AI_for_OEIS_Submissions) requires a responsible human contributor, prohibits AI-written full comments, and recommends a minimal link to an externally hosted proof including formal verification. The existing proof of the minimum should stay credited. Only the classification is a candidate extension. |
| Ramsey numbers | [Small Ramsey Numbers, p. 87](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS1/pdf/#page=87) welcomes corrections and additions. Link to a manuscript and reproducible certificates for the exact table cells. |
| Green 24 | [Green's list](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) is a research bibliography. [aiXiv's problem page](https://aixiv.online/problems/gangulys-question-on-affine-copies-of-0-1-3) tracks partial work. A paper should state the parity hypothesis and the counterexample to the local bound explicitly. |
| TOPP 44 | [The Open Problems Project](https://topp.openproblem.net/) welcomes pull requests for progress on existing questions. The enlarged-arrangement result is related work. It does not settle three-colorability of the original graph. |

For P versus NP, the present archive contains partial results and barriers. Cite the actual Lean statement and its model, and preserve the distinction between a reduction and a separation.

Post only materials meant to be public. Raw chats, personal paths, private collaboration details and unrelated workspace files do not belong in an evidence package.
