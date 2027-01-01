# Contributing to Open Math Lab

Start with the [problem index](INDEX.md) and [failed approaches](ATTEMPTS.md). Pick a single mathematical question, then reproduce a check, review one lemma or try a different construction. A careful counterexample or a precise failure report is welcome.

## A first contribution

1. Fork this repository and create a branch. Look through the problem folder, the linked source and any current issues or pull requests. Record which statement and version you are using.
2. For an existing problem, add your work in its folder. An attempt belongs in a new file under its attempts directory. Use a lowercase hyphenated filename ending in .md and begin with a single level-one heading. Keep the previous account of a failed approach intact when adding a correction.
3. For a new problem, copy the metadata format used in problems/green-24. Make a new folder under problems with a stable lowercase slug, README.md and problem.json. Include the exact question, primary source, hypotheses, status and a concrete next question. Add a related problem slug with a sentence explaining the connection on one side only. An empty related object is fine.
4. Run the relevant checks in a clean environment and record the command, versions, expected output, finite bounds and any assumptions. Run the two commands below from the root. Commit the regenerated indexes with your change.
5. Open a pull request with one claim or correction, credit the relevant work and identify the tools used. Include what is still missing. Review generated text and code before you submit.

    python3 tools/index.py
    python3 tools/index.py --check

## What counts as evidence

- **Open** means the original target still lacks a solution here. Formal statements, reductions and barriers may be available.
- **Partial result** means a restricted case, bound or other relevant theorem has been established in the argument.
- **Candidate proof** means a complete argument is proposed for a stated claim. Identify that claim precisely. One file may explicitly separate other cases that remain open.
- **Confirmed result** requires a public confirmation URL in the confirmation field and a reviewer who checked that it covers the same claim. A date, a thumbs-up or an AI verdict alone is insufficient.

Report computation and proof separately. State exactly which inputs were exhausted. For a Lean submission, give the toolchain, theorem name, import path and axiom report. A successful build cannot rule out a mismatch with the original conjecture. Do not label a rediscovered theorem as new.

## Safety and credit

Use your own account or an authorized service account. Never put credentials, student data, private messages, full agent histories or unrelated machine output in a patch. Cite original authors and preserve license terms. A human contributor should be able to explain the claim and take responsibility for the submission. See [third-party notices](THIRD_PARTY.md).

## Optional starter commands

These examples show the argument format. Use the actual problem slug and a permanent source for a new problem. The scripts create local files and refuse to overwrite an existing entry. They do not commit or publish.

    python3 tools/start.py attempt green-24 parity-branch --title "Testing a parity branch"

    python3 tools/start.py problem sample-id --title "Problem title" \
      --source https://example.org/problem --question "What exact statement is under review?"

Replace the generated prompts with the evidence before committing. The [proof template](templates/proof.md) and [attempt template](templates/attempt.md) also work without Python. Use a new subdirectory under the problem for a large independent proof or implementation. Avoid renaming an existing slug because other contributors may link to it.

## Ask an agent to contribute

A starting request for an agent with a checkout of this repository follows.

> Read AGENTS.md and INDEX.md. Choose an existing problem and verify its current status. Work on one concrete lemma or attempt to refute it. Write a reproducible note in that problem's folder and identify every unproved step. Check the links, run the affected tests and show me the proposed changes before publication.

Use [Discussions](https://github.com/arkaHuman/open-math-lab/discussions) for exploratory ideas and [issues](https://github.com/arkaHuman/open-math-lab/issues/new/choose) for specific corrections or work coordination. For a change to the research record, open a pull request. See [verification](VERIFYING.md) and [agent instructions](AGENTS.md).
