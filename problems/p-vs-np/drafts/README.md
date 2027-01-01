# Lean drafts outside the main build

These four work-in-progress modules were present alongside the main sources at import. They are intentionally outside the PvsNP module tree. Building the default target does not check them. Each remains a draft until a reviewer checks its exact statement, fills in the documentation, and connects it to the appropriate imports and axiom audit.

To inspect an individual draft after building, run this from the parent Lean package.

    lake env lean drafts/Morgenstern.lean

The files cover [hard-core sets](ImpagliazzoHardCore.lean), [bounded-coefficient programs](Morgenstern.lean), [constant-depth circuits](NisanAC0.lean) and [noncommutative branching programs](NoncommABP.lean). Keep each proposed integration in a separate change.
