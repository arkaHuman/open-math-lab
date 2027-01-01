# Lean drafts outside the main build

These are point-in-time snapshots from ongoing work. Some contain only the beginning of an argument and may not compile. They are intentionally outside the PvsNP module tree. Building the default target does not check them. Each remains a draft until a reviewer checks its exact statement, fills in the documentation, and connects it to the appropriate imports and axiom audit.

To inspect an individual draft after building, run this from the parent Lean package.

    lake env lean drafts/Morgenstern.lean

A draft is not an audited theorem. Check the latest diff and read the assumptions before continuing work. The initial four files were imported separately from the later group of 16. Future changes in the working research folders are not automatically published.

## Files

- [Depth3Threshold](Depth3Threshold.lean)
- [ExpanderWalk](ExpanderWalk.lean)
- [Hypercontractivity](Hypercontractivity.lean)
- [ImpagliazzoHardCore](ImpagliazzoHardCore.lean)
- [KWise](KWise.lean)
- [LinearDecision](LinearDecision.lean)
- [Markov](Markov.lean)
- [Morgenstern](Morgenstern.lean)
- [NisanAC0](NisanAC0.lean)
- [NoncommABP](NoncommABP.lean)
- [Nullstellensatz](Nullstellensatz.lean)
- [OneWayIndex](OneWayIndex.lean)
- [OrderingPrinciple](OrderingPrinciple.lean)
- [ProverDelayer](ProverDelayer.lean)
- [QuantumQuery](QuantumQuery.lean)
- [QuerySeparations](QuerySeparations.lean)
- [Schaefer](Schaefer.lean)
- [StreamingLB](StreamingLB.lean)
- [SymmetricUpper](SymmetricUpper.lean)
- [UniqueDisj](UniqueDisj.lean)
