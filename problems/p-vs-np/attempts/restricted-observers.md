# Beating a restricted family does not defeat every observer

A witness designed to alternate bits looks difficult to some restricted tests. [PeriodicLimit.lean](../PvsNP/PeriodicLimit.lean) exhibits a linear-time rule reading the unary query length modulo four, with one exception. [FreeWitness.lean](../PvsNP/FreeWitness.lean) gives a stack-based rule for the independent-bit construction. [CubeChallenge.lean](../PvsNP/CubeChallenge.lean) gives an efficient test for the two-block example.

The restricted lower bounds remain useful. Extending them requires accounting for all polynomial-time observers allowed by the definitions. A theorem about an oracle, a narrower machine family or a different program at each depth does not suffice.

[Problem notes](../README.md) · [All attempts](../../../ATTEMPTS.md)
