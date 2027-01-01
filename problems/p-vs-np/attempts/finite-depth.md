# A very long run of successful depths does not give an induction

We hoped to pass every depth with a single fixed program by extending its initial successes. [ShortScore.lean](../PvsNP/ShortScore.lean) gives a second sequence that agrees with the main sequence through an encoding-dependent cutoff exceeding $10^{3908}$. This second sequence allows only witnesses of at most four bits. A single rule can eventually try all 31 possibilities. The comparison score therefore stabilizes.

The finite calculations can be correct without implying the proposed generalization. An induction needs a property that separates unrestricted witnesses from this example. [RecordBarrier.lean](../PvsNP/RecordBarrier.lean) formulates the precise remaining statement. The main P versus NP question is open.

[Fixed program](../FixedProgram.md) · [Other failed constructions](../Research.md) · [All attempts](../../../ATTEMPTS.md)
