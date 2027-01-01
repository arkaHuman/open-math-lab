import PvsNP.FiniteChallenge
import PvsNP.FieldChallenge
import PvsNP.CrossCharacter
import PvsNP.FreeWitness
import PvsNP.MissToPair
import PvsNP.PairToMiss
import PvsNP.FiniteTransfer
import PvsNP.RecordBarrier
import PvsNP.StreamLimit
import PvsNP.SliceRegular
import PvsNP.TransformationBarrier
import PvsNP.ProjectionSplit
import PvsNP.FourBits
import PvsNP.PrefixLimit
import PvsNP.AdviceSeparation
import PvsNP.PriorityBalance
import PvsNP.QuantitativeGap
import PvsNP.WitnessBound
import PvsNP.Correlation
import PvsNP.OracleDiagonal

/-!
# Separation attempts

`Universal.fixed` is a single NP-complete code. Whether it passes
every depth remains open. See `Research.md` at the project root for
the quantifiers and the restricted lower bounds.
-/

-- The interpreter and the reduction to a single program
#print axioms PvsNP.Universal.Runner.accepts_iff
#print axioms PvsNP.Universal.inNP
#print axioms PvsNP.Universal.simulation
#print axioms PvsNP.Universal.complete
#print axioms PvsNP.Universal.fixed_complete
#print axioms PvsNP.Universal.fixed_of_any
#print axioms PvsNP.Universal.every_depth_iff
#print axioms PvsNP.Universal.payload_map

-- Unconditional bounds and the limits of the communication argument
#print axioms PvsNP.Universal.fixed_time_lower
#print axioms PvsNP.Universal.fixed_verifier_lower
#print axioms PvsNP.Universal.solved_initial
#print axioms PvsNP.FiniteChallenge.small_test_false
#print axioms PvsNP.FiniteChallenge.fieldBound_large
#print axioms PvsNP.FiniteChallenge.fieldBound_sharp
#print axioms PvsNP.Flag.validAt
#print axioms PvsNP.Flag.testAt_iff
#print axioms PvsNP.Universal.Slice.cross_iff
#print axioms PvsNP.Universal.Slice.genuine_observer
#print axioms PvsNP.Universal.Slice.field_hit
#print axioms PvsNP.Universal.Slice.field_solved
#print axioms PvsNP.FiniteChallenge.few_mixed
#print axioms PvsNP.Universal.solved_sublinear
#print axioms PvsNP.Universal.solved_regular
#print axioms PvsNP.Universal.Slice.regular_all_depths
#print axioms PvsNP.Universal.Slice.uniform_regular
#print axioms PvsNP.Universal.Slice.eventually_regular
#print axioms PvsNP.Universal.eventual_cost_floor
#print axioms PvsNP.Universal.packed_codes_floor
#print axioms PvsNP.Universal.tape_avoids_pool

-- Recovering and checking witnesses when a length has a correct decider
#print axioms PvsNP.Verifier.inP_proposed_on
#print axioms PvsNP.Advice.Menu.collapse
#print axioms PvsNP.Universal.same_length_iff
#print axioms PvsNP.Advice.Hints.collapse
#print axioms PvsNP.Universal.Slice.common_prefix
#print axioms PvsNP.Universal.Slice.long_windows
#print axioms PvsNP.Universal.Slice.one_length_iff
#print axioms PvsNP.Universal.Slice.fixed_iff
#print axioms PvsNP.Universal.Slice.depth_iff
#print axioms PvsNP.Universal.Slice.depth_windows
#print axioms PvsNP.Universal.Slice.bounded_iff_equal
#print axioms PvsNP.Universal.Slice.initial_iff
#print axioms PvsNP.Universal.Slice.initial_hit
#print axioms PvsNP.Verifier.log_inP
#print axioms PvsNP.Universal.Slice.long_witness
#print axioms PvsNP.Universal.Slice.no_fixed_payloads
#print axioms PvsNP.Universal.Slice.length_floor
#print axioms PvsNP.Universal.Slice.depth_bound

-- Binary tags, large rectangles and arbitrary lists of forbidden partners
#print axioms PvsNP.Universal.Slice.tagged_map
#print axioms PvsNP.Universal.Slice.hints_at_gap
#print axioms PvsNP.Universal.Slice.tagged_windows
#print axioms PvsNP.Universal.Slice.avoid_windows
#print axioms PvsNP.Universal.Slice.rectangle_windows
#print axioms PvsNP.Universal.Slice.fixed_escape_iff

-- Mixed families of observers
#print axioms PvsNP.Cube.fiber_parity
#print axioms PvsNP.Universal.Cube.packed_collision
#print axioms PvsNP.Universal.Cube.mixed_every_large_length
#print axioms PvsNP.Universal.Cube.mixed_all_depths
#print axioms PvsNP.Universal.Cube.budget_limit

-- The equivalent search problem and its one-pass restriction
#print axioms PvsNP.Verifier.finder_of_equal
#print axioms PvsNP.Universal.defeat_list
#print axioms PvsNP.Universal.fixed_search_iff
#print axioms PvsNP.Universal.Stream.missed
#print axioms PvsNP.Universal.Stream.arbitrarily_late
#print axioms PvsNP.Universal.Stream.stack_solver

-- One executable test with only positive witnesses
#print axioms PvsNP.Advice.seek_poly
#print axioms PvsNP.Advice.seek_correct
#print axioms PvsNP.Universal.defeat_many
#print axioms PvsNP.Universal.Positive.guess_poly
#print axioms PvsNP.Universal.Positive.winner
#print axioms PvsNP.Universal.Positive.every_depth
#print axioms PvsNP.Universal.Positive.support_lower
#print axioms PvsNP.Universal.Positive.initial
#print axioms PvsNP.Universal.Positive.alternating_limit
#print axioms PvsNP.Universal.Positive.free_witness
#print axioms PvsNP.Universal.Positive.regular_and_sparse
#print axioms PvsNP.Universal.Positive.represents
#print axioms PvsNP.Universal.Positive.dominates_list
#print axioms PvsNP.Universal.Positive.eventually_misses_list
#print axioms PvsNP.Universal.Positive.guard_limit
#print axioms PvsNP.Universal.Positive.hard_questions
#print axioms PvsNP.Universal.Positive.rectangle_interval
#print axioms PvsNP.Universal.Positive.miss_to_check
#print axioms PvsNP.Universal.Positive.uniform_pair_to_miss
#print axioms PvsNP.Universal.Positive.check_to_miss
#print axioms PvsNP.Universal.Positive.guard_index
#print axioms PvsNP.Universal.Positive.free_witness_limit
#print axioms PvsNP.Universal.Positive.bounded_to_success
#print axioms PvsNP.Universal.Positive.success_to_bounded
#print axioms PvsNP.Universal.Positive.finite_equivalence
#print axioms PvsNP.Universal.Positive.high_iff
#print axioms PvsNP.Universal.Positive.high_stable_iff
#print axioms PvsNP.Universal.Positive.initialBound_large
#print axioms PvsNP.Universal.Positive.initial_scores
#print axioms PvsNP.Universal.Positive.short_stable
#print axioms PvsNP.Universal.Positive.lead_iff
#print axioms PvsNP.Universal.Positive.exact_length
#print axioms PvsNP.Universal.Positive.records_iff
#print axioms PvsNP.Universal.Positive.all_witnesses
#print axioms PvsNP.Universal.Positive.record_floor

-- Two polynomial-time tests exclude every nontrivial equal-length edge
-- of a given polynomial-time transformation.
#print axioms PvsNP.Coloring.local_colors_tight
#print axioms PvsNP.Coloring.parity_inP
#print axioms PvsNP.Coloring.two_tests
#print axioms PvsNP.Universal.transformation_barrier
#print axioms PvsNP.Universal.avoid_transformations
#print axioms PvsNP.Universal.Slice.no_transfer
#print axioms PvsNP.Universal.Slice.no_length_generator

-- The original finite predicate.
#print axioms PvsNP.FiniteChallenge.downward
#print axioms PvsNP.FiniteChallenge.observer
#print axioms PvsNP.FiniteChallenge.total_iff
#print axioms PvsNP.FiniteChallenge.finite_failure
#print axioms PvsNP.FiniteChallenge.finite_success
#print axioms PvsNP.FiniteChallenge.separation_iff
#print axioms PvsNP.FiniteChallenge.bounded_iff

-- A fixed pair of linear bounds and closure under reductions
#print axioms PvsNP.Padding.compute
#print axioms PvsNP.Padding.clock_iff
#print axioms PvsNP.Padding.checked_iff
#print axioms PvsNP.Padding.checked_sound
#print axioms PvsNP.Padding.pack_iff
#print axioms PvsNP.Verifier.pre_delay
#print axioms PvsNP.PolyTime.verifier_preimage
#print axioms PvsNP.Reduces.inNP
#print axioms PvsNP.Reduces.inCoNP
#print axioms PvsNP.inNP_iff_linear_reduction
#print axioms PvsNP.pNeNP_iff_linear
#print axioms PvsNP.Verifier.group_iff
#print axioms PvsNP.FixedClocks.inNP
#print axioms PvsNP.FixedClocks.at_packed
#print axioms PvsNP.FixedClocks.reduction_iff
#print axioms PvsNP.FixedClocks.separation_iff
#print axioms PvsNP.FixedClocks.bounded_subsequence
#print axioms PvsNP.Verifier.fix_run
#print axioms PvsNP.Verifier.inP_atWord
#print axioms PvsNP.Verifier.constant_witness
#print axioms PvsNP.Verifier.large_witness
#print axioms PvsNP.BatchTest.avoid_subset
#print axioms PvsNP.BatchTest.long_witness_batches
#print axioms PvsNP.PolyTime.joinWords
#print axioms PvsNP.Verifier.readPair_run
#print axioms PvsNP.Verifier.inP_proposed
#print axioms PvsNP.Verifier.inP_of_proposals
#print axioms PvsNP.BatchTest.track_iff
#print axioms PvsNP.BatchTest.Track.no_proposals
#print axioms PvsNP.BatchTest.Track.no_short_hints

-- Polynomial-size circuits for arbitrary machines from Basic.lean
#print axioms PvsNP.Decider.DecidesWithin.circuits
#print axioms PvsNP.InP.hasPolyCircuits
#print axioms PvsNP.InNP.verifier_circuits
#print axioms PvsNP.pNeNP_of_circuit_lower_bound
#print axioms PvsNP.P_ssubset_polyCircuits
#print axioms PvsNP.lengthDiagonal_outside
#print axioms PvsNP.CountingGap.hard_not_inP
#print axioms PvsNP.CountingGap.exponential_time_lower_bound
#print axioms PvsNP.CountingGap.Sample.poly_iff_count
#print axioms PvsNP.CountingGap.Sample.answer_iff
#print axioms PvsNP.CountingGap.Witness.many_incompressible
#print axioms PvsNP.CountingGap.Witness.decoder_upper
#print axioms PvsNP.CountingGap.Witness.separation_of_almost_agreement
#print axioms PvsNP.Correlation.negligible_agreement
#print axioms PvsNP.Correlation.not_inP

-- A nonuniform characterization using one linear-time verifier
#print axioms PvsNP.Tape.Runner.exact_run
#print axioms PvsNP.Tape.tape_inNP
#print axioms PvsNP.Tape.accepts_program
#print axioms PvsNP.Tape.compile_circuit
#print axioms PvsNP.Projection.represents
#print axioms PvsNP.Projection.small_arity
#print axioms PvsNP.Projection.tape_iff
#print axioms PvsNP.Projection.np_poly_iff
#print axioms PvsNP.Projection.collapse_iff
#print axioms PvsNP.Projection.separation_of_gap
#print axioms PvsNP.Projection.exhaustive_upper
#print axioms PvsNP.Projection.tight_size
#print axioms PvsNP.Projection.exact_maximum
#print axioms PvsNP.Projection.maximum_lower
#print axioms PvsNP.Projection.maximum_upper
#print axioms PvsNP.Projection.input_bound
#print axioms PvsNP.Projection.split_upper
#print axioms PvsNP.Projection.maximum_sqrt
#print axioms PvsNP.Projection.hard_tradeoff
#print axioms PvsNP.Projection.hard_projection_lower
#print axioms PvsNP.Projection.np_poly_iff_maximum
#print axioms PvsNP.Projection.separation_of_growth
#print axioms PvsNP.Projection.hard_exponential_of_bound
#print axioms PvsNP.Projection.separation_of_subexponential
#print axioms PvsNP.Projection.separation_of_correlation
#print axioms PvsNP.Projection.FourBits.table
#print axioms PvsNP.InNP.hasPolyProjections
#print axioms PvsNP.NondetCounting.finite_lower_bound
#print axioms PvsNP.NondetCounting.no_poly_projections
#print axioms PvsNP.NondetCounting.outside

-- Explicit bounded interpreters, closure and two uniformity obstructions
#print axioms PvsNP.InP.inter
#print axioms PvsNP.inP_of_finite_tests
#print axioms PvsNP.UniformDiagonal.compile_correct
#print axioms PvsNP.UniformDiagonal.det_not_inP
#print axioms PvsNP.UniformDiagonal.signed_not_in_np_or_conp
#print axioms PvsNP.UniformDiagonal.separation_iff_bounded_batches
#print axioms PvsNP.UniformDiagonal.constant_time_obstruction
#print axioms PvsNP.ProgramSound.sound
#print axioms PvsNP.ProgramSound.complete
#print axioms PvsNP.PriorityBalance.bounded_P
#print axioms PvsNP.PriorityBalance.separation_of_excess
#print axioms PvsNP.PriorityBalance.outside_NP

-- One sequence of pairs and the sparse refinement
#print axioms PvsNP.PairCriterion.verifier_iff
#print axioms PvsNP.PairCriterion.common_prefix
#print axioms PvsNP.PairSearch.infinite_cell
#print axioms PvsNP.Buckets.hits
#print axioms PvsNP.SparsePairs.active_often
#print axioms PvsNP.SparsePairs.fresh
#print axioms PvsNP.SparsePairs.p_half
#print axioms PvsNP.SparsePairs.perfect_often_iff
#print axioms PvsNP.SparsePairs.separation_iff
#print axioms PvsNP.SparsePairs.agreement_on_sample_iff
#print axioms PvsNP.SparsePairs.endpoint_certificates_bounded
#print axioms PvsNP.SparsePairs.unavoidable_errors
#print axioms PvsNP.SparsePairs.advice_constant
#print axioms PvsNP.SparsePairs.advice_perfect
#print axioms PvsNP.SparsePairs.advice_outside
#print axioms PvsNP.SparsePairs.target_outside
#print axioms PvsNP.SparsePairs.fit_finite

-- Disjoint finite tests with a sharp threshold at half
#print axioms PvsNP.BatchTest.Batch.Valid.correct
#print axioms PvsNP.BatchTest.different_lengths
#print axioms PvsNP.BatchTest.nonempty
#print axioms PvsNP.BatchTest.p_score
#print axioms PvsNP.BatchTest.perfect
#print axioms PvsNP.BatchTest.separation_iff
#print axioms PvsNP.BatchTest.grows
#print axioms PvsNP.BatchTest.eventually_half
#print axioms PvsNP.BatchTest.often_perfect
#print axioms PvsNP.BatchTest.often_beats_half_iff
#print axioms PvsNP.BatchTest.bounded_lead_iff

-- Actual bounded verifier descriptions and one sequence of natural numbers
#print axioms PvsNP.VerifierCode.realize_iff
#print axioms PvsNP.VerifierCode.sound
#print axioms PvsNP.VerifierCode.complete
#print axioms PvsNP.Threshold.fit_prefix
#print axioms PvsNP.Threshold.has_winner
#print axioms PvsNP.Threshold.separation_iff_recurs
#print axioms PvsNP.Threshold.escape_iff
#print axioms PvsNP.Threshold.separation_iff_bounded_subsequence
#print axioms PvsNP.Threshold.loses_often
#print axioms PvsNP.Threshold.prefix_escapes
#print axioms PvsNP.Threshold.separation_iff_extremes

-- Oracle results concern a separate computation model
#print axioms PvsNP.OracleDiagonal.clocked_separation
#print axioms PvsNP.OracleDiagonal.oracle_separation
#print axioms PvsNP.OracleDiagonal.noncomputable_oracle
