import PvsNP.Basic
import PvsNP.PSubsetNP
import PvsNP.Sanity
import PvsNP.Complement
import PvsNP.Reduction
import PvsNP.LowerBound
import PvsNP.LastTrue
import PvsNP.Query
import PvsNP.Shannon
import PvsNP.Khrapchenko
import PvsNP.Research
import PvsNP.Oracle.BGS
import PvsNP.Query.Certificates
import PvsNP.Natural
import PvsNP.Automata
import PvsNP.Comm
import PvsNP.PHP
import PvsNP.KW
import PvsNP.AUY
import PvsNP.Barrington
import PvsNP.Majority
import PvsNP.OneTape
import PvsNP.RandComm
import PvsNP.Spira
import PvsNP.Smolensky
import PvsNP.Tableau
import PvsNP.CSP
import PvsNP.CookLevin
import PvsNP.ThreeSAT
import PvsNP.Gates
import PvsNP.PPoly
import PvsNP.GateCount
import PvsNP.GateLower
import PvsNP.SpaceTime
import PvsNP.SearchSAT
import PvsNP.Resolution
import PvsNP.CircuitRoute
import PvsNP.HardFamily
import PvsNP.SumCheck
import PvsNP.SumCheckSAT
import PvsNP.Haken
import PvsNP.MonotoneSwitch
import PvsNP.Andreev
import PvsNP.MonotoneUpper
import PvsNP.Designs
import PvsNP.Slice
import PvsNP.BLR
import PvsNP.Derand
import PvsNP.Isolation
import PvsNP.Nechiporuk
import PvsNP.CliqueMonotone
import PvsNP.Discrepancy
import PvsNP.CommRank
import PvsNP.Shamir
import PvsNP.QBFReach
import PvsNP.Switching
import PvsNP.GoldreichLevin
import PvsNP.Sensitivity
import PvsNP.ResWidth
import PvsNP.QuadPCP
import PvsNP.KarpLipton
import PvsNP.FoolingRank
import PvsNP.RandomSelfReduce
import PvsNP.CliqueSeparator
import PvsNP.BranchingNechiporuk
import PvsNP.HardCore
import PvsNP.Tseitin
import PvsNP.Interpolation
import PvsNP.ThresholdIP
import PvsNP.SetLowerBound
import PvsNP.HadamardPCP
import PvsNP.TseitinWidth
import PvsNP.Fortune
import PvsNP.Huang
import PvsNP.CliqueColouring
import PvsNP.NisanWigderson
import PvsNP.PermanentIP
import PvsNP.ParityAC0
import PvsNP.Coding
import PvsNP.ReadOnce
import PvsNP.LogRank
import PvsNP.CliqueExp
import PvsNP.CliqueColouringExp
import PvsNP.Karp
import PvsNP.TwoSAT
import PvsNP.Mahaney
import PvsNP.GapReductions
import PvsNP.RandQuery
import PvsNP.Shrinkage
import PvsNP.PolyCorrelation
import PvsNP.ProtBalance
import PvsNP.ShannonUpper
import PvsNP.BlumMicali
import PvsNP.MultipartyGIP
import PvsNP.ResWidthDag
import PvsNP.CuttingPlanes
import PvsNP.ZKGI
import PvsNP.Toda
import PvsNP.InductiveCounting
import PvsNP.PPZ
import PvsNP.MatchingPIT
import PvsNP.LongCode
import PvsNP.Rigidity
import PvsNP.MonotoneReal
import PvsNP.Comparison
import PvsNP.SizeHierarchy
import PvsNP.LMN
import PvsNP.Isomorphism
import PvsNP.SymAnd
import PvsNP.RandomXor
import PvsNP.OBDD
import PvsNP.Influence
import PvsNP.Newman
import PvsNP.ExtendedResolution
import PvsNP.Evasive
import PvsNP.Karp2
import PvsNP.CliqueReal
import PvsNP.CPInterpolation
import PvsNP.CuttingPlanesExp
import PvsNP.PPZAlgorithm
import PvsNP.GGM
import PvsNP.Fork
import PvsNP.Pebbling

/-!
What is proved here, with the axioms each result depends on. `PNeNP` itself is a definition
(the statement of the conjecture); there is no theorem proving it.
-/

-- The classes and the conjecture
#print axioms PvsNP.P_subset_NP
#print axioms PvsNP.pNeNP_iff
#print axioms PvsNP.p_eq_np_iff
#print axioms PvsNP.inP_empty
#print axioms PvsNP.inP_univ
-- Complement
#print axioms PvsNP.InP.compl
#print axioms PvsNP.P_subset_coNP
#print axioms PvsNP.pNeNP_of_np_ne_coNP
-- Reductions
#print axioms PvsNP.polyTime_of_mathlib
#print axioms PvsNP.Decider.comp_decides
#print axioms PvsNP.Reduces.inP
#print axioms PvsNP.p_eq_np_of_npHard
#print axioms PvsNP.NPComplete.pNeNP_iff
#print axioms PvsNP.Reduces.trans
#print axioms PvsNP.NPComplete.of_reduces
#print axioms PvsNP.NPComplete.inP_iff
-- Lower bounds
#print axioms PvsNP.Decider.agree_of_common_prefix
#print axioms PvsNP.lastTrue_lower_bound
#print axioms PvsNP.inP_lastTrue
#print axioms PvsNP.lastTrue_verifier_lower_bound
#print axioms PvsNP.or_needs_all_queries
#print axioms PvsNP.or_certificate
#print axioms PvsNP.exists_hard_function
#print axioms PvsNP.Formula.khrapchenko
#print axioms PvsNP.edges_sq_le
#print axioms PvsNP.parity_formula_lower_bound
-- Relativization (Oracle/): the Baker–Gill–Solovay theorem
#print axioms PvsNP.PO_subset_NPO
#print axioms PvsNP.sepLang_inNPO
#print axioms PvsNP.sepLang_not_inPO
#print axioms PvsNP.exists_oracle_P_ne_NP
#print axioms PvsNP.colO_eq
#print axioms PvsNP.inPO_of_inNPO_colO
#print axioms PvsNP.exists_oracle_P_eq_NP
#print axioms PvsNP.baker_gill_solovay
#print axioms PvsNP.relativization_barrier
#print axioms PvsNP.exists_not_inNPO
#print axioms PvsNP.sepLang_exponential
#print axioms PvsNP.exists_oracle_NP_ne_coNP
#print axioms PvsNP.InPO.compl
#print axioms PvsNP.NPO_eq_coNPO_of_PO_eq_NPO
#print axioms PvsNP.oracle_worlds
-- Query model: certificates versus decision trees
#print axioms PvsNP.certificate_of_dtree
#print axioms PvsNP.exists_dtree_of_certificates
-- Khrapchenko's argument as a natural proof
#print axioms PvsNP.Natural.large_cut_needs_quadratic
#print axioms PvsNP.Natural.card_khrLarge
#print axioms PvsNP.Natural.natural_distinguisher
-- Relativization, continued
#print axioms PvsNP.flagLang_inNPO
#print axioms PvsNP.exists_oracle_P_ne_NP_inter_coNP
#print axioms PvsNP.flagLang_ncO_exponential
-- Nondeterminism versus determinism where it is provable
#print axioms PvsNP.Automata.dfa_lower_bound
#print axioms PvsNP.Automata.kthNFA_accepts
#print axioms PvsNP.Automata.nfa_dfa_gap
#print axioms PvsNP.Comm.fooling_le_leaves
#print axioms PvsNP.Comm.neq_cost
#print axioms PvsNP.Comm.neq_cover
#print axioms PvsNP.Comm.neq_gap
-- Proof complexity: tree-like resolution and the pigeonhole principle
#print axioms PvsNP.PHP.php_search_lower_bound
#print axioms PvsNP.PHP.RTree.toSTree_solves
#print axioms PvsNP.PHP.php_treelike_resolution_lower_bound
-- Karchmer–Wigderson: formula depth is a communication complexity
#print axioms PvsNP.KW.ofFormula_solves
#print axioms PvsNP.KW.exists_formula
#print axioms PvsNP.KW.karchmer_wigderson
#print axioms PvsNP.KW.karchmer_wigderson_leaves
#print axioms PvsNP.KW.parity_game_lower_bound
-- Communication complexity: P = NP ∩ coNP and NP ≠ coNP
#print axioms PvsNP.Comm.fooling_le_cover
#print axioms PvsNP.Comm.neq_zero_cover
#print axioms PvsNP.Comm.aho_ullman_yannakakis
-- Barrington's theorem: width-5 programs compute log-depth formulas
#print axioms PvsNP.Barrington.comm_eq
#print axioms PvsNP.Barrington.barrington
#print axioms PvsNP.Barrington.barrington_accepts
#print axioms PvsNP.Barrington.prog_of_formula
#print axioms PvsNP.Barrington.formula_of_prog
-- Khrapchenko for thresholds and majority
#print axioms PvsNP.Majority.threshold_formula_lower_bound
#print axioms PvsNP.Majority.majority_formula_lower_bound
-- One-tape Turing machines: palindromes need quadratic time
#print axioms PvsNP.OneTape.cut_paste
#print axioms PvsNP.OneTape.sum_crossSeq_le
#print axioms PvsNP.OneTape.palindrome_lower_bound
#print axioms PvsNP.OneTape.palindrome_time
-- Randomness in communication
#print axioms PvsNP.RandComm.card_mask_ne
#print axioms PvsNP.RandComm.randomness_helps
-- Spira: balancing formulas
#print axioms PvsNP.Spira.exists_split
#print axioms PvsNP.Spira.spira
#print axioms PvsNP.Spira.formula_to_program
-- Razborov–Smolensky: parity against bounded-depth circuits with MOD-3 gates
#print axioms PvsNP.Smolensky.parity_agree_le
#print axioms PvsNP.Smolensky.approx
#print axioms PvsNP.Smolensky.smolensky
#print axioms PvsNP.Smolensky.choose_half_sq_le
#print axioms PvsNP.Smolensky.parity_lower_bound
-- Cook–Levin: acceptance within T steps as an explicit CNF
#print axioms PvsNP.OneTape.loc_enc
#print axioms PvsNP.OneTape.tableau_iff
#print axioms PvsNP.SAT.satCNF_ofRel
#print axioms PvsNP.SAT.satisfiable_toCNF
#print axioms PvsNP.OneTape.grid_iff
#print axioms PvsNP.OneTape.cook_levin
#print axioms PvsNP.OneTape.cookLevin_width
#print axioms PvsNP.OneTape.cookLevin_length
#print axioms PvsNP.OneTape.cook_levin_verifier
-- SAT to 3-SAT to Independent Set
#print axioms PvsNP.SAT.satisfiable_to3
#print axioms PvsNP.SAT.width_to3
#print axioms PvsNP.SAT.sat_iff_indep
#print axioms PvsNP.OneTape.verifier_iff_indep
#print axioms PvsNP.OneTape.length_to3_cookLevin
-- Fast machines have small circuits
#print axioms PvsNP.Gates.Prog.subst
#print axioms PvsNP.Gates.exists_reach
#print axioms PvsNP.OneTape.machine_to_circuit
#print axioms PvsNP.OneTape.no_fast_machine
#print axioms PvsNP.OneTape.no_machine_of_circuit_lower_bound
#print axioms PvsNP.OneTape.verifier_to_circuit
-- Counting circuits
#print axioms PvsNP.Gates.reach_bound
#print axioms PvsNP.Gates.exists_hard
#print axioms PvsNP.Gates.size_hierarchy
-- A linear circuit lower bound; formulas as circuits
#print axioms PvsNP.Gates.card_le_of_dep
#print axioms PvsNP.Gates.parity_size
#print axioms PvsNP.Formula.size_eval
-- Space bounds time
#print axioms PvsNP.OneTape.time_lt_of_space
-- Search to decision; resolution
#print axioms PvsNP.SAT.search_correct
#print axioms PvsNP.SAT.length_search
#print axioms PvsNP.SAT.Res.sound
#print axioms PvsNP.SAT.res_complete
#print axioms PvsNP.SAT.unsat_iff_res
-- The circuit route, for one-tape machines
#print axioms PvsNP.OneTape.inP_inNP
#print axioms PvsNP.OneTape.inP_polySize
#print axioms PvsNP.OneTape.separation_of_circuit_lower_bound
#print axioms PvsNP.OneTape.exists_not_polySize
#print axioms PvsNP.OneTape.exists_not_inP
-- Sum-check and an interactive proof of unsatisfiability
#print axioms PvsNP.SumCheck.completeness
#print axioms PvsNP.SumCheck.soundness
#print axioms PvsNP.SumCheck.lowDeg_eval
#print axioms PvsNP.SumCheck.eval_cnfPoly
#print axioms PvsNP.SumCheck.count_protocol
#print axioms PvsNP.SumCheck.unsat_protocol
-- Haken's theorem: general resolution needs exponential size for the pigeonhole principle
#print axioms PvsNP.Haken.sat_iff_pos
#print axioms PvsNP.Haken.width
#print axioms PvsNP.Haken.step_lemma
#print axioms PvsNP.Haken.haken_lines
#print axioms PvsNP.Haken.php_unsat
#print axioms PvsNP.Haken.php_refutable
#print axioms PvsNP.Haken.resolution_php_lower_bound
-- Monotone circuits: switching lemma, criterion, and Andreev's polynomial function
#print axioms PvsNP.Monotone.switching
#print axioms PvsNP.Monotone.switching_dual
#print axioms PvsNP.Monotone.criterion
#print axioms PvsNP.Monotone.no_cover
#print axioms PvsNP.Monotone.no_cnf
#print axioms PvsNP.Monotone.andreev_lower_bound
#print axioms PvsNP.Monotone.andreev_zmod
#print axioms PvsNP.Monotone.MProg.monotone
#print axioms PvsNP.Monotone.exists_mprog_dnf
#print axioms PvsNP.Monotone.polyFun_upper
#print axioms PvsNP.Monotone.nw_design
-- Slice functions: monotone lower bounds for slices would give general lower bounds
#print axioms PvsNP.Monotone.mreach_thr
#print axioms PvsNP.Monotone.slice_of_size
#print axioms PvsNP.Monotone.size_lower_of_slice_lower
#print axioms PvsNP.Monotone.separation_of_slice_lower_bound
-- BLR linearity test
#print axioms PvsNP.BLR.blr_completeness
#print axioms PvsNP.BLR.blr_soundness
#print axioms PvsNP.BLR.blr_self_correct
#print axioms PvsNP.BLR.blr_local_decode
-- Counting cores of Adleman and Sipser-Gacs-Lautemann
#print axioms PvsNP.Derand.exists_forall_not_of_card_mul_lt
#print axioms PvsNP.Derand.card_misled_mul_le
#print axioms PvsNP.Derand.exists_advice_majority_bits
#print axioms PvsNP.Derand.exists_mul_shifts_cover
#print axioms PvsNP.Derand.exists_forall_mul_notMem
#print axioms PvsNP.Derand.sigma2_iff
#print axioms PvsNP.Derand.pi2_iff
-- Valiant-Vazirani isolation
#print axioms PvsNP.Isolation.isolation
#print axioms PvsNP.Isolation.affine_pairwise
#print axioms PvsNP.Isolation.affine_isolation
#print axioms PvsNP.Isolation.exists_affine_isolation
-- Nechiporuk
#print axioms PvsNP.Nechiporuk.two_mul_card_subfunctions_add_one_le
#print axioms PvsNP.Nechiporuk.nechiporuk
#print axioms PvsNP.Nechiporuk.choose_le_card_subfunctions_ED
#print axioms PvsNP.Nechiporuk.ED_leaves_ge
#print axioms PvsNP.Nechiporuk.ED_leaves_ge_sq
-- Razborov's monotone clique bound
#print axioms PvsNP.Clique.no_cover
#print axioms PvsNP.Clique.no_cnf
#print axioms PvsNP.Clique.clique_criterion
#print axioms PvsNP.Clique.clique_lower_bound
#print axioms PvsNP.Clique.clique_superpolynomial
#print axioms PvsNP.Clique.clique_upper
-- Discrepancy and inner product
#print axioms PvsNP.Discrepancy.lindsey
#print axioms PvsNP.Discrepancy.ip_cost
#print axioms PvsNP.Discrepancy.agree_bound
#print axioms PvsNP.Discrepancy.randomized_ip_cost
#print axioms PvsNP.Discrepancy.ip_cover_card
-- Rank lower bound in communication complexity
#print axioms PvsNP.CommRank.rank_le_leaves
#print axioms PvsNP.CommRank.geFn_leaves
#print axioms PvsNP.CommRank.rank_disj
#print axioms PvsNP.CommRank.disj_cost
#print axioms PvsNP.CommRank.rank_le_card_of_partition
-- Shamir's protocol for quantified Boolean formulas
#print axioms PvsNP.Shamir.completeness
#print axioms PvsNP.Shamir.soundness
#print axioms PvsNP.Shamir.value_qbfOps
#print axioms PvsNP.Shamir.lowDeg_qbfOps
#print axioms PvsNP.Shamir.QBF.value_ops_eq_one_iff
#print axioms PvsNP.Shamir.QBF.protocol
#print axioms PvsNP.Shamir.QBF.protocol_zmod
-- Stockmeyer-Meyer reachability formula
#print axioms PvsNP.QBF.eval_reach
#print axioms PvsNP.QBF.size_reach
#print axioms PvsNP.QBF.two_pow_le_size_reachNaive
#print axioms PvsNP.QBF.eval_reach_iff_reflTransGen
#print axioms PvsNP.QBF.exists_reach_formula_of_encoding
-- Hastad's switching lemma
#print axioms PvsNP.Switching.card_depth_ge_le
#print axioms PvsNP.Switching.exists_dtree
#print axioms PvsNP.Switching.switching_lemma
#print axioms PvsNP.Switching.switching_lemma_prob
-- Goldreich-Levin decoding
#print axioms PvsNP.GL.johnson_agree
#print axioms PvsNP.GL.rsum_pair_uniform
#print axioms PvsNP.GL.gl_majority
#print axioms PvsNP.GL.gl_decode
#print axioms PvsNP.GL.gl_exists_seed
#print axioms PvsNP.Sens.s_le_bs
#print axioms PvsNP.Sens.bs_le_C
#print axioms PvsNP.Sens.exists_cert_of_s_le
#print axioms PvsNP.Sens.bs_C_D_polynomially_related
#print axioms PvsNP.Sens.or_measures
#print axioms PvsNP.Sens.deg_le_D
#print axioms PvsNP.Sens.deg_and_or_parity
#print axioms PvsNP.Sens.existsUnique_multilinear_represents
#print axioms PvsNP.ResWidth.resW_of_treeRefutes
#print axioms PvsNP.ResWidth.resW_of_leaves_lt
#print axioms PvsNP.ResWidth.leaves_gt_of_not_resW
#print axioms PvsNP.ResWidth.two_pow_le_minLeaves
#print axioms PvsNP.ResWidth.resN_of_treeRefutes
#print axioms PvsNP.ResWidth.unsat_iff_exists_resW
#print axioms PvsNP.QuadPCP.completeness
#print axioms PvsNP.QuadPCP.soundness
#print axioms PvsNP.QuadPCP.soundness_fin
#print axioms PvsNP.QuadPCP.card_selfCorrect_ne
#print axioms PvsNP.QuadPCP.soundness_selfCorrect_additive
#print axioms PvsNP.QuadPCP.satisfiable_iff_exists_isSolution
#print axioms PvsNP.QuadPCP.cnf_accepts_dichotomy
#print axioms PvsNP.SAT.karp_lipton
#print axioms PvsNP.SAT.karp_lipton_sigma3
#print axioms PvsNP.FoolingRank.rank_hadamard_le
#print axioms PvsNP.FoolingRank.fooling_true_card_le_rank_sq
#print axioms PvsNP.FoolingRank.fooling_card_le_rank_succ_sq
#print axioms PvsNP.FoolingRank.ip_gap
#print axioms PvsNP.RSR.decode_eq
#print axioms PvsNP.RSR.card_decode_ne_le
#print axioms PvsNP.RSR.rsr_exists
#print axioms PvsNP.RSR.mvPolynomial_rsr
#print axioms PvsNP.RSR.permanent_rsr_exists
#print axioms PvsNP.RSR.det_rsr
#print axioms PvsNP.Clique.separator_lower_bound
#print axioms PvsNP.Clique.separator_superpolynomial
#print axioms PvsNP.Clique.clique_colouring_unsat
#print axioms PvsNP.Clique.clique_colouring_refutable
#print axioms PvsNP.Clique.interpolationProperty
#print axioms PvsNP.Clique.clique_colouring_resolution_lower_bound
#print axioms PvsNP.Clique.clique_colouring_resolution_superpolynomial
#print axioms PvsNP.Clique.length_clique_colouring_le
#print axioms PvsNP.Clique.clique_colouring_summary
#print axioms PvsNP.Nechiporuk.BP.card_subfunctions_le
#print axioms PvsNP.Nechiporuk.BP.nechiporuk
#print axioms PvsNP.Nechiporuk.ED_bp_size_ge
#print axioms PvsNP.Nechiporuk.ED_bp_size_ge_sq
#print axioms PvsNP.GL.card_good_ge
#print axioms PvsNP.GL.good_seeds
#print axioms PvsNP.GL.hardcore_reduction
#print axioms PvsNP.GL.hardcore_bit
#print axioms PvsNP.GL.card_queries_le
#print axioms PvsNP.Tseitin.exists_isTseitin
#print axioms PvsNP.Tseitin.tseitin
#print axioms PvsNP.Tseitin.tseitin_size
#print axioms PvsNP.Tseitin.verifier_to_cnf
#print axioms PvsNP.Tseitin.inNP_to_cnf
#print axioms PvsNP.Tseitin.inNP_to_sat
#print axioms PvsNP.Interpolation.monotone_interpolation
#print axioms PvsNP.Interpolation.monotone_interpolant_dual
#print axioms PvsNP.Interpolation.interpolation
#print axioms PvsNP.Interpolation.resolution_lines_of_monotone_bound
#print axioms PvsNP.Interpolation.mprog_monotone
#print axioms PvsNP.ThresholdIP.corr_sq_le
#print axioms PvsNP.ThresholdIP.weight_lower_bound
#print axioms PvsNP.ThresholdIP.threshold_gate_weight
#print axioms PvsNP.ThresholdIP.majority_of_rects_card
#print axioms PvsNP.ThresholdIP.threshold_of_parities
#print axioms PvsNP.ThresholdIP.threshold_of_thresholds
#print axioms PvsNP.SetLB.card_accept_mul_le
#print axioms PvsNP.SetLB.two_mul_card_mul_le
#print axioms PvsNP.SetLB.accept_gap
#print axioms PvsNP.SetLB.card_isoAutPairs
#print axioms PvsNP.SetLB.card_gniSet_eq_two_mul_iff
#print axioms PvsNP.SetLB.gni_gap
#print axioms PvsNP.SetLB.gni_protocol
#print axioms PvsNP.HadamardPCP.blr_soundness_lin
#print axioms PvsNP.HadamardPCP.blr_soundness_linMat
#print axioms PvsNP.HadamardPCP.pcp_completeness
#print axioms PvsNP.HadamardPCP.pcp_soundness
#print axioms PvsNP.HadamardPCP.pcp_soundness_repeated
#print axioms PvsNP.HadamardPCP.cnf_pcp
#print axioms PvsNP.HadamardPCP.cnf_pcp_half
#print axioms PvsNP.TseitinFormula.tseitin_unsat
#print axioms PvsNP.TseitinFormula.boundary_subset_vars
#print axioms PvsNP.TseitinFormula.not_resW_tseitin
#print axioms PvsNP.TseitinFormula.grid_isoperimetric
#print axioms PvsNP.TseitinFormula.grid_not_resW
#print axioms PvsNP.TseitinFormula.gridTseitin_leaves
#print axioms PvsNP.TseitinFormula.gridTseitin_refutable
#print axioms PvsNP.TseitinFormula.length_gridTseitin_le
#print axioms PvsNP.Fortune.found_root_iff
#print axioms PvsNP.Fortune.steps_le
#print axioms PvsNP.Fortune.steps_le_of_noCollision
#print axioms PvsNP.Fortune.exists_steps_gt
#print axioms PvsNP.Fortune.plain_snd_of_not_sat
#print axioms PvsNP.Fortune.fortune_cnf
#print axioms PvsNP.Fortune.fortune_cnf_of_reduction
#print axioms PvsNP.Sens.Archive.huang_degree_theorem
#print axioms PvsNP.Sens.huang_adjacent
#print axioms PvsNP.Sens.exists_le_s_sq_of_sum_sign_ne_zero
#print axioms PvsNP.Sens.sum_sign_ne_zero_iff_deg_eq
#print axioms PvsNP.Sens.deg_le_sMax_sq
#print axioms PvsNP.Sens.deg_s_bs_C_D_chain
#print axioms PvsNP.NW.exists_hybrid_gap
#print axioms PvsNP.NW.exists_next_bit_predictor_fixed
#print axioms PvsNP.NW.distinguisher_gives_approximator
#print axioms PvsNP.NW.gap_le_of_approximators_le
#print axioms PvsNP.NW.nw_polynomial_design
#print axioms PvsNP.PermIP.permanent_succ_row_zero
#print axioms PvsNP.PermIP.natDegree_gPoly_le
#print axioms PvsNP.PermIP.round_sound
#print axioms PvsNP.PermIP.completeness
#print axioms PvsNP.PermIP.soundness
#print axioms PvsNP.PermIP.protocol_zmod
#print axioms PvsNP.PermIP.permanent_adj
#print axioms PvsNP.PermIP.matching_protocol
#print axioms PvsNP.AC0.two_pow_le_length_of_parity
#print axioms PvsNP.AC0.card_stars_le_depth_of_parity
#print axioms PvsNP.AC0.ext_switching
#print axioms PvsNP.AC0.exists_good_restriction
#print axioms PvsNP.AC0.parity_circuit_lower_bound
#print axioms PvsNP.AC0.parity_circuit_lower_bound_pow
#print axioms PvsNP.AC0.parity_circuit_superpolynomial
#print axioms PvsNP.AC0.parity_lower_bound_pow
#print axioms PvsNP.AC0.parity_superpolynomial
#print axioms PvsNP.AC0.exists_parity_ckt
#print axioms PvsNP.Coding.affine_collision
#print axioms PvsNP.Coding.coding_lemma
#print axioms PvsNP.Coding.approx_count
#print axioms PvsNP.Coding.leftover_collision
#print axioms PvsNP.Coding.leftover_statDist
#print axioms PvsNP.ReadOnce.QBP.sum_pow_le_card
#print axioms PvsNP.ReadOnce.rs_mixed
#print axioms PvsNP.ReadOnce.lowDegree_readOnce_lower_bound
#print axioms PvsNP.ReadOnce.exists_rs_program
#print axioms PvsNP.ReadOnce.lowDegree_separation
#print axioms PvsNP.ReadOnce.code_readOnce_lower_bound_bool
#print axioms PvsNP.LogRank.ncard_rows_le_two_pow
#print axioms PvsNP.LogRank.exists_prot_of_rank
#print axioms PvsNP.LogRank.detCost_sandwich
#print axioms PvsNP.LogRank.rank_offDiag_le
#print axioms PvsNP.LogRank.nw_step
#print axioms PvsNP.LogRank.nw_leaves
#print axioms PvsNP.LogRank.nw_clog_leaves
#print axioms PvsNP.LogRank.detCost_eqFn_bits
#print axioms PvsNP.Clique.exists_sunflower
#print axioms PvsNP.Clique.card_pluck_le
#print axioms PvsNP.Clique.approx_all
#print axioms PvsNP.Clique.exp_criterion
#print axioms PvsNP.Clique.separator_exp_lower_bound
#print axioms PvsNP.Clique.clique_exp_lower_bound
#print axioms PvsNP.Clique.clique_exponential
#print axioms PvsNP.Clique.clique_exp_bounds
#print axioms PvsNP.Clique.clique_colouring_resolution_exp
#print axioms PvsNP.Clique.clique_colouring_resolution_two_pow
#print axioms PvsNP.Clique.length_clique_colouring_exp_le
#print axioms PvsNP.Clique.clique_colouring_exp_summary
#print axioms PvsNP.Karp.sat_iff_indepSet
#print axioms PvsNP.Karp.sat_iff_clique
#print axioms PvsNP.Karp.sat_iff_vertexCover
#print axioms PvsNP.Karp.sat_iff_subsetSum
#print axioms PvsNP.Karp.sat_iff_sublist_sum
#print axioms PvsNP.Karp.sat_iff_colorable
#print axioms PvsNP.Karp.sat_iff_colorable_to3
#print axioms PvsNP.Karp.verifier_iff_clique
#print axioms PvsNP.Karp.verifier_iff_colorable
#print axioms PvsNP.TwoSAT.unsat_iff_resW_two
#print axioms PvsNP.TwoSAT.sat_decides
#print axioms PvsNP.TwoSAT.twoSat_iff
#print axioms PvsNP.TwoSAT.exists_short_refutation
#print axioms PvsNP.TwoSAT.exists_short_resLines
#print axioms PvsNP.TwoSAT.resW_three_incomplete
#print axioms PvsNP.TwoSAT.horn_sat_iff
#print axioms PvsNP.TwoSAT.horn_least_model
#print axioms PvsNP.TwoSAT.hornSat_iff
#print axioms PvsNP.TwoSAT.horn_unit_refutation
#print axioms PvsNP.Mahaney.leftSet_iff_lex
#print axioms PvsNP.Mahaney.take_mem_level
#print axioms PvsNP.Mahaney.length_level_le
#print axioms PvsNP.Mahaney.examined_le
#print axioms PvsNP.Mahaney.any_good_level_iff
#print axioms PvsNP.Mahaney.mahaney_cnf
#print axioms PvsNP.Mahaney.mahaney_cnf_of_reduction
#print axioms PvsNP.Gap.Verifier.isGreatest_indepNum
#print axioms PvsNP.Gap.Verifier.indepNum_le
#print axioms PvsNP.Gap.Verifier.numUnsat_toCNF
#print axioms PvsNP.Gap.Verifier.max3sat_gap
#print axioms PvsNP.Gap.cliqueNum_strongPow
#print axioms PvsNP.Gap.indepNum_orPow
#print axioms PvsNP.Gap.clique_gap_pow
#print axioms PvsNP.Gap.hadamardVerifier_sound
#print axioms PvsNP.Gap.fglss_gap_of_cnf
#print axioms PvsNP.Gap.max3sat_gap_of_cnf
#print axioms PvsNP.RandQuery.yao
#print axioms PvsNP.RandQuery.yao_lower_bound
#print axioms PvsNP.RandQuery.or_rand_needs_linear
#print axioms PvsNP.RandQuery.ecost_le
#print axioms PvsNP.RandQuery.sum_cost_rtree
#print axioms PvsNP.RandQuery.D_nandTree
#print axioms PvsNP.RandQuery.nandTree_separation
#print axioms PvsNP.RandQuery.nandTree_bounded_error_separation
#print axioms PvsNP.Shrinkage.exists_optimal
#print axioms PvsNP.Shrinkage.shrink_one
#print axioms PvsNP.Shrinkage.iterated_shrinkage
#print axioms PvsNP.Shrinkage.parity_L_lower_bound
#print axioms PvsNP.Shrinkage.expected_shrinkage
#print axioms PvsNP.Shrinkage.shrinkage_blocks
#print axioms PvsNP.Shrinkage.shrinkage_compose_parity
#print axioms PvsNP.Shrinkage.exists_hard
#print axioms PvsNP.Shrinkage.andreev_lower_bound
#print axioms PvsNP.Shrinkage.andreev_variables_bound
#print axioms PvsNP.PolyCorr.gowers_cs
#print axioms PvsNP.PolyCorr.degLT_polynomial
#print axioms PvsNP.PolyCorr.W_add_degLT
#print axioms PvsNP.PolyCorr.Dn_GIP
#print axioms PvsNP.PolyCorr.W_GIP_explicit
#print axioms PvsNP.PolyCorr.gip_correlation
#print axioms PvsNP.PolyCorr.gip_agreement
#print axioms PvsNP.PolyCorr.gip_correlation_polynomial
#print axioms PvsNP.PolyCorr.not_degLT_GIP
#print axioms PvsNP.ProtBalance.exists_split
#print axioms PvsNP.ProtBalance.exists_balanced
#print axioms PvsNP.ProtBalance.detCost_minLeaves_sandwich
#print axioms PvsNP.ProtBalance.nw_detCost
#print axioms PvsNP.ProtBalance.rank_le_trueLeaves
#print axioms PvsNP.ProtBalance.detCost_eqFn_bits_eq
#print axioms PvsNP.ShannonUpper.shannon_upper
#print axioms PvsNP.ShannonUpper.shannon_upper_param
#print axioms PvsNP.ShannonUpper.reach_depOn
#print axioms PvsNP.ShannonUpper.circuit_of_size
#print axioms PvsNP.ShannonUpper.exists_hard_size
#print axioms PvsNP.ShannonUpper.shannon_tight
#print axioms PvsNP.BMY.card_next_bit_eq
#print axioms PvsNP.BMY.exists_hardcore_predictor
#print axioms PvsNP.BMY.distinguisher_gives_inverter
#print axioms PvsNP.BMY.gap_lt_of_inverter_fails
#print axioms PvsNP.BMY.gap_imageTest
#print axioms PvsNP.BMY.unbounded_test_inverts
#print axioms PvsNP.NOF.Prot.exists_cyl_partition
#print axioms PvsNP.NOF.isCylInt_two_iff
#print axioms PvsNP.NOF.disc_masked
#print axioms PvsNP.NOF.gip_disc
#print axioms PvsNP.NOF.gip_disc_of_pos
#print axioms PvsNP.NOF.corr_gip
#print axioms PvsNP.NOF.gip_cost
#print axioms PvsNP.NOF.gip_cost_of_pos
#print axioms PvsNP.NOF.randomized_gip_cost
#print axioms PvsNP.NOF.gip_cost_gap
#print axioms PvsNP.ResWidth.resW_iff_dag
#print axioms PvsNP.ResWidth.unsat_iff_exists_dagRefutes
#print axioms PvsNP.ResWidth.Dag.restrict
#print axioms PvsNP.ResWidth.resW_of_dag_fat
#print axioms PvsNP.ResWidth.resW_of_dagRefutes
#print axioms PvsNP.ResWidth.resW_of_dagRefutes_sqrt_log
#print axioms PvsNP.ResWidth.two_pow_le_dag_length
#print axioms PvsNP.ResWidth.two_pow_le_minDagSize
#print axioms PvsNP.ResWidth.tseitin_dag_lower_bound
#print axioms PvsNP.ResWidth.complete_not_resW
#print axioms PvsNP.ResWidth.complete_dag_lower_bound
#print axioms PvsNP.ResWidth.completeTseitin_superpolynomial
#print axioms PvsNP.ResWidth.completeTseitin_minDagSize
#print axioms PvsNP.CP.Deriv.sound
#print axioms PvsNP.CP.holds_ofClause
#print axioms PvsNP.CP.Refutes.unsat
#print axioms PvsNP.CP.simulates_resolution
#print axioms PvsNP.CP.Refutes.of_resolution_size
#print axioms PvsNP.CP.derives_atMost
#print axioms PvsNP.CP.php_refutation
#print axioms PvsNP.CP.php_refutation_cubic
#print axioms PvsNP.CP.php_separation
#print axioms PvsNP.ZKGI.completeness
#print axioms PvsNP.ZKGI.soundness_round
#print axioms PvsNP.ZKGI.soundness_rounds
#print axioms PvsNP.ZKGI.soundness_rounds_tight
#print axioms PvsNP.ZKGI.hvzk_card
#print axioms PvsNP.ZKGI.sim_success_card
#print axioms PvsNP.ZKGI.zk_card
#print axioms PvsNP.ZKGI.simRetry_output_prob
#print axioms PvsNP.ZKGI.seq_zk_card
#print axioms PvsNP.Toda.tau_iterate_of_even
#print axioms PvsNP.Toda.tau_iterate_of_odd
#print axioms PvsNP.Toda.tauPolyIter_natDegree
#print axioms PvsNP.Toda.par_par
#print axioms PvsNP.Toda.par_orP
#print axioms PvsNP.Toda.card_odd_eq
#print axioms PvsNP.Toda.decision_rule
#print axioms PvsNP.Toda.card_par_survives_of_exists
#print axioms PvsNP.Toda.card_not_par_amplified_le
#print axioms PvsNP.Toda.exists_iff_one_count
#print axioms PvsNP.Toda.exists_majority_rule
#print axioms PvsNP.IS.mem_R_iff_reachable
#print axioms PvsNP.IS.notMem_R_iff_exists_isNonMem
#print axioms PvsNP.IS.LevelValid.memCount_eq
#print axioms PvsNP.IS.FullCert.Valid.not_reachable
#print axioms PvsNP.IS.exists_valid_of_not_reachable
#print axioms PvsNP.IS.FullCert.Valid.size_le
#print axioms PvsNP.IS.card_state_le
#print axioms PvsNP.IS.exists_accepts_iff
#print axioms PvsNP.IS.reachability_and_non_reachability_certificates
#print axioms PvsNP.PPZ.exists_critical
#print axioms PvsNP.PPZ.coding_lemma
#print axioms PvsNP.PPZ.decode_encode
#print axioms PvsNP.PPZ.encode_prefix_free
#print axioms PvsNP.PPZ.kraft
#print axioms PvsNP.PPZ.card_isolatedIn_pow_mul_le
#print axioms PvsNP.PPZ.card_isolatedSolutions_pow_le
#print axioms PvsNP.PPZ.parity_depth3
#print axioms PvsNP.PPZ.parity_depth3_rpow
#print axioms PvsNP.PPZ.card_isolatedSolutions_attained
#print axioms PvsNP.PPZ.parity_depth3_attained_of_dvd
#print axioms PvsNP.MVV.isolation_lemma
#print axioms PvsNP.MVV.isolation_half
#print axioms PvsNP.MVV.det_edmonds_eq_zero_iff
#print axioms PvsNP.MVV.schwartz_zippel_fintype
#print axioms PvsNP.MVV.edmonds_test
#print axioms PvsNP.MVV.edmonds_test_half
#print axioms PvsNP.MVV.padicValInt_det_weightMatrix
#print axioms PvsNP.MVV.isolated_edge_iff
#print axioms PvsNP.MVV.mvv
#print axioms PvsNP.LongCode.parseval
#print axioms PvsNP.LongCode.sum_wt_mul_chi
#print axioms PvsNP.LongCode.acceptProb_eq
#print axioms PvsNP.LongCode.acceptProb_dictator
#print axioms PvsNP.LongCode.soundness
#print axioms PvsNP.LongCode.soundness_explicit
#print axioms PvsNP.LongCode.soundness_folded
#print axioms PvsNP.LongCode.list_decoding
#print axioms PvsNP.LongCode.linFrac_soundness
#print axioms PvsNP.LongCode.card_accepting
#print axioms PvsNP.LongCode.numSat_soundness
#print axioms PvsNP.Rigidity.depth_reduction_step
#print axioms PvsNP.Rigidity.depth_reduction_iter
#print axioms PvsNP.Rigidity.depth_reduction_iter_paths
#print axioms PvsNP.Rigidity.exists_hdist_le_rank_le
#print axioms PvsNP.Rigidity.RigidAt.le_sq
#print axioms PvsNP.Rigidity.exists_rigidAt_of_count
#print axioms PvsNP.Rigidity.exists_rigidAt_square
#print axioms PvsNP.Rigidity.LinCircuit.Computes.exists_add_of_remove
#print axioms PvsNP.Rigidity.LinCircuit.valiant_decomposition
#print axioms PvsNP.Rigidity.LinCircuit.valiant_rigidity_bound
#print axioms PvsNP.MonoReal.RProg.monotone
#print axioms PvsNP.MonoReal.RProg.of_mprog
#print axioms PvsNP.MonoReal.rSeparates_ind
#print axioms PvsNP.MonoReal.RealSeparatorBound.boolean
#print axioms PvsNP.Comparison.sorting_lower_bound
#print axioms PvsNP.Comparison.sorting_lower_bound_log
#print axioms PvsNP.Comparison.sorting_upper_bound
#print axioms PvsNP.Comparison.max_lower_bound
#print axioms PvsNP.Comparison.max_upper_bound
#print axioms PvsNP.Comparison.minMax_lower_bound_ceil
#print axioms PvsNP.Comparison.minMax_upper_bound
#print axioms PvsNP.Comparison.second_lower_bound
#print axioms PvsNP.Comparison.second_upper_bound
#print axioms PvsNP.SizeHierarchy.minSize_lift
#print axioms PvsNP.SizeHierarchy.size_hierarchy
#print axioms PvsNP.SizeHierarchy.tight_hierarchy
#print axioms PvsNP.SizeHierarchy.chain_ssubset
#print axioms PvsNP.SizeHierarchy.ncard_size_le
#print axioms PvsNP.SizeHierarchy.almost_all_hard
#print axioms PvsNP.SizeHierarchy.almost_all_theta
#print axioms PvsNP.SizeHierarchy.riordan_shannon
#print axioms PvsNP.SizeHierarchy.exists_formula
#print axioms PvsNP.LMN.coef_eq_zero_of_dtree
#print axioms PvsNP.LMN.sum_coef_restrict_sq
#print axioms PvsNP.LMN.choose_le_two_mul_card_inter
#print axioms PvsNP.LMN.card_R_mul_Wgt_le
#print axioms PvsNP.LMN.Wgt_dnf_le
#print axioms PvsNP.LMN.card_not_shallow_circuit
#print axioms PvsNP.LMN.lmn_circuit
#print axioms PvsNP.LMN.lmn_circuit_pow
#print axioms PvsNP.LMN.lmn_circuit_real
#print axioms PvsNP.LMN.lmn_formula
#print axioms PvsNP.LMN.correlation_parity_le
#print axioms PvsNP.LMN.two_pow_le_of_parity
#print axioms PvsNP.Iso.berman_hartmanis
#print axioms PvsNP.Iso.mem_iff_bhEquiv_mem
#print axioms PvsNP.Iso.bhEquiv_eq_fwdCount
#print axioms PvsNP.Iso.fwdCount_snd_le
#print axioms PvsNP.Iso.paddable_iso
#print axioms PvsNP.Iso.exists_dominating_log
#print axioms PvsNP.Iso.IsSelector.exists_advice
#print axioms PvsNP.Iso.IsSelector.advice_bitStrings
#print axioms PvsNP.Iso.not_countable_selective
#print axioms PvsNP.Iso.exists_selective_not_computable
#print axioms PvsNP.SymAnd.announce_eval
#print axioms PvsNP.SymAnd.announce_cost
#print axioms PvsNP.SymAnd.Circuit.exists_prot
#print axioms PvsNP.SymAnd.gip_size
#print axioms PvsNP.SymAnd.gip_size_of_fanin
#print axioms PvsNP.SymAnd.gip_size_sharp
#print axioms PvsNP.SymAnd.gip_size_threshold
#print axioms PvsNP.SymAnd.gip_size_mod
#print axioms PvsNP.SymAnd.gip_size_of_three_quarters
#print axioms PvsNP.SymAnd.gipCircuit_eval
#print axioms PvsNP.SymAnd.gip_size_gap
#print axioms PvsNP.RandomXor.exists_unsat_charge
#print axioms PvsNP.RandomXor.dag_lower_bound_of_expander
#print axioms PvsNP.RandomXor.boundaryExpander_of_nbhd
#print axioms PvsNP.RandomXor.card_bad_lt
#print axioms PvsNP.RandomXor.exists_boundaryExpander
#print axioms PvsNP.RandomXor.exists_hard_cnf_param
#print axioms PvsNP.RandomXor.exists_hard_cnf
#print axioms PvsNP.RandomXor.exists_hard_cnf_minDagSize
#print axioms PvsNP.RandomXor.exists_cnf_exponential_in_size
#print axioms PvsNP.OBDD.IsOrderedBy.isReadOnce
#print axioms PvsNP.OBDD.sum_card_ess_le
#print axioms PvsNP.OBDD.card_subs_le
#print axioms PvsNP.OBDD.exists_obdd_card_eq
#print axioms PvsNP.OBDD.isLeast_obdd_size
#print axioms PvsNP.OBDD.isLeast_obdd_size_of_equiv
#print axioms PvsNP.OBDD.bryant_separation
#print axioms PvsNP.OBDD.lowDegree_obdd_lower_bound
#print axioms PvsNP.OBDD.bitCode_readOnce_lower_bound
#print axioms PvsNP.OBDD.exists_boolean_hard_for_every_order
#print axioms PvsNP.Influence.parseval
#print axioms PvsNP.Influence.Inf_eq
#print axioms PvsNP.Influence.totalInf_eq
#print axioms PvsNP.Influence.poincare
#print axioms PvsNP.Influence.poincare_eq_iff
#print axioms PvsNP.Influence.IsSign.totalInf_le_deg
#print axioms PvsNP.Influence.totalInf_le_sMax
#print axioms PvsNP.Influence.edge_isoperimetric
#print axioms PvsNP.Influence.schwartz_zippel
#print axioms PvsNP.Influence.nisan_szegedy
#print axioms PvsNP.Influence.tree_concentration
#print axioms PvsNP.Influence.osss
#print axioms PvsNP.Influence.exists_influential
#print axioms PvsNP.Newman.exists_good_tuple
#print axioms PvsNP.Newman.newmanProt_cost
#print axioms PvsNP.Newman.newman
#print axioms PvsNP.Newman.newman_of_card_le
#print axioms PvsNP.Newman.newman_general
#print axioms PvsNP.Newman.newman_of_third
#print axioms PvsNP.Newman.publicErr_eqPub
#print axioms PvsNP.Newman.eq_private
#print axioms PvsNP.Newman.detCost_le_of_private
#print axioms PvsNP.Newman.eq_private_lower
#print axioms PvsNP.Newman.eq_private_theta
#print axioms PvsNP.ER.ERLines.sound
#print axioms PvsNP.ER.ERLines.unsat
#print axioms PvsNP.ER.ERLines.of_resLines
#print axioms PvsNP.ER.cook_step
#print axioms PvsNP.ER.cook_iterate
#print axioms PvsNP.ER.er_php_refutation
#print axioms PvsNP.ER.er_php_refutation_vars
#print axioms PvsNP.ER.resolution_vs_extended_resolution
#print axioms PvsNP.ER.er_shorter_than_resolution
#print axioms PvsNP.Evasive.evasive_iff_D
#print axioms PvsNP.Evasive.evasive_of_signedCount_ne_zero
#print axioms PvsNP.Evasive.rivest_vuillemin
#print axioms PvsNP.Evasive.rivest_vuillemin_action
#print axioms PvsNP.Evasive.rivest_vuillemin_cyclic
#print axioms PvsNP.Evasive.Adversary.isEvasive
#print axioms PvsNP.Evasive.SymmetricFn.isEvasive
#print axioms PvsNP.Evasive.threshold_D
#print axioms PvsNP.Evasive.connFn_isEvasive
#print axioms PvsNP.Evasive.exists_tree_connFn
#print axioms PvsNP.Evasive.mux_not_isEvasive
#print axioms PvsNP.Karp.setCover_iff_hittingSet_dual
#print axioms PvsNP.Karp.hasVertexCover_iff_setCover
#print axioms PvsNP.Karp.hasVertexCover_iff_dominating
#print axioms PvsNP.Karp.sat_iff_setCover
#print axioms PvsNP.Karp.sat_iff_dominating
#print axioms PvsNP.Karp.subsetSum_iff_partition
#print axioms PvsNP.Karp.sat_iff_partition
#print axioms PvsNP.Karp.sat_iff_binPacking
#print axioms PvsNP.Karp.naeSat_nae3
#print axioms PvsNP.Karp.naeSat_iff_maxCut
#print axioms PvsNP.Karp.sat_iff_maxCut
#print axioms PvsNP.Karp.sat_iff_exactCover
#print axioms PvsNP.MonoReal.real_exp_criterion
#print axioms PvsNP.MonoReal.real_separator_exp_lower_bound
#print axioms PvsNP.MonoReal.real_separator_exponential
#print axioms PvsNP.MonoReal.boolean_separator_exp_lower_bound
#print axioms PvsNP.MonoReal.real_separator_exp_bounds
#print axioms PvsNP.CP.cp_interpolation
#print axioms PvsNP.CP.cp_clique_interpolation
#print axioms PvsNP.CP.cp_lower_bound_of_real
#print axioms PvsNP.CP.clique_colouring_cp_refutable
#print axioms PvsNP.CP.clique_colouring_cp_exp
#print axioms PvsNP.CP.clique_colouring_cp_two_pow
#print axioms PvsNP.CP.clique_colouring_cp_superpoly
#print axioms PvsNP.CP.clique_colouring_cp_exp_summary
#print axioms PvsNP.CP.clique_colouring_hard_for_resolution_and_cp
#print axioms PvsNP.PPZ.ppz_eq_of_agree
#print axioms PvsNP.PPZ.two_pow_card_forcedSet_le
#print axioms PvsNP.PPZ.two_pow_le_sum_isoDirs
#print axioms PvsNP.PPZ.factorial_pow_mul_le_card_findSet_pow
#print axioms PvsNP.PPZ.ppz_success
#print axioms PvsNP.PPZ.ppz_success_mul
#print axioms PvsNP.PPZ.ppz_success_prob
#print axioms PvsNP.PPZ.card_allFail
#print axioms PvsNP.PPZ.allFail_prob_le
#print axioms PvsNP.PPZ.ppz_sat_of_width_one
#print axioms PvsNP.GGM.card_run_mul_pow
#print axioms PvsNP.GGM.exists_level_gap
#print axioms PvsNP.GGM.levelGap_eq_gapG
#print axioms PvsNP.GGM.exists_single_test
#print axioms PvsNP.GGM.full_table_reduction
#print axioms PvsNP.GGM.levelGap_mul_pow
#print axioms PvsNP.GGM.ggm_reduction
#print axioms PvsNP.GGM.gapF_le_of_single_tests_le
#print axioms PvsNP.GGM.gapF_diag_eqTree
#print axioms PvsNP.GGM.diag_example
#print axioms PvsNP.GGM.gapOne_imageTest
#print axioms PvsNP.Fork.monotone_kw
#print axioms PvsNP.Fork.ofFormula_solves
#print axioms PvsNP.Fork.exists_fork
#print axioms PvsNP.Fork.exists_fork_prot_of_formula
#print axioms PvsNP.Fork.fork_cost_ge_log
#print axioms PvsNP.Fork.amplify
#print axioms PvsNP.Fork.fork_lower_bound
#print axioms PvsNP.Fork.fork_lower_bound_sq
#print axioms PvsNP.Fork.stconn_depth_lower_bound
#print axioms PvsNP.Fork.stconn_depth_log_sq
#print axioms PvsNP.Fork.stconn_depth_bounds
#print axioms PvsNP.Pebbling.pebbles_iff
#print axioms PvsNP.Pebbling.peb_le_card
#print axioms PvsNP.Pebbling.peb_le_of_indeg
#print axioms PvsNP.Pebbling.lt_peb_of_branching
#print axioms PvsNP.Pebbling.peb_pyramid
#print axioms PvsNP.Pebbling.peb_pyramid_sq
#print axioms PvsNP.Pebbling.peb_tree
#print axioms PvsNP.Pebbling.pebbles_iff_exists_isEvaluation
#print axioms PvsNP.Pebbling.IsEvaluation.correct
