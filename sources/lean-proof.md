# Where the Lean proof differs from the written proof

The Lean library proves all 18 compared statements. This table records the theorem
that proves or replaces each step of the written proof. The hypotheses on the
branch table and the notation are those of `target.md`. The passage construction
in Lemmas 12–21 uses positive drift and integer word length k ≥ 1.
Names beginning with `Table` are in the namespace
`EquivalenceAbsoluteContinuityDigitErasureBrownian`.

## Lemma table

| Written proof | Library theorem | What it proves |
|---|---|---|
| §0, the map | `Table.T_spec` (`Elementary`) | `T(n)` is the exact quotient and is positive for `n ≥ 1`. |
| §0, `p` a unit | `Table.isUnit_natCast_p` (`Elementary`) | `p` is a unit of `ℤ_q`. |
| §0, digits | `Table.fromDigits_tendsto` (`Elementary`) | digit expansions converge in `ℤ_q`. |
| §0, constants | `Table.mu_pos`, `Table.sigma_pos` (`Elementary`) | `μ > 0`, `σ > 0`. |
| §0, `v ≠ 0` | `Table.drift_ne_zero` (`Elementary`) | `p^p ≠ q^{Σ d_j}`, hence `v ≠ 0`. |
| Lemma 1(a) | `Table.itinerary_congr`, `Table.dvd_of_itinerary_eq`, `Table.card_itinerary_Ico` (`Coding`) | the itinerary of length `n` of a positive integer is determined by, and determines, its class mod `p^n`; each block of `p^n` consecutive positive integers has one integer of each itinerary. |
| Lemma 1(a), shell law | `Table.shell_itinerary`, `Table.tvSup_shell_itinerary` (`Coding`) | for `X ≥ 2` each itinerary has probability within `2/X` of `p^{-n}`; the total variation to the uniform law is at most `2p^n/X`. |
| Lemma 1(b) | `Table.abs_log_T_sub_le` (`LogIncrement`) | some `C` has `|log T(x) − log x + log p − d_j log q| ≤ C/x` for all `x ≥ 1`, `x ≡ j (mod p)` (the left side is `Table.logIncrementError x`). |
| Lemma 2(a) | `Table.letters_sum_ge_le`, `Table.letters_sum_le_le`, `Table.letters_expSum_dev_le` (`Hoeffding`) | Hoeffding's inequality for sums of a bounded function of the letters, and `P(|S_n − μn| ≥ r) ≤ 2 exp(−2r²/(n d*²))`. |
| Lemma 2(a), windows | `Table.windowZ_law`, `Table.Yvec_center`, `Table.Yvec_mgf` (`WordConcentration`), `Table.Yvec_indep_sum`, `Table.Yvec_sum_coordinate_tail` (`WordSeparated`), `Table.Yvec_sum_tail` (`WordVector`) | Under `lettersZ` the Euclidean norm of the sum of `n` consecutive vectors, from any integer index, exceeds or equals `r ≥ 0` with probability at most `C exp(−c r²/n)` for `n ≥ 1`. For each fixed `k ≥ 1`, split starts modulo `k`, apply Hoeffding to centered functions of disjoint windows and sum over coordinates. |
| Lemma 2(b) | `choose_le_two_pow_div_sqrt` (`LocalBound`), `Table.choose_displacement_left`, `Table.choose_displacement`, `Table.fairBin_adjacent_nat`, `Table.fairBin_adjacent` (`Binomial`) | `C(m, j) ≤ 2^m / sqrt(m + 1)`. Summing a monotone part of a Pascal row bounds the displacement times the binomial coefficient. Applying this to row `m+1` gives an adjacent fair mass difference at most `2/(m+1)` in absolute value for every integer index, including the support boundaries. |
| Lemma 2(c) | `Table.letters_expSum_eq_le` (`LocalBound`) | some `C` has `P(S_n = s) ≤ C / sqrt n` for all `n ≥ 1` and `s`. The proof counts words: it collapses the letter `b` to `a` and bounds the words with few letters in `{a, b}` by a generating-function estimate. |
| Lemma 2(d) | replaced by `Table.expSum_div_tendsto_ae`, `Table.expSum_tendsto_ae`, `Table.offset_tendsto_ae` (`Elementary`) | the strong law of large numbers gives `S_n/n → μ` almost surely instead of Hoeffding's inequality; hence `S_n → ∞` and `B_n → B_∞` almost surely. |
| Lemma 3(i) | `Table.marks_swapAt_eq` (`Guarded`) | swapping the two middle letters of a guarded block changes no mark, the reversed prefix included when `⌊δm⌋ ≤ t`. |
| Lemma 3(ii) | `Table.offset_sub_of_guarded`, `Table.guardConst_ne_zero` (`Guarded`) | the swap changes `B_n` by `C q^{S_t} p^{-(t+h)}` with `C ≠ 0`. |
| Lemma 4(a), (d), replaced | `Table.badPair_iff_exists_badN`, `Table.badN_unique`, `Table.pow_dvd_iff_le_topH`, `Table.dvd_iff_corner_le`, `Table.badN_section` (`GoodStarts`) | Use the strict multiplicative inequality and the horizontal section at the top of a nonzero witness, avoiding logarithmic coordinates. |
| Lemma 4(b) | `Table.pow_lt_of_badPair` (`Guarded`) | `p^{H-s} < ε q^{λ-i}` for a bad pair, with explicit witness `z`. |
| Lemma 4(c) | `Table.eq_of_badPair_near` (`Guarded`) | two bad pairs within distance `K` have `z = p^{s'-s} z'`, so the same `N`. |
| Lemma 5, inspection | `card_many_blocks_le`, `Table.inspect_corner`, `Table.isBig_sep`, `Table.trial_count`, `Table.trial_fail_le` (`GoodStarts`) | Count separated blocks and bound failed inspections using the local mass estimate and deviation bounds. |
| Lemma 5, loss | `Table.trial_window_le` (`TrialWindow`), `Table.inspection_scales`, `Table.inspection_loss`, `Table.inspection_margin` (`TrialLoss`), `Table.deep_estimate` (`Inspection`) | Control the loss for a fresh continuation from a deep bad point with room to inspect it. |
| Lemma 5, iteration, replaced | `Table.find_deep`, `Table.first_trial_le` (`TrialSearch`), `Table.window_space`, `Table.window_slack`, `Table.depth_bound` (`WindowSpace`), `Table.window_step` (`WindowStep`), `Table.repeat_windows` (`Repetition`), `Table.manyGoodStarts` (`ManyStarts`) | The fixed windows below give `ManyGoodStarts` under admissibility and positive drift. |
| Lemma 6, conditional bound | `Table.norm_integral_marks_char_le` (`Swap`) | for letters `a ≠ b`, `λ ≤ ℓ` with `C ξ = c q^{ℓ-λ}` (`C = Table.guardConst a b k`), `ε > 0` and `|f| ≤ 1`: `|E[f(M⁰_{n,k}) e(ξ B_n/q^ℓ)]| ≤ E[cos(πε)^Z]`, `Z` the number of available good grid blocks with `S_t < λ` (`Table.availGoodCount`). |
| Lemma 6, martingale step | `Table.letters_skip_le_exp` (`Skip`) | for marked starts depending only on the letters before their block: the probability that at least `m₀` marked starts occur before `N` while at most `π₀ m₀/2` of the first `m₀` lie in `Av` is at most `exp(-π₀(1/2 - e^{-1}) m₀)`, `π₀ = Table.hitWeight Av`. |
| Lemma 6, assembly | `exists_char_setup`, `Table.markedCharacterBound_of_manyGoodStarts` (`Lemma6`) | Reduce the conductor after multiplication by the guard constant and deduce the marked character bound from the start count. |
| Lemma 7, cells | `Table.markedTV_le_sum_cells`, `Table.markedLaw_cell_eq`, `Table.refreshedLaw_cell_eq` (`Cells`) | for `L ≥ m` and `L ≥ n d*`, `Table.markedTV` is at most the sum over the marks and the classes mod `q^L` of the differences of the two cell masses, and these masses are finite sums over the words of length `n`. |
| Lemma 7, Fourier step | `digitDefect_le_sqrt`, `sum_norm_sq_charSum_le`, `Table.eq_of_realP_eq`, `Table.marks_joinSeq` (`DigitSplit`), `Table.oneDigitTV_le_split` (`DigitEstimate`) | Bound the one-digit ℓ¹ discrepancy by splitting words, using finite Fourier sums and decoding the prefix with its exponent. |
| Lemma 7, middle range, replaced | `Table.character_indicator`, `Table.prefix_bound` (`PrefixBound`), `Table.marks_card_bound`, `Table.numerator_bound`, `Table.fibre_card_bound` (`Numerator`), `Table.split_bad_mass` (`SplitMass`), `Table.split_scale`, `Table.cut_margin` (`SplitScale`), `Table.middleRangeBound_of_markedCharacterBound` (`MiddleRange`) | Use the cut and truncation below to obtain `MiddleRangeBound` from `MarkedCharacterBound` for positive drift and `k ≥ 1`. |
| Lemma 7, remaining lengths | `Table.oneDigitTV_le_two_mul`, `Table.oneDigitTV_add_le`, `Table.oneDigitBound_of_middleRangeBound` (`OneDigitRange`) | Extend the middle estimate to `OneDigitBound`. |
| Lemma 7, telescoping and prefix | `sum_digitDisc_le_of_factor`, `Table.digitDisc_marks_le_prefix_avg`, `Table.erasure_at_fraction`, `Table.uniform_erasure_of_oneDigitBound` (`ErasureSteps`) | Coarsen the suffix marks, average over revealed prefixes, and sum shifted one-digit bounds. |
| §7, (i) ⇔ (ii), (i) ⇔ (iii) | `Table.drift_pos_iff_absolutelyContinuous`, `Table.drift_pos_iff_uniform_erasure` (`Erasure`) | Both equivalences for every admissible table. |
| Lemma 8(a) | `Table.offsetLaw_absolutelyContinuous_of_tv` (`AbsCont`) | if `TV(Law(U_n), Law(E_m U_n)) ≤ ε_m` for all `n, m ≥ 1` with `ε_m → 0`, then `Law(B_∞) ≪ Haar`; proved by a different route, see below. |
| §7, (iii) ⇒ (ii) | `Table.absolutelyContinuous_of_uniform_erasure` (`AbsCont`) | (iii) implies `Law(B_∞) ≪ Haar`; it uses (iii) only for `k = 1` and `A = 1`, through `Table.tvSup_snd_le_markedTV` (the total variation of the second coordinates is at most `Table.markedTV`). |
| Lemma 8(b) | `Table.offsetLaw_mutuallySingular_of_drift_neg` (`Singular`) | singularity of the law of `B_∞` for `v < 0`. |
| §7, (ii) ⇒ (i) | `Table.drift_pos_of_absolutelyContinuous` (`Singular`) | from Lemma 8(b) and `v ≠ 0`. |
| §7, (iii) ⇒ (i) | `Table.drift_pos_of_uniform_erasure` (`ErasureConverse`) | direct proof, see below. |
| §4, long-run covariance, replaced | `Table.circle_restrict`, `Table.circle_lags` (`CircleLaw`), `Table.circle_pair` (`CirclePair`), `Table.gamma_circle`, `Table.gamma_posSemidef`, `Table.sigma_posSemidef` (`CircleCov`) | For k ≥ 1 use all 2k+1 origins on a circle of that length to express Γ as a positive multiple of a second moment matrix. Congruence by D gives positive semidefiniteness of Σ. |
| Lemma 9, block replacement and covariance, replaced | `Table.phase_expand` (`PhaseExpand`), `Table.runPhase_step` (`PhaseTail`), `Table.runPhase_estimate` (`PhaseEstimate`), `Table.score_split` (`ScoreSplit`), `Table.lagMoment_sum` (`ScoreMoment`), `Table.wordScore_correction` (`ScoreVariance`), `Table.score_phase` (`ScorePhase`), `Table.projected_charFun` (`ProjectedEstimate`) | Use a local characteristic function recurrence for all n overlapping scores with k ≥ 1. For any fixed real diagonal scaling the error for the normalized sum against its Gaussian target is at most C(1+‖x‖)³/√n at every frequency x and n ≥ 1. |
| Lemma 9, smoothing, replaced | `Table.smoothKernel_compare` (`SmoothCompare`), `Table.smooth_ball` (`SmoothAverage`), `Table.smooth_compact` (`SmoothCompact`), `Table.smooth_truncate` (`SmoothTruncate`), `Table.smooth_rate`, `Table.smooth_upper` (`SmoothRate`) | For a fixed Gaussian target on a finite dimensional real inner product space, transfer the characteristic function estimate above to a power bound on [0,1]-valued 1-Lipschitz tests. |
| Lemma 9, scale and end windows | `Table.smooth_scale` (`SmoothScale`), `Table.middle_scaled` (`MiddleBoundary`), `Table.middle_integral` (`MiddleIntegral`), `Table.middle_adjust` (`MiddleAdjust`), `Table.middle_gaussian` (`MiddleGaussian`) | For k ≥ 1, v > 0, Δ ≥ 1, Δ/(4v) ≤ n ≤ Δ/v and Δ/v − n ≤ 4Δ^(201/202), bound the middle mean minus the Gaussian mean by CΔ^(−c) uniformly for the same tests at any fixed label. |
| Lemma 10 | replaced for the passage factorization | The renewal and retained-word arguments below bypass the individual mixed slices. The mixed slice estimate itself is unproved. |
| Lemma 11, lower bound | `Table.log_form_ne` (`LogForm`), `Matveev.bakerWustholz` (`Matveev/BakerWustholz`), `Table.log_form_bound` (`TwoLogs`), `Table.log_form_uniform`, `Table.phase_separation` (`PhaseGap`) | For an admissible table, coprimality gives nonvanishing. Specialize the imported logarithm estimate over ℚ. For each d ≥ 0 and h ≥ 1 integral, the distance of t(log p − d log q)/(h log q) from any integer is at least c t^(−K) for positive integers t and some K,c > 0. |
| Lemma 11, approximation | `Table.phase_approximation` (`DirichletPhase`), `Real.exists_rat_abs_sub_le_and_den_le` | For the phase just described and each integral H ≥ 1 there is a reduced rational with denominator b in [cH^e,H] and error at most 1/(bH), for some c,e > 0 independent of H. |
| Lemma 11, grid and perturbation, replaced | `Table.rational_grid`, `Table.sawExp_forward` (`RationalGrid`), `Table.sawExp_rational`, `Table.sawExp_bound` (`GridSum`), `Table.sawExp_compare`, `Table.sawExp_block` (`PhaseBlock`), `Table.shellPhase_sum`, `Table.shellPhase_split` (`ShellPhase`) | At spacing A ≥ log 2 express the shell periodization as a difference of translated exponential functions of the fractional part. Compare with two translated grids by one-sided bounds, then use geometric sums. |
| Lemma 11, remainder and rate | `Table.rotation_blocks` (`RotationBlocks`), `Table.shell_phase_run` (`PhaseRun`), `Table.rotation_rate`, `Table.phase_average` (`PhaseAverage`) | For admissible tables, d ≥ 0 and h ≥ 1 integral, A = h log q, ω = (log p − d log q)/A, the average of the periodized weight at iω + x for 0 ≤ i < M differs from 1/A by at most C M^(−a) for some C,a > 0 independent of real x and integral M ≥ 1. |
| Lemma 12, simultaneous prefixes | `Table.shell_prefix_transfer`, `Table.shell_prefix_tail` (`LocalPrefix`), `Table.prefixVec_exponent`, `Table.prefixVec_word`, `Table.Vk_le_of_prefix` (`LocalCounts`) | Transfer the entire union of prefix exceptions by coding through length `n+k`. Discard the incomplete windows before estimating the stopped vector. |
| Lemma 12, crossing argument, replaced | `Table.large_step_lower`, `Table.local_log_band`, `Table.local_crossing` (`LocalCrossing`), `Table.local_passage_of_prefix` (`LocalPassage`) | Work through the earlier of crossing and the coding horizon. A contradiction at the horizon forces passage. Compare the drift at passage and one step earlier to bound the clock. |
| Lemma 12, probability | `Table.local_source_scale`, `Table.local_prefix_rate` (`LocalScale`), `Table.simultaneous_local_passage` (`LocalPassage`) | For admissible tables with positive drift and fixed `k ≥ 1`, choose `κ,K > 0`. For each `A > 0` and sufficiently large `Δ ≤ κR` the failure probability on the shell at `exp R` is at most `C_A Δ^(-A)`. At every intermediate barrier `z` the landing is in `[z/(2p),z]` and the clock and vector errors are bounded by `√Δ log Δ` and `K√Δ log Δ` respectively. |
| §0 and Lemma 13, integer inversion | `Table.inverseNumerator_succ`, `Table.inverse_integral`, `Table.inverse_step_int`, `Table.inverse_step`, `Table.inverse_orbit`, `Table.inverse_prefix` (`Inverse`) | Use `p^i y − P_i` over `q^S_i` for the inverse. The terminal congruence gives divisibility, and integrality propagates to shorter prefixes. For positive integer sources the equation is equivalent to the endpoint and reversed itinerary. |
| Lemma 13, exact masses | `Table.inverse_passage` (`Inverse`), `Table.inverseCell_iff`, `Table.reverseCode_injective_at_hit`, `Table.inverse_cell_mass` (`InverseCell`) | For `0 < X` and `Y < X` each triple of time, landing and reversed word has mass given by its exact inverse indicator divided by the shell size, with real division by zero interpreted as zero. The lower source boundary enforces positivity. |
| Lemma 13, replacing the inequalities | `Table.realP_envelope`, `Table.affine_band_card`, `Table.inverseBands_card`, `Table.idealCell_off_bands` (`InverseBand`) | An exponential envelope bounds every real numerator. With envelope `M ≥ 0` through time `n` the change is confined to at most `(n+2)(2M+1)` heights per word in any finite set. |
| Lemma 13, weighted sum, replaced | `Table.inverse_normalization`, `Table.inverse_word_error`, `Table.inverse_sum_error` (`InverseSum`), `Table.inverse_exponential` (`InverseError`), `Table.idealCell_weight`, `Table.inverse_passage_formula` (`InverseWeight`) | Sum the joint masses against arbitrary tests of modulus at most one on the triples. For `X = exp R ≥ 2`, `Y < X`, any finite time set in `[0,cR]` and any finite set of positive integer landings at most `Y`, the logarithmically weighted inverse sum differs by at most `7 exp(−R/2)`. Here `c > 0` depends on the table. |
| Lemma 14, (5.3) | `Table.residue_count`, `Table.periodic_sum_le`, `Table.periodic_average_le` (`Periodic`), `Table.residueDensity_total`, `Table.residueDensity_band` (`ResidueBand`) | Count occurrences of a residue in the band. For a nonnegative periodic function of positive integral period at most the upper height, the weighted sum over any finite subset of the band is at most `4p` times its period average. |
| Lemma 14, exceptional words | `Table.word_test_band` (`ResidueBand`), `Table.band_change` (`BandChange`), `Table.late_violation_bound`, `Table.scarce_digits` (`TerminalTails`) | Bound the cost of a change on a word event by summing over the band first. Positive drift controls late crossing violations. The lower tail for the exponent sum controls failure to reach digit depth `m` by `b` when `μ b ≥ 2m` and `b > 0`. |
| Lemma 14, R1 | `Table.bandForm_inverse`, `Table.shorten_tests` (`ShortenTests`), `Table.frontTest_factor` (`FrontTest`) | Shorten the crossing tests to the retained prefix. These tests and the shell weight then factor through the marks for each height. |
| Lemma 14, R2 | `Table.sum_cells_le_markedTV` (`CellVariation`), `Table.abs_test_change` (`ResidueDensity`), `Table.grid_variation` (`GridVariation`), `Table.weighted_erasure` (`WeightedErasure`), `Table.refresh_density` (`StopDensity`) | Compare the two laws on disjoint cells at a common digit depth covering both the exponent and the retained digits. The factor two for signed tests is included. Summing over heights costs at most `16p` times the joint event TV for tests bounded by two when the grid period fits below the upper height. |
| Lemma 14, R3 and sum | `Table.stop_density` (`StopDensity`), `Table.terminal_replacement`, `Table.terminal_rate`, `Table.terminal_scale`, `Table.sum_terminal_rate`, `Table.short_terminal_data` (`ShortTerminal`) | Stop the offset at `b = ⌈2m/μ⌉`. For an admissible table with positive drift, `k ≥ 1`, `δ > 0` and `2δ dstar ≤ 1`, the combined error summed over any subset of the positive time window and any finite subset of the landing band is `O_A(Δ^(−A))` for every `A > 0` in the stated scale range, uniformly for tests of time, height and marks bounded by one. |
| Lemma 15, restricting the entrance marginal | `Table.passage_sum`, `Table.passage_truncation` (`PassageWindow`), `Table.terminal_marginal_bound` (`TerminalMarginal`) | For an admissible table with positive drift and the prefix fraction of Lemma 14, combine Lemmas 12–14 for arbitrary events of heights. The error is smaller than every fixed inverse power of the large log drop Δ for Δ ≤ κR with κ sufficiently small, uniformly for Δ^(1/10)/2 ≤ m ≤ 2Δ^(3/10). |
| Lemma 15, prefix sum and common entrance weights | `Table.front_join`, `Table.bandForm_split` (`ShellSlice`), `Table.prefix_total` (`PrefixTotal`), `Table.height_shift`, `Table.marginal_weight_error` (`RenewalWeights`), `Table.common_weights_of_renewal` (`RenewalComparison`) | For an admissible table with positive drift, `ShellRenewal` implies `CommonWeights`. Split off the first ⌈2m/μ⌉ letters and bound the total prefix weight by 4p once q^m ≤ Y. |
| Lemma 15, scalar estimate (5.4), replaced, shift bound | `Table.defect_energy` (`WalkEnergy`), `Table.walk_shift` (`WalkShift`), `Table.walkWindow_defect` (`WalkSlice`), `Table.walkSlice_bound` (`WalkBound`), `Table.window_shift` (`WalkRate`) | For bounded cell tests supported in [0, log q), the first and last slices control the defect of the sum over a time window. Apply an approximate maximum principle to bound its changes under individual steps. |
| Lemma 15, scalar estimate, replaced, interpolation | `Table.walk_period` (`WalkLattice`), `Table.period_choice` (`WalkPeriod`), `Table.small_period` (`WalkSmall`), `Table.mesh_linear`, `Table.mesh_interpolate` (`WalkLinear`), `Table.interpolate_window` (`WalkStep`) | Form a small positive approximate period from two branch steps. The resulting bound on second differences gives local linear approximation of the cumulative occupation function. |
| Lemma 15, scalar estimate, replaced, normalization | `Table.window_flux`, `Table.flux_normalize` (`WalkFlux`), `Table.cell_integral`, `Table.window_integral`, `Table.window_shell_bound` (`WalkIntegral`), `Table.walk_limit` (`WalkLimit`) | With positive drift and sufficiently separated endpoint probabilities as in `walk_limit`, sum over shifts to normalize the slope, then integrate cell tests for the exponential shell weight. |
| Lemma 15, scalar estimate, replaced, uniformity | `Table.walkSlice_endpoints` (`WalkEndpoints`), `Table.walk_scale`, `Table.window_tail` (`WalkScale`), `Table.walk_band` (`WalkBand`), `Table.walk_center` (`WalkCenter`), `Table.shell_renewal` (`WalkRenewal`) | For admissible tables with positive drift this proves `ShellRenewal` uniformly over the prefixes, shifts and depths in its statement. |
| Lemma 15, retaining the middle letters, alternative argument | `Table.retained_renewal`, `Table.retention_room` (`WalkRenewal`), `Table.retained_scale` (`RetainScale`), `Table.exponent_average`, `Table.retain_displacement` (`RetainBound`), `Table.middle_renewal` (`RetainRenewal`) | For an admissible table with positive drift the renewal error has a power saving in mean absolute value over the middle word, uniformly over short prefixes of length ⌈2m/μ⌉ with m ≤ 2Δ^(3/10) and shifts in [0, log(2p)]. |
| Lemma 15, factorization for middle-word tests | `Table.retain_join`, `Table.bandForm_retain` (`RetainSplit`), `Table.middleBand_eq`, `Table.middleBand_error` (`RetainWeight`), `Table.middle_comparison` (`RetainComparison`) | Under the same conditions, for 0 < δ ≤ 2/μ and Δ ≤ κR with sufficiently small κ > 0, the shortened inverse sum factors up to a power saving for arbitrary tests of the middle word and landing height bounded by one in absolute value. |
| Lemma 15, deletion of the ends, replaced | `Table.reversedWindow_law` (`RetainReverse`), `Table.atypical_bound` (`RetainTypical`), `Table.middle_counts` (`RetainCounts`), `Table.middle_mark_error` (`RetainVector`), `Table.atypical_rate` (`RetainRate`) | For an admissible table with positive drift and k ≥ 1, control both deleted segments by concentration. On the shell support with shift in [0, log(2p)], the error before normalization is O(r) for segments satisfying `TypicalWord` at radius r ≥ 1. |
| Lemma 15, sum over times, replaced | `Table.band_perturb` (`RetainBand`), `Table.test_slice` (`RetainTest`), `Table.replace_marks` (`RetainSum`) | For bounded tests of norm at most one and Lipschitz constant at most one in the vector, the error in the shortened sum is O(Δ^(−1/1000)) on the scales of Lemma 14 with 2δd* ≤ 1 and δ > 0. |
| Lemma 15, transfer to the shell | `Table.reverse_fullMark`, `Table.marked_passage_sum` (`RetainPassage`), `Table.marked_truncation` (`RetainTruncate`), `Table.marked_band_bound` (`RetainInverse`), `Table.passage_product` (`RetainProduct`), `Table.passage_factorization` (`RetainFactor`) | For admissible tables with positive drift, k ≥ 1 and large Δ ≤ κR, approximate the joint normalized marks and landing by an independent middle word and the actual landing in these tests, with error O(Δ^(−c)) for some κ,c > 0. |
| Lemma 15, joint Gaussian marks | `Table.passage_gaussian` (`GaussianPassage`) | Under the conditions of the preceding row and for tests with values in [0,1], bound the shell expectation minus the expectation with an independent Gaussian of covariance Σ and the actual landing law by CΔ^(−c). |
| Lemma 16(a), comparison | `Table.common_depth`, `Table.compare_common_weights` (`CommonWeights`), `Table.local_comparison_of_common_weights` (`CommonComparison`) | Given `CommonWeights`, use a common integer depth for drops d ≤ D ≤ d³ with d large and both drops sufficiently small relative to the corresponding source logarithms. This yields the nearby-source comparison used for Lemma 17. |
| Lemma 16(b), Strassen step, replaced | `Table.plan_separate`, `Table.plan_dual` (`TransportSeparation`, `TransportDual`), `Table.convex_planSet`, `Table.graph_plan` (`TransportMix`, `TransportGraph`), `Table.finite_transport` (`Transport`) | For a finite nonempty discrete source, partition the target by which source points fail the coupling constraint. Separate the convex hull of assignments of these cells from the prescribed marginal and cost ray. Lift the resulting convex combination to the full target space. |
| Lemma 16(b), labelled distance | `Table.tent_lip`, `Table.tent_transport`, `Table.labelled_transport`, `Table.shell_finite_law`, `Table.shell_transport` (`TransportTent`, `TransportBound`, `TransportMetric`, `TransportShell`, `TransportLanding`) | At 0 < r ≤ 1 an upper comparison with error r² for [0,1]-valued tests that are 1-Lipschitz for each label gives a coupling with labels equal and distance ≤ r except for probability ≤ r. With shell source X ≥ 1, add the probability of nonpassage if the event also requires finite passage. |
| Lemma 16(b), joint coupling at one barrier | `Table.integral_unit_tv`, `Table.labelled_integral` (`GaussianTest`), `Table.passage_transport` (`GaussianTransport`), `Table.pair_transport` (`GaussianPair`) | For admissible tables with v > 0, k ≥ 1 and the gap conditions in the comparison row, couple the larger shell to the smaller shell and an independent Gaussian. Require equal landings and distance ≤ d^(−a) between the normalized larger-shell vector and the Gaussian except for probability ≤ d^(−a), for some a > 0. The label comparison allows a simultaneous miss. Lemma 12 bounds misses separately. |
| Lemma 17, composition and limits | `Table.hit_comp`, `Table.entrance_event_tendsto`, `Table.entrance_unique`, `Table.entrance_projective` (`Entrance`) | Composition includes nonpassage. Given `IsEntranceLimit`, take limits on events at fixed barriers to prove uniqueness for `y ≥ 1` and projectivity. |
| Lemma 17, geometric sum | `Table.log_chain`, `Table.entrance_comparison` (`EntranceChain`) | Under `LocalEntranceComparison`, pull back each event and sum the logarithmic errors through a final step of possibly smaller length. |
| Lemma 17, existence | `Table.shell_hit_support`, `Table.height_limit` (`EntranceFinite`), `Table.entrance_pointwise`, `Table.entrance_of_comparison` (`EntranceLimit`) | For an admissible table satisfying `LocalEntranceComparison`, the singleton masses are Cauchy. Sum their limits on the finite support to construct a family satisfying `IsEntranceLimit`. `Table.entrance_of_renewal` (`RenewalComparison`) supplies the comparison for admissible tables with positive drift given `ShellRenewal`. |
| Lemma 18, frequency of bad records | `Table.bad_record_deviation`, `Table.shell_sum_upper` (`RecordDeviation`), `Table.record_errors`, `Table.bad_records_rare` (`RecordFrequency`) | For positive drift and suitable `a,b,d > 0` with `b < 1`, at most a fraction `3 Z^(-d)` of a sufficiently large shell fails to reach `x^(1-b)` within `a log x` steps. |
| Lemma 18, record chain | `Table.late_iff`, `Table.find_bad_record` (`RecordChain`) | At `y ≥ 1` a miss by `(a/b) log x` forces a bad record above `y` within that time. Strong induction charges each descent to the change in the logarithm. |
| Lemma 18, counting | `Table.log_band` (`RecordDeviation`), `Table.log_interval_card`, `Table.record_band_prob` (`RecordBand`), `Table.record_event_prob`, `Table.record_shell_prob` (`RecordSum`) | Count sources for a fixed record, time and exponent by bounding the distance between the extreme log sources. Sum over exponents and times and then over a dyadic shell of bad records. |
| Lemma 18, (6.2) | `Table.record_dyadic` (`RecordTail`), `Table.rough_deadline` (`RoughDeadline`) | Replaced by a bound `K R³ y^(-d)` on the probability of missing time `A R` at source `exp R` for `R ≥ 2` and all sufficiently large barriers when `v > 0`. Small barriers are handled in the final step. |
| Lemma 18, changing sources | `Table.transfer_miss` (`DeadlineTransfer`), `Table.deadline_step` (`DeadlineStep`) | Replaced the local coupling by comparison of remaining-time events at a common entrance, using `IsEntranceLimit`. The rough deadline at the intermediate height pays for the time to get there. |
| Lemma 18, iteration | `Table.halve_scales`, `Table.base_miss` (`DeadlineScales`), `Table.eventual_deadline`, `Table.deadline_of_entrance` (`Deadline`) | For an admissible table with positive drift and a family satisfying `IsEntranceLimit`, halve the log source size until the record bound suffices. Enlarge the constant for bounded barriers. This gives `Deadline` for that family. |
| Lemma 18, last limit | `Table.deadline_of_shell` (`Entrance`) | Given `IsEntranceLimit` and the shell deadline bound, pass to the fixed-barrier limit for the cemetery event. |
| Lemmas 17–18, conclusions | `Table.entrance_limit`, `Table.deadline` (`EntranceResults`) | For admissible tables with positive drift, put the estimates together to prove (b) and (c). |
| Lemma 19, existence of scalar Brownian motion, replaced | `MeasureTheory.isProjectiveLimit_projectiveLimit` (`KolmogorovExtension4.KolmogorovExtension`), `ProbabilityTheory.isBrownianReal_brownian` (`BrownianMotion.Gaussian.BrownianMotion`), `Table.standard_brownian_exists` (`BrownExistence`) | Construct the projective limit of Mathlib's Gaussian family and apply Kolmogorov–Chentsov to the coordinate process. This gives a real Brownian motion on the positive half-line including zero. The segment construction below uses this existence result. |
| Lemma 19, interpolation, replaced | `Table.motion_line` (`MotionLine`), `Table.motion_columns`, `Table.motion_exists` (`MotionColumns`), `Table.motion_endpoint` (`MotionEndpoint`), `Table.MotionData.join` (`MotionJoin`) | For positive semidefinite covariance, sample a vector motion, use its standardized endpoint at positive time as the Gaussian in transport, and concatenate independent segments. No extension from arbitrarily prescribed increments is needed. |
| Lemma 19, maximal estimate, replaced | `Table.motion_rotation` (`MotionRotation`), `Table.motion_fernique` (`MotionFernique`), `Table.motion_tail` (`MotionTail`) | For fixed positive semidefinite covariance and sufficiently large L, on any interval [0,l] of positive length the probability of exceeding √l log L in norm is at most 1/L for a motion satisfying the stated `MotionData` conditions. |
| Lemma 20, matching, replaced | `Table.independent_join`, `Table.independent_pull` (`MotionIndependent`), `Table.prepend_law` (`BlockStep`) | Pull back the law of the smaller shell, its coupled path, landing and an extra independent segment. The landing stays independent of the concatenated motion. |
| Lemma 20, error at a cut, replaced | `Table.running_error`, `Table.running_split`, `Table.splice_vector` (`BlockCounts`), `Table.matched_tail` (`BlockLaw`), `Table.block_rescale`, `Table.prepend_good` (`BlockSplice`) | Splice at a common hit. Use a running count to bound the effect of windows at the cut. Compare the unfinished block directly and allow for the difference between segment duration and source gap. |
| Lemma 21(a), terminal comparison, replaced | `Table.terminal_size`, `Table.terminal_transport` (`BlockTerminal`), `Table.terminal_law` (`BlockBase`), `Table.terminal_uniform` (`BlockCutoff`) | Apply the entrance estimate with ε = 1/2 and the deadline at y = L^B on the last interval, adjoining independent motion there. |
| Lemmas 20 and 21(a), iteration, replaced | `Table.prepend_uniform` (`BlockUniform`), `Table.block_iterate` (`BlockIteration`), `Table.block_scales` (`BlockScales`), `Table.block_rates` (`BlockRates`), `Table.full_law` (`BlockFull`) | For B > 0 and each family satisfying (b), construct the full coupling directly on [0,L] for all sufficiently large L. This replaces the intermediate independent source assertion of Lemma 20. |
| Lemma 21(a), conclusion | `Table.MotionData.unit` (`MotionScale`), `Table.joint_of_blocks` (`BlockUnit`), `Table.joint_coupling` (`Classification`) | Rescale the time and vector, preserving independence and the path estimate. |
| Lemma 21(b), remaining time | `Table.time_split`, `Table.slow_subset` (`PathTimes`), `Table.slow_tendsto` (`PathTail`) | Replaced. Given the entrance and deadline bounds, for fixed y ≥ 1 the mass under ν_z of integer landings with finite remaining time to y greater than z² tends to zero as z → ∞. |
| Lemma 21(b), path change | `Table.path_floor` (`PathVector`), `Table.path_scale`, `Table.path_distance` (`PathScale`) | Use the joint estimate at z = (log X)^(1/8). On finite passage to y ≤ z, avoiding the slow landings, the change in the clock and counts is negligible after scaling. |
| Lemma 21(b), law of the test | `Table.gaussian_restrict_eq` (`PathGaussian`), `Table.pathSample_law` (`PathSample`), `Table.decoded_law` (`PathDecode`), `Table.path_uniform`, `Table.path_compact` (`PathCompact`) | Compare scalar evaluations on a countable dense sequence and reconstruct the continuous paths. Use tightness of this common law to compare bounded continuous tests with nearby, possibly discontinuous, paths. |
| Lemma 21(b), conditioning | `Table.path_factor`, `Table.endpoint_mass` (`PathFactor`), `Table.integral_bad_set` (`PathIntegral`), `Table.path_comparison` (`PathCompare`), `Table.path_weighted_limit` (`PathLimit`), `Table.conditional_of_joint` (`PathConditional`) | Replaced by direct comparison of endpoint-weighted expectations and normalization by the probability of the endpoint. Requires (a) at B = 1/8. |
| Lemma 22(a), variance | `Table.iIndepFun_lettersZ` (`WordConcentration`), `Table.gamma_clock`, `Table.sigma_clock` (`ClockVariance`) | Nonzero lags contribute zero to the clock entry. For every k the scaled diagonal entry is (σ/v^(3/2))². |
| Lemma 22(a), projection | `Table.gaussian_sum_prod`, `Table.sum_prod_moment` (`BrownProduct`), `Table.gaussian_extraPath`, `Table.extraPath_moment` (`BrownTime`), `Table.brownian_longPath` (`BrownExtension`), `Table.brownian_unitClock` (`BrownClock`) | A coordinate with variance parameter b², divided by b > 0, gives a unit-interval standard motion X. Use an independent copy Y to extend X past time one by X(1) + t Y(1/t) − Y(1). This gives the full time domain in `IsBrownianReal`. |
| Lemma 22(a), centering | `Table.clock_center`, `Table.clock_slack` (`ClockCenter`), `Table.clock_projection`, `Table.clock_of_joint` (`ClockProjection`) | For an admissible table with positive drift and B > 0, `JointCoupling k B ν` implies the canonical clock coupling at B. For log X ≥ 1, the centering error is at most B log(log X)/v. Decrease the exponent to absorb it. |
| Lemma 22(a), uniqueness | `Table.clock_unique`, `Table.clock_coefficients_of_canonical` (`ClockUnique`) | Replaced the marginal convergence argument by a comparison of endpoint probabilities. Any two clock couplings at `B = 1` with positive fluctuation coefficients have the same coefficients. Apply the projection to (a) at k = 1 for existence. |
| Lemma 22(b) | `Table.not_clockCoupling_of_drift_neg` (`ClockConverse`) | if `v < 0`, `Table.ClockCoupling a b 1` fails for all `a, b > 0`; proved by a different route, see below. |
| §7, (iv) ⇒ (i) | `Table.drift_pos_of_clock_coupling` (`ClockConverse`) | if some `a, b > 0` have `Table.ClockCoupling a b B` for every `B > 0`, then `v > 0`; from Lemma 22(b) and `v ≠ 0`. |
| §7, assembly | `Table.drift_pos_iff_clock_coupling`, `Table.clock_coefficients`, `Table.conditional_path_limit`, `branchPowerClassification` (`Classification`) | Combine the implications, coefficients, entrance and deadline results, joint estimate and conditional limit for the full theorem. |

## Changes of route

### `S_n → ∞` (Lemma 2(d))

The written proof sums Hoeffding tail bounds. The library applies Mathlib's strong law of large
numbers to the i.i.d. exponents `d_{J_i}`, which gives `S_n/n → μ` almost surely. The same law is
used in Lemma 8(b) for `S_n ≥ κ n` eventually.

### (iii) ⇒ (i) without Lemma 8(a)

Suppose `v < 0` and take `log p / log q < κ < μ`. Fix `m` and let `n` be large, with
`M = ⌈κ n⌉ ≥ m`. Let `G` be the set of classes mod `q^M` of `B_n(w)` over the words `w` of length `n`
with `S_n(w) ≥ M`; it has at most `p^n` elements. If `S_n ≥ M`, then `U_n ≡ B_n (mod q^M)`, so
`P(U_n mod q^M ∈ G) ≥ P(S_n ≥ M) → 1` by the weak law of large numbers. For each fixed `u`, the
fresh digits put `E_m(u)` in a given class mod `q^M` with probability at most `q^{-(M-m)}`
(`digitsLaw_refresh_eq_le`), so `P(E_m(U_n) mod q^M ∈ G) ≤ p^n q^{m-M} ≤ q^m (p q^{-κ})^n → 0`.
The event depends only on the second coordinate, so the marked total variation is at least
`1/2` for large `n`. With `A = 1` and `m > 4C` this contradicts `markedTV ≤ C m^{-1}`. The
measurability of the maps behind the two laws is proved from the fact that a map into `ℤ_q` is
measurable when each level has measurable fibres (`measurable_qadic`).

### Lemma 8(a) without lower semicontinuity

The written proof passes through the weak lower semicontinuity of total variation. The library
takes an open set `O` of small Haar measure and exhausts it by the unions `O_L` of the classes
mod `q^L` contained in it. Since `U_n ≡ B_∞ (mod q^L)` once `S_n ≥ L`,
`Law(B_∞)(O_L) ≤ Law(U_n)(O_L) + P(S_n < L)` (`Table.offsetLaw_levelSet_le`); the hypothesis
gives `Law(U_n)(O_L) ≤ Law(E_m U_n)(O_L) + ε_m`, and the law of `E_m(U_n)` is at most `q^m`
times Haar measure on `O_L` (`Table.erasureSpace_refresh_le`). Letting `n → ∞`, then `L → ∞`,
gives `Law(B_∞)(O) ≤ q^m Haar(O) + ε_m`. A Haar-null set lies in open sets of arbitrarily small
Haar measure (outer regularity), so its `Law(B_∞)` mass is at most `ε_m` for every `m`, hence `0`.

### Lemma 21(b) at a slower moving floor

Write L = log X. Instead of using (a) at B = 1 and estimating the remaining
passage from that floor, take z = L^(1/8). For fixed y ≥ 1 and M ≥ y, compare
ν_z with the landing from a shell of scale exp(2z). For large z ≥ M the
comparison error tends to zero. The deadline at M costs at most K M^(−d)
in probability, and takes at most A log(2 exp(2z)) steps outside this event.
After reaching M there are only finitely many possible heights, so all
finite remaining times to y are bounded by a constant depending on M and y.
For sufficiently large z the two time bounds add to less than z². Let M
increase to prove the tail estimate. On the event of a specified integer
endpoint only finite times matter. The normalized change of the path then
costs at most (1 + p^k)(z² + z/v)/√L away from the exceptional landings.
Independence and projectivity give the limiting product for tests weighted
by the endpoint indicator. The fixed endpoint probability tends to a
positive limit in (d), which permits division.

### Lemma 22(a) by comparing Gaussian probabilities

With `X = exp L`, `Table.clock_sandwich` compares the scalar endpoint under the shell law
to Gaussian probabilities using the coupling at `B = 1`. The time is `t = 1` and the
endpoint uses `toNat`, which assigns zero on nonpassage. The coupling charges nonpassage
to its failure event. For real `v < u` and `ε > 0`, strict separation of the two Gaussian
probabilities gives `a′√L + b′v < a√L + bu + ε` for all sufficiently large `L`
(`Table.clock_order`). Here `v` denotes a Gaussian threshold. This forces `a′ ≤ a`.
With equal rates the same inequality gives `b′ ≤ b`. Exchanging the couplings proves
equality without needing a common probability space.

### Lemma 22(b) at one time

The written proof compares the clock with the drift over the whole path. The library looks only
at one small time `t₀ > 0`. Within the first `⌈2 a t₀ L⌉` steps, the orbit of a uniform `N` in
`[X, 2X)` reaches `X^{1-t₀}` only if the sum of the log increments along its itinerary exceeds
`t₀ L − 1` (Lemma 1(b)). That event has small probability by the coding lemma and Hoeffding's
inequality, since the increments have mean `v < 0`. Otherwise the coupling needs
`|W(t₀)| ≥ a t₀ √L / (4b)`, which has small probability by Chebyshev's inequality.

## Fixed windows in Lemma 5

Assume admissibility, positive drift, and the grid and smallness hypotheses of
`Table.window_step`. Let `P(x,T)` be the probability of fewer than `T log λ` good
grid points before index `⌊xλ⌋`. For each `x > 0` with `μhx < 1`, choose a larger
`y` still satisfying `μhy < 1`. For any `A > 0` and all sufficiently large `λ`,
uniformly for `q ∤ c` and real `T`, the estimate is

    P(y,T+κ) ≤ P(x,T) + B λ^(−a) P(x,T+κ) + W λ^(−A).

The positive gain `κ` and exponent `a` are independent of the window. Deviations
of the sums at the ends of the search interval contribute the last term. When
searching for a deep bad point, the first eligible index is determined by the
letters already read. Summing over disjoint prefixes lets the fresh continuation
estimate apply there. Iteration increases the required number of good points and
the decay order, while each new window stays below the exponent cutoff in mean.

## Prefix truncation in Lemma 7

For positive drift the cut is `b = ⌊ℓ log q / log p⌋`. The proof keeps the
terminal deviation small and imposes `S_i ≤ (μ + δ)i + K log ℓ` for `i < b`,
where `δ = v / log q` here denotes slope slack. Thus `(μ + δ) log q = log p`.
The logarithmic allowance gives a polynomial factor in the numerator bound.
The marked character estimate can absorb this factor because it holds at
arbitrarily high polynomial order. The prefix fraction in the final erasure
statement is a separate parameter.


## Deadline comparison in Lemma 18

For `v > 0` the first estimate comes directly from coding, concentration and the
record chain. Suppose a family satisfies `IsEntranceLimit`. From sources `exp(2R)`
and `exp R` compare the probability of a slow remaining journey from the first
entry at `exp(R/2)`, counting the cemetery as slow. At each source the difference
from the same event under the entrance law is bounded by the entrance error
for `ε = 1/2`. At the larger source, the rough deadline estimate at that
intermediate barrier costs at most `8K R³ exp(-dR/2)` for large `R`. Thus a
single comparison costs at most `D R^(-c)` for suitable positive constants.
For large `y` and `R ≥ y^(d/6)` the intermediate barrier is at least `y`.
The sum of comparison errors down to this scale costs at most a constant
times `y^(-cd/6)`. For log source size at most `2y^(d/6)` and at least two
the rough bound costs at most `8K y^(-d/2)`. If `y` is bounded, increasing the
constant covers all `X ≥ 3` by the probability bound one.

## Inverse formula

For Lemma 13 the shell expectation is written as a sum of joint probabilities.
The inverse sum uses a factor `p^(-n)` per reversed word. The test may inspect the
whole word, so in particular it can depend on its marks. The normalization error is
charged once per word after summing over the landing heights. The proof counts all
integers in each exceptional interval, dispensing with a further restriction to a
residue class. The resulting bound still decays exponentially for a sufficiently short
logarithmic horizon. For the window in (5.1) with `v > 0`, the upper endpoint is
at most `(1/v+1) Δ` for sufficiently large `Δ`. Choosing `κ ≤ c/(1/v+1)` places the
window inside the horizon. The theorem takes the horizon bound directly.

## Phase average in Lemma 11

For A ≥ log 2 put P(x) = exp(A {x})/(exp A − 1), where {x} is the fractional part.
The periodization equals 2P(x − (log 2)/A) − P(x), including the jump points.
Over one block of a reduced rational rotation of denominator b the sum of P is
exp((A/b) {bx})/(exp(A/b) − 1). This differs from b/A by at most one.
If the rotation number differs from the rational by at most 1/b², the displacement
inside the block is at most 1/b. Compare with grids translated by −1/b and +1/b.
The downward jumps of P preserve the upper bound on P(y) − P(x) by a constant
times y − x when y ≥ x. The two comparisons give a bounded error per block.
The last block costs at most a constant times b. Take H = ⌈√M⌉ in the rational
approximation and use both bounds on b to get the power saving.

## Scalar renewal estimate in Lemma 15

For an admissible table with positive drift let tⱼ = log p − dⱼ log q.
Sum the expected values of a translated test over the times l ≤ n < u of
the walk with these steps. Write f(x) for the sum starting from x. The sum
of f(x + tⱼ) − f(x) over j telescopes to p times the difference of the
expectations at times u and l. For tests bounded by one in absolute value
and supported in [0, log q), the local bound for the exponent sum controls
each endpoint because the test sees at most one exponent.

If |f| ≤ B and the absolute value of the telescoping sum is at most ε,
take a point within ε of the supremum of
f(x)² + L |f(x + tᵢ) − f(x)| for L, ε > 0.
The sum of the increments of the square contains the sum of squared
increments of f. The remaining terms cost at most 2(B + L)ε in the
lower bound. Maximality up to ε bounds the full sum from above by pε.
This controls the increment at the chosen point and hence everywhere.

Use the two-logarithm estimate and rational approximation to combine
steps into a small positive mesh z. For the cumulative test 1[t ≥ 0],
the difference over one mesh interval is the occupation of a cell of
width z. The preceding argument bounds the change of this difference
over the next interval. Telescope in both directions and use monotonicity
between grid points. Summing the resulting linear approximation over
the steps identifies the slope to within a power saving, since the steps
sum to pv and the cumulative probabilities at l and u approach zero
and one respectively. The shell test is twice the cell test of width log 2
minus the integral of cell tests of width log s over 1 ≤ s ≤ 2. This
gives the required normalization 1/v. Taking the scale parameter
P = Δ^(1/101) allows the two endpoint estimates to hold uniformly by
Hoeffding's inequality after removing the prefix.

## Retaining letters in the renewal estimate

The proof of `Table.retained_renewal` permits a long fixed prefix.
Write W = √Δ log Δ and L = ⌈Δ/v − W⌉. A prefix of length b can be
removed if b + ⌈Δ^(201/202)⌉ ≤ L and the displacement of that prefix
minus bv and the shift has absolute value at most Wv/2 − v. The first
condition leaves enough letters for the local bound at the earlier
endpoint of the summation window. The second puts the two endpoints
on opposite sides of the threshold by enough to use Hoeffding's inequality.

For m ≤ 2Δ^(3/10) and Δ large, keep the first a = ⌈2m/μ⌉ letters
fixed and average over the next l = L − ⌈Δ^(201/202)⌉ − a letters.
For shifts in [0, log(2p)] the short prefix alone takes at most half
the displacement allowance including the rounding cost v. The exponent
sum of the l letters controls the additional displacement. Its exceptional
probability beats any fixed inverse power of Δ, so one can use the
crude bound of twice the number of terms on the exceptional words.
This gives a mean absolute error bound for the renewal density.

In the shortened inverse sum the residue and crossing weights depend
only on the first a letters when δ ≤ 2/μ. Splitting the word at a and
a + l separates those weights and a test of the middle word and height
from the sum over the remaining letters. The mean absolute error then
bounds the cost of replacing the renewal density by 1/v. Sum over the
first a letters and heights using the bound 4p from `Table.prefix_total`.
The resulting product uses unnormalized entrance weights.

For an admissible table with positive drift and k ≥ 1, the two deleted
segments have lengths at most 5Δ^(201/202) each on the time band.
Use r = Δ^(499/1000) in the concentration estimate. The inequality
2·499/1000 > 201/202 lets the exceptional probability absorb the cost
of summing over times. Each cut loses at most k crossing windows per
word. On the shell support the difference between the clock and the
rescaled centered exponent of the entire word is bounded in terms of
the table alone. Removing the two end segments therefore costs O(r) in
the full vector on the typical event. Normalizing by √Δ and applying
the Lipschitz bound gives the stated exponent 1/1000 for this step.

In `Table.passage_factorization`, apply the product estimate twice,
first to the given test and then to the test averaged over a fresh
uniform middle word. The two expressions with unnormalized entrance
weights agree exactly. This recovers the shell landing marginal without
renormalizing the common weights.

### Overlapping windows in Lemma 9

For k ≥ 1 each pair of windows at lag between −k and k fits in an
arc of length 2k. On a circle of 2k+1 independent letters this has
the same pair law as on the line. As the second origin runs around
the circle, each lag occurs once. Sum over the first origin as well
and divide by 2k+1 to get the formula in `Table.gamma_circle`.

For the approximation, take a scalar projection with frequency and
normalization included in its coefficients. Write x for the first
score, y and z for the sums on the next two stretches of k windows
each, and w for the remaining sum. Expand the difference of the
phases at x+y and y through second order. The linear term has zero
expectation after multiplication by the phase at z+w because x is
centered and independent of z+w. In the quadratic term remove z at
cubic cost. The correction x²/2+xy is independent of w, and its
mean equals half the projected long-run variance by stationarity
and pairing opposite lags. Replacing the phase at w by that at
y+z+w again costs a cubic error after multiplication by the mean.
Iterate the resulting recurrence, using a direct estimate on at
most 2k final windows. Above the small-frequency range the trivial
bound two suffices for the polynomial majorant in
`Table.projected_charFun`.


### From characteristic functions to a coupling

Use the unnormalized Gaussian kernel at inverse scale b ≥ 1. Integrating
against a standard Gaussian in frequency bounds the pointwise kernel
error by a constant times b³/√n. First truncate a [0,1]-valued
1-Lipschitz test from below by taking its minimum with the positive
part of b minus the norm. The cost on the Gaussian side is bounded
using its first moment. Convolution costs O(1/b) on each side.
In the rescaled variable the truncated test vanishes outside the ball
of radius b², so integration in dimension j costs O(b^(2j)).
Take b = n^(1/(2(4+2j))). Complementing a test exchanges the two
directions of comparison. Removing the final incomplete windows and
adjusting the normalization give the middle-word estimate used in
`Table.passage_gaussian`.

To transfer the label, use a Hahn decomposition for the difference
of the landing laws on a [0,1]-valued test averaged over the Gaussian.
At smaller gap d take a third of the smaller of the two error
exponents as a. For sufficiently large d the sum of errors is at most
d^(−2a). Apply the finite transport argument at radius d^(−a) to
the entire auxiliary probability space carrying the smaller shell
and an independent Gaussian.

### Backward construction in Lemmas 19–21

Fix an admissible table with v > 0, k ≥ 1, B > 0 and a family ν satisfying (b).
Write L = log X and y = L^B. At remaining length R and source log-height T,
compare the passage vector at max(y, exp(R−u)) with a motion at time u,
for all 0 ≤ u ≤ R. The success event also requires finite passage and
equality of the hit with a variable of law ν_y independent of the motion.

Set H = L^(2/5), d = L^(1/3) and W = L^β. Here 0 < β < min(1/30,a/6)
with a the transport exponent in `pair_transport`. Start with R = T = L.
While R > 2H, the next length is R−l with l = R/W, and its source
log-height is R−l+d. Throughout, R ≤ T ≤ R+d. The two gaps to the
common barrier are d and D = T−R+l. For large L one has d ≤ l ≤ D ≤
2L/W ≤ d³. The potential W log R drops by at least one at each step.
At H ≤ R ≤ 2H the source has T ≤ 3H. The deadline bounds the entire
remaining clock and hence the counts on the good event. Couple the
landing with ν_y there and take a fresh independent motion.

Now construct the larger shells in reverse order. At each step take a
new independent segment of length l. Its standardized endpoint and
the smaller source have the product law required by transport.
The resulting map preserves the entire old law with the new segment.
Thus the concatenated path is independent of the terminal variable.
On matching, the two orbits share the tail below the cut. In the error
for times beyond the cut, the local estimate for the smaller source
pays for its extra gap d. The segment normalization costs at most
√d log L since D−l ≤ d. The unfinished first segment only needs a
single allowance of order √(2L/W) log L, independent of the number
of cuts. Summing the other errors and the failure probabilities over
at most W log L + 1 steps gives the two power savings in `block_rates`.
