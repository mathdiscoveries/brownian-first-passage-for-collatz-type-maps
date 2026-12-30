/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Coding
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.LogIncrement
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Hoeffding
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The clock coupling fails for a negative drift (Lemma 22(b) of the written proof)

* `Table.not_clockCoupling_of_drift_neg`: for an admissible table with `v < 0`,
  `Table.ClockCoupling a b 1` fails for all `a, b > 0`.
* `Table.drift_pos_of_clock_coupling`: for an admissible table, (iv) ⇒ (i).

Route: fix a small `t₀ > 0` and look at the single time `t₀` of the coupling. Within the first
`n = ⌈2 a t₀ L⌉` steps the orbit of a uniform `N` in `[X, 2X)` reaches `X^{1-t₀}` only if the
sum of the log increments `log p − d_j log q` along its itinerary exceeds `t₀ L − 1` (Lemma 1(b)),
which has small probability by the coding lemma and Hoeffding's inequality, since the increments
have mean `v < 0`. Otherwise `τ_{X^{1-t₀}}(N)` is `∞` (read as `0`) or larger than `2 a t₀ L`,
so the coupling needs `|W(t₀)| ≥ a t₀ √L / (4b)`, which has small probability by Chebyshev's
inequality.
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Table

variable (F : Table)

/-- Used for the bad event of the coupling: an orbit that stays above `y` for the first `n + 1`
steps has `τ_y = ∞` or `τ_y > n`. -/
theorem tau_top_or_lt {y : ℝ} {x n : ℕ} (h : ∀ s ≤ n, y < ((F.T^[s] x : ℕ) : ℝ)) :
    F.tau y x = ⊤ ∨ n < (F.tau y x).toNat := by
  classical
  by_cases he : ∃ s, ((F.T^[s] x : ℕ) : ℝ) ≤ y
  · right
    have hs := Nat.find_spec he
    have hmin : ∀ a < Nat.find he, y < ((F.T^[a] x : ℕ) : ℝ) :=
      fun a ha => not_le.mp (Nat.find_min he ha)
    rw [F.tau_eq_coe hs hmin, ENat.toNat_natCast]
    by_contra hc
    exact absurd hs (not_le.mpr (h _ (not_lt.mp hc)))
  · left
    exact F.tau_eq_top fun a => not_le.mp fun ha => he ⟨a, ha⟩

/-- The log increment `log p − d_j log q` of the residue `j`. -/
noncomputable def logStep (j : Fin F.p) : ℝ := Real.log F.p - F.d j * Real.log F.q

/-- Lemma 1(b) summed along an orbit that stays above `y > 0`. -/
theorem log_iterate_ge (hF : F.Admissible) {C y : ℝ} (hC : 0 ≤ C) (hy : 0 < y)
    (hCb : ∀ x : ℕ, 0 < x → |F.logIncrementError x| ≤ C / x) {x : ℕ} (hx : 0 < x) :
    ∀ s : ℕ, (∀ i < s, y < ((F.T^[i] x : ℕ) : ℝ)) →
      Real.log x - ∑ i ∈ Finset.range s, F.logStep (F.res (F.T^[i] x)) - s * (C / y) ≤
        Real.log (F.T^[s] x) := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro h
    have hs := ih fun i hi => h i (by omega)
    set z := F.T^[s] x with hz
    have hz0 : 0 < z := F.iterate_T_pos hF hx s
    have hz0' : (0 : ℝ) < z := by exact_mod_cast hz0
    have hyz : y < (z : ℝ) := h s (by omega)
    have he := hCb z hz0
    have hCz : C / z ≤ C / y := div_le_div_of_nonneg_left hC hy hyz.le
    rw [abs_le] at he
    unfold logIncrementError at he
    rw [Function.iterate_succ_apply', Finset.sum_range_succ]
    have hstep : F.logStep (F.res (F.T^[s] x)) =
        Real.log F.p - F.d (F.res z) * Real.log F.q := rfl
    rw [hstep]
    push_cast
    linarith [he.1]

/-- The words whose partial sums of log increments reach `r` within `n` steps. -/
def badWords (n : ℕ) (r : ℝ) : Set (Fin n → Fin F.p) :=
  {w | ∃ s ≤ n, r ≤ ∑ i ∈ Finset.range s, F.logStep (F.extendWord w i)}

/-- The deterministic step of Lemma 22(b): passage below `y` within `n` steps from `x` puts the
itinerary of `x` among the bad words with `r = log x − log y − 1`. -/
theorem itinerary_mem_badWords (hF : F.Admissible) {C y : ℝ} (hC : 0 ≤ C) (hy : 0 < y)
    (hCb : ∀ x : ℕ, 0 < x → |F.logIncrementError x| ≤ C / x) {x n : ℕ} (hx : 0 < x)
    (hn : n * (C / y) ≤ 1) (h : ∃ s ≤ n, ((F.T^[s] x : ℕ) : ℝ) ≤ y) :
    F.itinerary n x ∈ F.badWords n (Real.log x - Real.log y - 1) := by
  classical
  have he : ∃ s, ((F.T^[s] x : ℕ) : ℝ) ≤ y := let ⟨s, _, hs⟩ := h; ⟨s, hs⟩
  set s₀ := Nat.find he
  have hs₀ : ((F.T^[s₀] x : ℕ) : ℝ) ≤ y := Nat.find_spec he
  have hmin : ∀ i < s₀, y < ((F.T^[i] x : ℕ) : ℝ) := fun i hi => not_le.mp (Nat.find_min he hi)
  have hs₀n : s₀ ≤ n := let ⟨s, hs, hs'⟩ := h; (Nat.find_min' he hs').trans hs
  have hl := F.log_iterate_ge hF hC hy hCb hx s₀ hmin
  have hT : (0 : ℝ) < (F.T^[s₀] x : ℕ) := by exact_mod_cast F.iterate_T_pos hF hx s₀
  have hlog : Real.log (F.T^[s₀] x) ≤ Real.log y := Real.log_le_log hT hs₀
  have hsC : (s₀ : ℝ) * (C / y) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs₀n) (by positivity)) hn
  refine ⟨s₀, hs₀n, ?_⟩
  have hsum : ∑ i ∈ Finset.range s₀, F.logStep (F.extendWord (F.itinerary n x) i) =
      ∑ i ∈ Finset.range s₀, F.logStep (F.res (F.T^[i] x)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hs₀n
    simp [extendWord, hi', itinerary]
  rw [hsum]
  linarith

/-- The first `n` letters are uniform on words; used to pass from the coding lemma to
Hoeffding's inequality. -/
theorem letters_map_restrict (n : ℕ) :
    F.letters.map (fun (J : ℕ → Fin F.p) (i : Fin n) => J i) = uniformOn Set.univ := by
  refine Measure.ext_iff_singleton.mpr fun w => ?_
  rw [Measure.map_apply (F.measurable_restrict n) (measurableSet_singleton w)]
  have : (fun (J : ℕ → Fin F.p) (i : Fin n) => J i) ⁻¹' {w} =
      Set.pi (Finset.range n : Set ℕ) fun i => {F.extendWord w i} := by
    ext J
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.coe_range,
      Set.mem_Iio]
    constructor
    · rintro rfl i hi; simp [extendWord, hi]
    · intro h; funext i; have := h i i.2; simpa [extendWord] using this
  rw [this]
  unfold letters
  rw [Measure.infinitePi_pi (μ := fun _ => uniformOn (Set.univ : Set (Fin F.p)))
    (s := Finset.range n) (t := fun i => {F.extendWord w i})
    (fun _ _ => MeasurableSet.of_discrete)]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, Fintype.card_fun]
  rw [Finset.prod_const, Finset.card_range, Nat.cast_pow, one_div, one_div, ENNReal.inv_pow]

/-- The mean log increment is the drift; used to center the sums in Hoeffding's inequality. -/
theorem integral_logStep_letters : ∫ J, F.logStep (J 0) ∂F.letters = F.v := by
  have hd : Integrable (fun J : ℕ → Fin F.p => (F.d (J 0) : ℝ)) F.letters :=
    Integrable.of_bound ((measurable_of_finite (fun x => (F.d x : ℝ))).comp
      (measurable_pi_apply 0)).aestronglyMeasurable (F.dstar : ℝ) (ae_of_all _ fun J => by
        rw [Real.norm_of_nonneg (by positivity)]; exact (F.d_mem_Icc (J 0)).2)
  unfold logStep Table.v
  rw [integral_sub (integrable_const _) (hd.mul_const _), integral_const, integral_mul_const,
    F.integral_d_letters]
  simp

/-- Hoeffding's inequality for the bad words, summed over the `n + 1` lengths; the mean of the
increments is `v ≤ 0`. -/
theorem uniform_badWords_le (hF : F.Admissible) (hv : F.v ≤ 0) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (uniformOn Set.univ : Measure (Fin n → Fin F.p)).real (F.badWords n r) ≤
      (n + 1) * Real.exp (-2 * r ^ 2 / (n * ((F.dstar : ℝ) * Real.log F.q) ^ 2)) := by
  set E := ∫ J, F.logStep (J 0) ∂F.letters with hE
  have hEv : E = F.v := F.integral_logStep_letters
  have hg : ∀ j, F.logStep j ∈
      Set.Icc (Real.log F.p - F.dstar * Real.log F.q) (Real.log F.p) := by
    intro j
    have hj := F.d_mem_Icc j
    have hlq := (F.log_q_pos hF).le
    unfold logStep
    constructor
    · nlinarith [hj.2]
    · nlinarith [hj.1]
  set A : ℕ → Set (ℕ → Fin F.p) := fun s =>
    {J | r ≤ ∑ i ∈ Finset.range s, (F.logStep (J i) - E)}
  rw [← F.letters_map_restrict n, map_measureReal_apply (F.measurable_restrict n)
    MeasurableSet.of_discrete]
  have hsub : (fun (J : ℕ → Fin F.p) (i : Fin n) => J i) ⁻¹' F.badWords n r ⊆
      ⋃ s ∈ Finset.range (n + 1), A s := by
    rintro J ⟨s, hs, hJ⟩
    refine Set.mem_biUnion (x := s) (Finset.mem_range.mpr (by omega)) ?_
    show r ≤ ∑ i ∈ Finset.range s, (F.logStep (J i) - E)
    have heq : ∑ i ∈ Finset.range s, F.logStep (F.extendWord (fun i : Fin n => J i) i) =
        ∑ i ∈ Finset.range s, F.logStep (J i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [F.extendWord_restrict J i (lt_of_lt_of_le (Finset.mem_range.mp hi) hs)]
    rw [heq] at hJ
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hEv]
    nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hK : ∀ s ∈ Finset.range (n + 1), F.letters.real (A s) ≤
      Real.exp (-2 * r ^ 2 / (n * ((F.dstar : ℝ) * Real.log F.q) ^ 2)) := by
    intro s hs
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · have : A 0 = ∅ := by
        ext J; simp only [A, Finset.range_zero, Finset.sum_empty, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_le]; exact hr
      rw [this, measureReal_empty]; positivity
    · have h := F.letters_sum_ge_le F.logStep hg s hr.le
      have hb : Real.log F.p - (Real.log F.p - F.dstar * Real.log F.q) =
          F.dstar * Real.log F.q := by ring
      rw [hb] at h
      refine h.trans (Real.exp_le_exp.mpr ?_)
      have hsn : (s : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
      rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
      rcases eq_or_lt_of_le (sq_nonneg ((F.dstar : ℝ) * Real.log F.q)) with hK0 | hK0
      · rw [← hK0]; simp
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right hsn hK0.le)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum hK).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- Step (1) of Lemma 22(b): a uniform `N` in `[X, 2X)` reaches `y` within `n` steps with small
probability, by the coding lemma and Hoeffding's inequality. -/
theorem shell_hit_le (hF : F.Admissible) (hv : F.v ≤ 0) {C : ℝ} (hC : 0 ≤ C)
    (hCb : ∀ x : ℕ, 0 < x → |F.logIncrementError x| ≤ C / x) {X y : ℝ} (hX : 2 ≤ X)
    (hy : 0 < y) {n : ℕ} (hn : n * (C / y) ≤ 1) (hr : 0 < Real.log X - Real.log y - 1) :
    (shell X).real {x | ∃ s ≤ n, ((F.T^[s] x : ℕ) : ℝ) ≤ y} ≤
      (n + 1) * Real.exp (-2 * (Real.log X - Real.log y - 1) ^ 2 /
        (n * ((F.dstar : ℝ) * Real.log F.q) ^ 2)) + 2 * (F.p : ℝ) ^ n / X := by
  set r := Real.log X - Real.log y - 1 with hr_def
  have hP := isProbabilityMeasure_shell (by linarith : (1 : ℝ) ≤ X)
  set Sh := {x : ℕ | X ≤ x ∧ (x : ℝ) < 2 * X}
  have hSh : shell X Shᶜ = 0 :=
    (prob_compl_eq_zero_iff MeasurableSet.of_discrete).mpr (shell_support (by linarith))
  have hsub : {x | ∃ s ≤ n, ((F.T^[s] x : ℕ) : ℝ) ≤ y} ⊆
      (F.itinerary n ⁻¹' F.badWords n r) ∪ Shᶜ := by
    intro x hx
    by_cases hxS : x ∈ Sh
    · left
      have hxX : X ≤ x := hxS.1
      have hx0 : 0 < x := by
        have : (0 : ℝ) < x := by linarith
        exact_mod_cast this
      obtain ⟨s, hs, hw⟩ := F.itinerary_mem_badWords hF hC hy hCb hx0 hn hx
      refine ⟨s, hs, le_trans ?_ hw⟩
      have := Real.log_le_log (by linarith) hxX
      linarith
    · right; exact hxS
  have hmeas : Measurable (F.itinerary n) := measurable_from_nat
  have hPm : IsProbabilityMeasure ((shell X).map (F.itinerary n)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hP
  have hU : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n → Fin F.p))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have htv := le_tvSup ((shell X).map (F.itinerary n)) (uniformOn Set.univ)
    (MeasurableSet.of_discrete (s := F.badWords n r))
  have hT := F.tvSup_shell_itinerary hF n hX
  have hB := F.uniform_badWords_le hF hv n hr
  rw [map_measureReal_apply hmeas MeasurableSet.of_discrete] at htv
  calc (shell X).real {x | ∃ s ≤ n, ((F.T^[s] x : ℕ) : ℝ) ≤ y}
      ≤ (shell X).real (F.itinerary n ⁻¹' F.badWords n r) + (shell X).real Shᶜ :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ _ := by
        rw [measureReal_def (s := Shᶜ), hSh, ENNReal.toReal_zero, add_zero]
        have := le_abs_self ((shell X).real (F.itinerary n ⁻¹' F.badWords n r) -
          (uniformOn (Set.univ : Set (Fin n → Fin F.p))).real (F.badWords n r))
        linarith

/-- Step (2) of Lemma 22(b): Chebyshev's inequality for `W(t) ~ N(0, t)`. -/
theorem brownian_abs_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (t : ℝ≥0) {R : ℝ} (hR : 0 < R) :
    P.real {ω | R ≤ |W t ω|} ≤ t / R ^ 2 := by
  have hL := hW.toIsPreBrownianReal.hasLaw_eval t
  have hs : MeasurableSet {x : ℝ | R ≤ |x|} := measurableSet_le measurable_const
    continuous_abs.measurable
  have h1 : P.real {ω | R ≤ |W t ω|} = (gaussianReal 0 t).real {x : ℝ | R ≤ |x|} := by
    rw [measureReal_def, measureReal_def, ← hL.map_eq,
      Measure.map_apply_of_aemeasurable hL.aemeasurable hs]
    rfl
  have h2 := meas_ge_le_variance_div_sq (μ := gaussianReal 0 t)
    (memLp_id_gaussianReal (μ := 0) (v := t) 2) hR
  have h3 : ∫ x, x ∂(gaussianReal 0 t) = 0 := integral_id_gaussianReal
  simp only [id, variance_id_gaussianReal] at h2
  rw [h3] at h2
  simp only [sub_zero] at h2
  rw [h1, measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- The decay `A L e^{-κ L} → 0` used for the error terms of Lemma 22(b). -/
theorem tendsto_mul_exp_neg (A : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun L : ℝ => A * L * Real.exp (-(κ * L))) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hκ)).const_mul (A / κ)
  rw [mul_zero] at h
  refine h.congr fun L => ?_
  simp only [Function.comp, id, pow_one]
  field_simp

/-- Lemma 22(b), Hoeffding term: with `n ≤ 3 a t₀ L` steps and margin `t₀ L - 1`, the exponent
is at least `κ L` for `κ = t₀ / (6 a K²)`, so the term is below `1/8` once `4 a t₀ L e^{-κ L}`
is. -/
theorem hoeffding_term_le {a t₀ K L : ℝ} {n : ℕ} (ha : 0 < a) (hK : 0 < K)
    (htL : 2 ≤ t₀ * L) (hn0 : 0 < n) (hn3 : (n : ℝ) ≤ 3 * a * t₀ * L)
    (hn4 : (n : ℝ) + 1 ≤ 4 * a * t₀ * L)
    (h : 4 * a * t₀ * L * Real.exp (-(t₀ / (6 * a * K ^ 2) * L)) ≤ 1 / 8) :
    ((n : ℝ) + 1) * Real.exp (-2 * (t₀ * L - 1) ^ 2 / (n * K ^ 2)) ≤ 1 / 8 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have htL0 : 0 ≤ t₀ * L := by linarith
  have hu : (t₀ * L) ^ 2 ≤ 4 * (t₀ * L - 1) ^ 2 := by nlinarith
  have key : t₀ / (6 * a * K ^ 2) * L ≤ 2 * (t₀ * L - 1) ^ 2 / (n * K ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : t₀ * L * (n * K ^ 2) ≤ t₀ * L * (3 * a * t₀ * L * K ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) htL0
    have h2 : 3 * a * K ^ 2 * (t₀ * L) ^ 2 ≤ 3 * a * K ^ 2 * (4 * (t₀ * L - 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    nlinarith
  have hexp : Real.exp (-2 * (t₀ * L - 1) ^ 2 / (n * K ^ 2)) ≤
      Real.exp (-(t₀ / (6 * a * K ^ 2) * L)) := by
    refine Real.exp_le_exp.mpr ?_
    have : -2 * (t₀ * L - 1) ^ 2 / (n * K ^ 2) = -(2 * (t₀ * L - 1) ^ 2 / (n * K ^ 2)) := by
      ring
    rw [this]
    linarith
  calc ((n : ℝ) + 1) * Real.exp (-2 * (t₀ * L - 1) ^ 2 / (n * K ^ 2))
      ≤ (4 * a * t₀ * L) * Real.exp (-(t₀ / (6 * a * K ^ 2) * L)) :=
        mul_le_mul hn4 hexp (Real.exp_pos _).le (by linarith)
    _ ≤ 1 / 8 := h

/-- Lemma 22(b), coding term: `p^n ≤ p e^{L/4}` because `2 a t₀ log p ≤ 1/4`, so
`2 p^n / e^L ≤ 2 p L e^{-3L/4}`. -/
theorem coding_term_le {p a t₀ L : ℝ} {n : ℕ} (hp : 1 < p) (hn : (n : ℝ) < 2 * a * t₀ * L + 1)
    (hap : 2 * a * t₀ * Real.log p ≤ 1 / 4) (hL : 1 ≤ L)
    (h : 2 * p * L * Real.exp (-(3 / 4 * L)) ≤ 1 / 8) : 2 * p ^ n / Real.exp L ≤ 1 / 8 := by
  have hp0 : 0 < p := by linarith
  have hlp := Real.log_pos hp
  have h1 : p ^ n ≤ p * Real.exp (1 / 4 * L) := by
    have e1 : p ^ n = Real.exp (n * Real.log p) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hp0 n)]
    have e2 : p * Real.exp (1 / 4 * L) = Real.exp (Real.log p + 1 / 4 * L) := by
      rw [Real.exp_add, Real.exp_log hp0]
    rw [e1, e2]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_lt_mul_of_pos_right hn hlp,
      mul_le_mul_of_nonneg_right hap (by linarith : (0 : ℝ) ≤ L)]
  have he := Real.exp_pos (-(3 / 4 * L))
  calc 2 * p ^ n / Real.exp L ≤ 2 * (p * Real.exp (1 / 4 * L)) / Real.exp L := by gcongr
    _ = 2 * p * Real.exp (-(3 / 4 * L)) := by
        rw [div_eq_iff (Real.exp_pos _).ne', mul_assoc (2 * p), ← Real.exp_add,
          show -(3 / 4 * L) + L = 1 / 4 * L by ring]
        ring
    _ ≤ 2 * p * L * Real.exp (-(3 / 4 * L)) := by
        nlinarith [mul_le_mul_of_nonneg_left hL
          (by positivity : 0 ≤ 2 * p * Real.exp (-(3 / 4 * L)))]
    _ ≤ 1 / 8 := h

/-- Lemma 22(b), Chebyshev term: for `R = a t₀ √L / (4 b)` the bound `t₀ / R²` of
`brownian_abs_ge_le` equals `16 b² / (a² t₀ L)`, which is `≤ 1/8` once `L ≥ 128 b² / (a² t₀)`. -/
theorem chebyshev_term_le {a b t₀ L : ℝ} (ha : 0 < a) (ht₀ : 0 < t₀) (hL : 0 < L)
    (hLb : 128 * b ^ 2 / (a ^ 2 * t₀) ≤ L) :
    t₀ / (a * t₀ * Real.sqrt L / (4 * b)) ^ 2 ≤ 1 / 8 := by
  have hR2 : (a * t₀ * Real.sqrt L / (4 * b)) ^ 2 = a ^ 2 * t₀ ^ 2 * L / (16 * b ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hL.le]; ring
  have h' : 128 * b ^ 2 ≤ L * (a ^ 2 * t₀) := (div_le_iff₀ (by positivity)).mp hLb
  rw [hR2, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h' ht₀.le]

/-- Lemma 22(b), the size of the tolerance: `L^{1/2-c} ≤ √L ≤ a t₀ L / 2` once
`L ≥ 4 / (a t₀)²`. -/
theorem rpow_term_le {a t₀ L c : ℝ} (ha : 0 < a) (ht₀ : 0 < t₀) (hc : 0 ≤ c) (hL1 : 1 ≤ L)
    (hLs : 4 / (a * t₀) ^ 2 ≤ L) : L ^ ((1 : ℝ) / 2 - c) ≤ a * t₀ * L / 2 := by
  have hsq : 2 / (a * t₀) ≤ Real.sqrt L := by
    have e : Real.sqrt ((2 / (a * t₀)) ^ 2) = 2 / (a * t₀) := Real.sqrt_sq (by positivity)
    rw [← e]
    exact Real.sqrt_le_sqrt (by rw [div_pow]; norm_num; exact hLs)
  have h1 : L ^ ((1 : ℝ) / 2 - c) ≤ L ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  rw [← Real.sqrt_eq_rpow] at h1
  have h3 : 2 ≤ a * t₀ * Real.sqrt L := by
    have := (div_le_iff₀ (by positivity)).mp hsq; linarith
  have h2 : a * t₀ * Real.sqrt L * Real.sqrt L = a * t₀ * L := by
    rw [mul_assoc, Real.mul_self_sqrt (by linarith)]
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg L)
  linarith

/-- Lemma 22(b), the threshold at time `t₀ ≤ 1/2`: `h(t₀) = max(L, e^{(1-t₀)L}) = e^{(1-t₀)L}`,
since `e^{L/2} ≥ (1 + L/4)² ≥ L`. -/
theorem max_rpow_exp_eq {t₀ L : ℝ} (ht₀ : t₀ ≤ 1 / 2) (hL : 0 ≤ L) :
    max (L ^ (1 : ℝ)) (Real.exp L ^ (1 - t₀)) = Real.exp ((1 - t₀) * L) := by
  rw [← Real.exp_mul, Real.rpow_one, mul_comm L]
  refine max_eq_right ?_
  have h4 := Real.add_one_le_exp (L / 4)
  have h5 : Real.exp (1 / 2 * L) = Real.exp (L / 4) * Real.exp (L / 4) := by
    rw [← Real.exp_add]; ring_nf
  have h6 : Real.exp (1 / 2 * L) ≤ Real.exp ((1 - t₀) * L) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h7 := mul_self_le_mul_self (by positivity) h4
  nlinarith [sq_nonneg (L / 4 - 1)]

/-- Lemma 22(b), the probabilistic step: the coding bound (`shell_hit_le`) makes `G₁` (the orbit
stays above `y` for `n` steps) likely, Chebyshev makes `G₂ = {|W t₀| < R}` likely, and on
`G₁ ∩ G₂` the gap hypothesis `hgap` puts the bad event of the clock coupling at time `t₀`. -/
theorem bad_event_ge (hF : F.Admissible) (hv : F.v ≤ 0) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₁b : ∀ x : ℕ, 0 < x → |F.logIncrementError x| ≤ C₁ / x) {a b c L y R : ℝ}
    {t₀ : ℝ≥0} {n : ℕ} (ht₀ : t₀ ≤ 1) (hX : 2 ≤ Real.exp L) (hy0 : 0 < y)
    (hy : max (L ^ (1 : ℝ)) (Real.exp L ^ (1 - (t₀ : ℝ))) = y) (hnC : n * (C₁ / y) ≤ 1)
    (hr : 0 < L - Real.log y - 1)
    (hsmall : ((n : ℝ) + 1) * Real.exp (-2 * (L - Real.log y - 1) ^ 2 /
      (n * ((F.dstar : ℝ) * Real.log F.q) ^ 2)) + 2 * (F.p : ℝ) ^ n / Real.exp L ≤ 1 / 4)
    (hR : 0 < R) (hcheb : (t₀ : ℝ) / R ^ 2 ≤ 1 / 8)
    (hgap : ∀ k : ℕ, (k = 0 ∨ n < k) →
      L ^ ((1 : ℝ) / 2 - c) + b * Real.sqrt L * R < |(k : ℝ) - a * t₀ * L|) (hb : 0 ≤ b)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ}
    {W : ℝ≥0 → Ω → ℝ} (hN : HasLaw N (shell (Real.exp L)) P) (hW : IsBrownianReal W P) :
    5 / 8 ≤ P.real {ω | F.tau (L ^ (1 : ℝ)) (N ω) = ⊤ ∨ ∃ t : ℝ≥0, t ≤ 1 ∧
      L ^ ((1 : ℝ) / 2 - c) < |((F.tau (max (L ^ (1 : ℝ)) (Real.exp L ^ (1 - (t : ℝ))))
        (N ω)).toNat : ℝ) - a * t * L - b * Real.sqrt L * W t ω|} := by
  have hshell := F.shell_hit_le hF hv hC₁ hC₁b hX hy0 hnC (by rw [Real.log_exp]; exact hr)
  rw [Real.log_exp] at hshell
  set G₁ := {ω : Ω | ∀ s ≤ n, y < ((F.T^[s] (N ω) : ℕ) : ℝ)} with hG₁
  set G₂ := {ω : Ω | |W t₀ ω| < R} with hG₂
  have hsub : G₁ ∩ G₂ ⊆ {ω | F.tau (L ^ (1 : ℝ)) (N ω) = ⊤ ∨ ∃ t : ℝ≥0, t ≤ 1 ∧
      L ^ ((1 : ℝ) / 2 - c) < |((F.tau (max (L ^ (1 : ℝ)) (Real.exp L ^ (1 - (t : ℝ))))
        (N ω)).toNat : ℝ) - a * t * L - b * Real.sqrt L * W t ω|} := by
    rintro ω ⟨h₁, h₂⟩
    refine Or.inr ⟨t₀, ht₀, ?_⟩
    rw [hy]
    have hk := hgap (F.tau y (N ω)).toNat (by
      rcases F.tau_top_or_lt h₁ with h | h
      · left; rw [h]; rfl
      · exact Or.inr h)
    have hW' : |b * Real.sqrt L * W t₀ ω| ≤ b * Real.sqrt L * R := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_of_lt h₂) (by positivity)
    have := abs_sub_abs_le_abs_sub (((F.tau y (N ω)).toNat : ℝ) - a * t₀ * L)
      (b * Real.sqrt L * W t₀ ω)
    linarith
  have h₁ : P.real G₁ᶜ ≤ 1 / 4 := by
    have he : G₁ᶜ = N ⁻¹' {x | ∃ s ≤ n, ((F.T^[s] x : ℕ) : ℝ) ≤ y} := by
      ext ω; simp [hG₁]
    rw [he, measureReal_def, ← Measure.map_apply_of_aemeasurable hN.aemeasurable
      MeasurableSet.of_discrete, hN.map_eq, ← measureReal_def]
    linarith
  have h₂ : P.real G₂ᶜ ≤ 1 / 8 := by
    have he : G₂ᶜ = {ω | R ≤ |W t₀ ω|} := by ext ω; simp [hG₂]
    rw [he]
    exact (brownian_abs_ge_le hW t₀ hR).trans hcheb
  have hcov : (Set.univ : Set Ω) ⊆ (G₁ ∩ G₂) ∪ (G₁ᶜ ∪ G₂ᶜ) := by
    intro ω _
    by_cases h1 : ω ∈ G₁ <;> by_cases h2 : ω ∈ G₂ <;> simp_all
  have hone : 1 ≤ P.real (G₁ ∩ G₂) + (P.real G₁ᶜ + P.real G₂ᶜ) := by
    have := (measureReal_mono (μ := P) hcov (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le G₁ᶜ G₂ᶜ)))
    rwa [probReal_univ] at this
  have := measureReal_mono (μ := P) hsub (measure_ne_top _ _)
  linarith

/-- Lemma 22(b): if `v < 0`, the clock coupling (iv) fails for every `a, b > 0` (already with
the exponent `B = 1`). At a fixed small time `t₀`, the orbit of a typical `N ∈ [X, 2X)` stays
above `X^{1-t₀}` for `2 a t₀ log X` steps (negative drift plus Hoeffding), so the clock reads
either `⊤` or more than `2 a t₀ log X`, while `a t₀ log X + b √(log X) W(t₀)` stays within
`a t₀ log X / 4` of `a t₀ log X` with probability near `1`; the bad event then has probability
at least `5/8`, against the bound `C (log X)^{-c} → 0`. -/
theorem not_clockCoupling_of_drift_neg (F : Table) (hF : F.Admissible) (hv : F.v < 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ¬ F.ClockCoupling a b 1 := by
  rintro ⟨c, C, X₀, hc, hC, hX₀, hcoup⟩
  obtain ⟨C₁, hC₁, hC₁b⟩ := F.abs_log_T_sub_le hF
  have hp1 : (1 : ℝ) < F.p := by exact_mod_cast (by have := F.hp; omega : 1 < F.p)
  have hlp : 0 < Real.log F.p := Real.log_pos hp1
  obtain ⟨K, hK0, hKdef⟩ : ∃ K : ℝ, 0 < K ∧ (F.dstar : ℝ) * Real.log F.q = K := by
    obtain ⟨j, hj⟩ := F.exists_d_pos hF
    have hds : F.d j ≤ F.dstar := Finset.le_sup (f := F.d) (Finset.mem_univ j)
    have hds' : (0 : ℝ) < F.dstar := by exact_mod_cast (by omega : 0 < F.dstar)
    exact ⟨_, mul_pos hds' (F.log_q_pos hF), rfl⟩
  obtain ⟨t₀, ht₀0, ht₀h, ht₀p⟩ :
      ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧ 2 * a * t₀ * Real.log F.p ≤ 1 / 4 := by
    have hD : 0 < 8 * a * Real.log F.p + 2 := by positivity
    refine ⟨1 / (8 * a * Real.log F.p + 2), by positivity,
      one_div_le_one_div_of_le (by norm_num) (by nlinarith), ?_⟩
    rw [show 2 * a * (1 / (8 * a * Real.log F.p + 2)) * Real.log F.p =
      2 * a * Real.log F.p / (8 * a * Real.log F.p + 2) by ring, div_le_iff₀ hD]
    nlinarith
  have e₁ := (tendsto_mul_exp_neg (4 * a * t₀)
    (by positivity : 0 < t₀ / (6 * a * K ^ 2))).eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have e₂ := (tendsto_mul_exp_neg (2 * F.p) (by norm_num : (0 : ℝ) < 3 / 4)).eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have e₃ := (tendsto_mul_exp_neg (3 * a * t₀ * C₁) (by norm_num : (0 : ℝ) < 1 / 2)).eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have e₄ := ((tendsto_rpow_neg_atTop hc).const_mul C).eventually
    (gt_mem_nhds (by rw [mul_zero]; norm_num : C * 0 < 1 / 2))
  have e₅ := Real.tendsto_exp_atTop.eventually_ge_atTop X₀
  obtain ⟨L, hL1, hLt, hLa, hLb, hLs, hHo, hTV, hErr, hCL, hXL⟩ :=
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop (2 / t₀)).and
      ((eventually_ge_atTop (1 / (a * t₀))).and
      ((eventually_ge_atTop (128 * b ^ 2 / (a ^ 2 * t₀))).and
      ((eventually_ge_atTop (4 / (a * t₀) ^ 2)).and
      (e₁.and (e₂.and (e₃.and (e₄.and e₅))))))))).exists
  have hL0 : 0 < L := by linarith
  have ht₀L : 2 ≤ t₀ * L := by
    have := (div_le_iff₀ ht₀0).mp hLt; linarith
  have hat₀L : 1 ≤ a * t₀ * L := by
    have := (div_le_iff₀ (by positivity)).mp hLa; linarith
  have hX2 : 2 ≤ Real.exp L := by have := Real.add_one_le_exp L; linarith
  obtain ⟨Ω, _, P, N, W, hP, hN, hW, hbound⟩ := hcoup (Real.exp L) hXL
  simp only [Real.log_exp] at hbound
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈2 * a * t₀ * L⌉₊ := ⟨_, rfl⟩
  have hn1 : 2 * a * t₀ * L ≤ n := hn ▸ Nat.le_ceil _
  have hn2 : (n : ℝ) < 2 * a * t₀ * L + 1 := hn ▸ Nat.ceil_lt_add_one (by positivity)
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have hn3 : (n : ℝ) ≤ 3 * a * t₀ * L := by linarith
  have hn4 : (n : ℝ) + 1 ≤ 4 * a * t₀ * L := by linarith
  have hy0 := Real.exp_pos ((1 - t₀) * L)
  have hyL : Real.exp (1 / 2 * L) ≤ Real.exp ((1 - t₀) * L) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hnC : n * (C₁ / Real.exp ((1 - t₀) * L)) ≤ 1 := by
    have h1 : C₁ / Real.exp ((1 - t₀) * L) ≤ C₁ * Real.exp (-(1 / 2 * L)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hC₁.le (Real.exp_pos _) hyL
    calc (n : ℝ) * (C₁ / Real.exp ((1 - t₀) * L))
        ≤ (3 * a * t₀ * L) * (C₁ * Real.exp (-(1 / 2 * L))) :=
          mul_le_mul hn3 h1 (by positivity) (by positivity)
      _ = 3 * a * t₀ * C₁ * L * Real.exp (-(1 / 2 * L)) := by ring
      _ ≤ 1 := hErr
  have hr : L - Real.log (Real.exp ((1 - t₀) * L)) - 1 = t₀ * L - 1 := by
    rw [Real.log_exp]; ring
  have hHo' := hoeffding_term_le ha hK0 ht₀L hn0 hn3 hn4 hHo
  have hTV' := coding_term_le hp1 hn2 ht₀p hL1 hTV
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = a * t₀ * Real.sqrt L / (4 * b) := ⟨_, rfl⟩
  have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
  have hR0 : 0 < R := by rw [hRdef]; positivity
  have hbR : b * Real.sqrt L * R = a * t₀ * L / 4 := by
    have h4 : b / (4 * b) = 1 / 4 := by rw [div_eq_iff (by positivity)]; ring
    have : b * Real.sqrt L * R = b / (4 * b) * a * t₀ * (Real.sqrt L * Real.sqrt L) := by
      rw [hRdef]; ring
    rw [this, hsqL, h4]; ring
  have hcheb : t₀ / R ^ 2 ≤ 1 / 8 := by
    rw [hRdef]; exact chebyshev_term_le ha ht₀0 hL0 hLb
  have hpow := rpow_term_le ha ht₀0 hc.le hL1 hLs
  have hgap : ∀ k : ℕ, (k = 0 ∨ n < k) →
      L ^ ((1 : ℝ) / 2 - c) + b * Real.sqrt L * R < |(k : ℝ) - a * t₀ * L| := by
    intro k hk
    rw [hbR]
    have hpos : 0 < a * t₀ * L := by positivity
    rcases hk with rfl | hk
    · rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_pos hpos]; linarith
    · have : (n : ℝ) + 1 ≤ k := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]; linarith
  have hmax : max (L ^ (1 : ℝ)) (Real.exp L ^ (1 - t₀)) = Real.exp ((1 - t₀) * L) :=
    max_rpow_exp_eq ht₀h hL0.le
  have hbad := F.bad_event_ge hF hv.le hC₁.le hC₁b (t₀ := ⟨t₀, ht₀0.le⟩) (c := c)
    (NNReal.coe_le_coe.mp (by rw [NNReal.coe_one]; show t₀ ≤ 1; linarith)) hX2 hy0 hmax hnC
    (by rw [hr]; linarith)
    (by rw [hKdef, hr]; linarith) hR0 hcheb hgap hb.le hN hW
  have := hbad.trans hbound
  linarith

/-- (iv) ⇒ (i): if some coefficients `a, b > 0` give the clock coupling for every `B > 0`, then
`v > 0`. Since `v ≠ 0` for an admissible table, this is Lemma 22(b) at `B = 1`. -/
theorem drift_pos_of_clock_coupling (F : Table) (hF : F.Admissible)
    (h : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ B : ℝ, 0 < B → F.ClockCoupling a b B) : 0 < F.v := by
  obtain ⟨a, b, ha, hb, hB⟩ := h
  rcases lt_or_gt_of_ne (F.drift_ne_zero hF) with hv | hv
  · exact absurd (hB 1 one_pos) (F.not_clockCoupling_of_drift_neg hF hv ha hb)
  · exact hv

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
