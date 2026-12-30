/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MotionFernique
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MotionColumns

/-!
# Uniform Brownian segment bounds
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
open scoped NNReal ProbabilityTheory
variable {ι Ω Ξ : Type} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {X : ℝ → Ω → EuclideanSpace ℝ ι} {Y : ℝ → Ξ → EuclideanSpace ℝ ι}
  {C D : ℝ → ℝ → ι → ι → ℝ} {S : Matrix ι ι ℝ}

/-- The same cutoff works at every segment length, including the final segment. -/
theorem motion_tail [DecidableEq ι] (hs : S.PosSemidef) :
    ∀ᶠ L : ℝ in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {X : ℝ → Ω → EuclideanSpace ℝ ι},
      MotionData X (motionCov S) P → ∀ l : ℝ, 0 < l →
      P.real {ω | ∃ t : ℝ, 0 ≤ t ∧ t ≤ l ∧ Real.sqrt l * Real.log L < ‖X t ω‖} ≤ L⁻¹ := by
  obtain ⟨Ξ,m,Q,Y,hq,g⟩ := motion_exists hs
  obtain ⟨c,hc,hi⟩ := motion_fernique g
  let μ := Q.map (fun ω => decodePath (fun t => unitMotion Y 1 t ω))
  let f := fun z : C(unitInterval, EuclideanSpace ℝ ι) => Real.exp (c*‖z‖^2)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (2/c),
    eventually_ge_atTop (∫ z, f z ∂μ),eventually_ge_atTop 1] with L hlog hL h1
  intro Ω mΩ P hp X h l hl
  have hL' := zero_lt_one.trans_le h1
  have hg := h.unit hl
  let Z := fun ω => decodePath (fun t => unitMotion X l t ω)
  have hm : Measurable Z := measurable_decodePath.comp (Measurable.of_eval fun t =>
    (show Measurable (fun _ : Ω => (Real.sqrt l)⁻¹) from measurable_const).smul (h.meas (l*t)))
  have he : P.map Z = μ := (decoded_law hg (g.unit zero_lt_one)).map_eq
  have hi' : Integrable f μ := hi
  have ha : Integrable (fun z => f z / L^2) μ := hi'.div_const _
  let A := {z : C(unitInterval, EuclideanSpace ℝ ι) | Real.log L < ‖z‖}
  have hb : μ.real A ≤ L⁻¹ := by
    have hA : μ A ≤ ENNReal.ofReal (∫ z, f z / L^2 ∂μ) := by
      apply ha.measure_le_integral (ae_of_all _ (fun z => by change 0 ≤ f z / L^2; unfold f; positivity))
      intro z hz
      change Real.log L < ‖z‖ at hz
      rw [le_div_iff₀ (by positivity),one_mul]
      change L^2 ≤ Real.exp _
      rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
      norm_num
      have hlog' := (div_le_iff₀ hc).mp hlog
      nlinarith [mul_le_mul_of_nonneg_right hlog' (Real.log_nonneg h1),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg h1) hz.le 2) hc.le]
    rw [integral_div] at hA
    have hn : 0 ≤ ∫ z, f z ∂μ := integral_nonneg fun z => (Real.exp_pos _).le
    have hB := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA
    rw [ENNReal.toReal_ofReal (by positivity)] at hB
    exact hB.trans ((div_le_div_of_nonneg_right hL (by positivity)).trans (by field_simp; exact le_rfl))
  rw [← he,map_measureReal_apply hm (isOpen_lt continuous_const continuous_norm).measurableSet] at hb
  refine (measureReal_mono ?_).trans hb
  rintro ω ⟨t,ht,ht',hts⟩
  let u : unitInterval := ⟨t/l,div_nonneg ht hl.le,(div_le_one hl).mpr ht'⟩
  have hct : Continuous (fun s => unitMotion X l s ω) :=
    (continuous_const (y := (Real.sqrt l)⁻¹)).smul ((h.cont ω).comp
      ((continuous_const (y := l)).mul (continuous_subtype_val (p := fun x : ℝ => x ∈ Set.Icc 0 1))))
  change Real.log L < ‖Z ω‖
  apply lt_of_lt_of_le _ ((Z ω).norm_coe_le_norm u)
  unfold Z
  rw [decodePath_eq hct]
  change Real.log L < ‖(Real.sqrt l)⁻¹ • X (l*(u:ℝ)) ω‖
  rw [show l*(u:ℝ) = t from mul_div_cancel₀ t hl.ne',
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity), ← div_eq_inv_mul]
  exact (lt_div_iff₀ (by positivity)).mpr ((mul_comm ..).trans_lt hts)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
