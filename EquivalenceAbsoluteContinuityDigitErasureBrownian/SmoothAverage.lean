/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.SmoothVolume

/-!
# Compactly supported Lipschitz tests against a Gaussian average
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Approximation of one test value by its Gaussian average. -/
theorem smooth_error {b : ℝ} (hb : 0 < b) (g : E → ℝ)
    (hg : ∀ x, |g x| ≤ 1) (hl : LipschitzWith 1 g) (x : E) :
    |(∫ y, g (b⁻¹ • y) * smoothKernel (b • x - y)) -
      g x * (∫ y : E, smoothKernel y)| ≤
        (∫ y : E, ‖y‖ * smoothKernel y) / b := by
  have hi := smoothKernel_integrable.comp_sub_left (b • x)
  have hj : Integrable (fun y => g (b⁻¹ • y) * smoothKernel (b • x - y)) := by
    refine hi.mono' (by have := hl.continuous; unfold smoothKernel; fun_prop) (ae_of_all _ fun y => ?_)
    rw [norm_mul,Real.norm_eq_abs,smoothKernel,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hg _)
  rw [← integral_sub_left_eq_self smoothKernel volume (b • x),← integral_const_mul,
    ← integral_sub hj (hi.const_mul _),← integral_sub_left_eq_self
      (fun y => ‖y‖ * smoothKernel y) volume (b • x),← integral_div,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((smoothKernel_norm.comp_sub_left (b • x)).div_const b)
    (ae_of_all _ fun y => ?_)
  rw [← sub_mul,norm_mul,smoothKernel,Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h := hl.dist_le_mul (b⁻¹ • y) x
  simp only [NNReal.coe_one,one_mul,dist_eq_norm] at h
  refine h.trans (le_of_eq ?_)
  rw [← norm_neg,neg_sub,show x - b⁻¹ • y = b⁻¹ • (b • x - y) by
    rw [smul_sub,inv_smul_smul₀ hb.ne'],norm_smul,Real.norm_of_nonneg (by positivity :
      0 ≤ b⁻¹),div_eq_inv_mul]

theorem smooth_ball (P : Measure E) [IsProbabilityMeasure P] {b : ℝ} (hb : 0 < b)
    (g : E → ℝ) (hg : ∀ x, |g x| ≤ 1) (hl : LipschitzWith 1 g)
    (hz : ∀ x, b ≤ ‖x‖ → g x = 0) :
    |(∫ y, g (b⁻¹ • y) * (∫ x, smoothKernel (b • x - y) ∂P) ∂volume.restrict (Metric.ball (0:E) (b^2))) -
      (∫ x, g x ∂P) * (∫ y : E, smoothKernel y)| ≤
      (∫ y : E, ‖y‖ * smoothKernel y) / b := by
  let B := Metric.ball (0:E) (b^2)
  have hB : MeasurableSet B := measurableSet_ball
  have : IsFiniteMeasure (volume.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hc := hl.continuous
  have hi : Integrable (Function.uncurry
      (fun y x : E => g (b⁻¹ • y) * smoothKernel (b • x - y)))
      ((volume.restrict B).prod P) := by
    refine Integrable.of_bound (by unfold Function.uncurry smoothKernel; fun_prop)
      1 (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry,norm_mul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans (by
      rw [smoothKernel,abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  have he (x : E) :
      (∫ y, g (b⁻¹ • y) * smoothKernel (b • x - y) ∂volume.restrict B) =
      ∫ y, g (b⁻¹ • y) * smoothKernel (b • x - y) := by
    rw [← integral_indicator hB]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ B
    · exact Set.indicator_of_mem hy _
    rw [Set.indicator_of_notMem hy]
    have hy' : b^2 ≤ ‖y‖ := by simpa [B] using hy
    dsimp only
    rw [hz (b⁻¹ • y) (by rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ b⁻¹),
      le_inv_mul_iff₀ hb]; exact (sq b).symm.le.trans hy'), zero_mul]
  have hj : Integrable (fun x => ∫ y, g (b⁻¹ • y) * smoothKernel (b • x - y)
      ∂volume.restrict B) P := hi.integral_prod_right
  simp_rw [← integral_const_mul (g _)]
  rw [integral_integral_swap hi,← integral_mul_const,← integral_sub hj
    ((Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun x => hg x)).mul_const _),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := (∫ y : E, ‖y‖ * smoothKernel y) / b) (ae_of_all _ fun x => ?_)).trans (by simp)
  rw [Real.norm_eq_abs,he]
  exact smooth_error hb g hg hl x

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
