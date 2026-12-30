/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.SmoothAverage
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.SmoothCompare

/-!
# Gaussian comparison for compactly supported tests
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The cost of integrating a pointwise kernel estimate on a ball. -/
theorem smooth_compact {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε b : ℝ} (hε : 0 ≤ ε) (hb : 1 ≤ b)
    (h : ∀ t, ‖charFun P t - charFun Q t‖ ≤ ε * (1+‖t‖)^3)
    (g : E → ℝ) (hg : ∀ x, |g x| ≤ 1) (hl : LipschitzWith 1 g)
    (hz : ∀ x, b ≤ ‖x‖ → g x = 0) :
    ((∫ x, g x ∂Q) - ∫ x, g x ∂P) * (∫ y : E, smoothKernel y) ≤
      2 * (∫ y : E, ‖y‖ * smoothKernel y) / b +
      ε * b^(3+2*Module.finrank ℝ E) * (∫ t : E, (1+‖t‖)^3 ∂stdGaussian E) *
        volume.real (Metric.ball (0:E) 1) := by
  have hb0 : 0 < b := by linarith
  let B := Metric.ball (0:E) (b^2)
  have : IsFiniteMeasure (volume.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let A := fun (M : Measure E) y => g (b⁻¹ • y) * ∫ x, smoothKernel (b • x - y) ∂M
  have hi (M : Measure E) [IsProbabilityMeasure M] :
      Integrable (A M) (volume.restrict B) := by
    refine Integrable.of_bound ((hl.continuous.measurable.comp
      (measurable_const.smul measurable_id)).mul (smoothKernel_meas M b) |>.aestronglyMeasurable)
        1 (ae_of_all _ fun y => ?_)
    unfold A
    rw [norm_mul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hg _)).trans ?_
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x => ?_)).trans (by simp)
    rw [smoothKernel,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  have hh : |(∫ y, A Q y ∂volume.restrict B) - ∫ y, A P y ∂volume.restrict B| ≤
      ε * b^3 * (∫ t : E, (1+‖t‖)^3 ∂stdGaussian E) * (volume.restrict B).real Set.univ := by
    rw [← integral_sub (hi Q) (hi P),← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun y => ?_)
    unfold A
    rw [← mul_sub,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans (smoothKernel_compare hε hb h y)
  have hv : (volume.restrict B).real Set.univ =
      (b^2)^(Module.finrank ℝ E) * volume.real (Metric.ball (0:E) 1) := by
    rw [measureReal_def,Measure.restrict_apply_univ,
      Measure.addHaar_ball_of_pos volume 0 (show 0 < b^2 by positivity),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [hv] at hh
  have hp := (abs_le.mp (smooth_ball P hb0 g hg hl hz)).2
  have hq := (abs_le.mp (smooth_ball Q hb0 g hg hl hz)).1
  rw [pow_add,pow_mul,mul_div_assoc]
  dsimp only [A,B] at hh
  linarith only [hp,hq,(abs_le.mp hh).2]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
