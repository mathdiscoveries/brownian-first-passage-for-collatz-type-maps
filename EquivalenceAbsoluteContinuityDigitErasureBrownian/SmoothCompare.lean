/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.SmoothKernel
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Comparing integrated Gaussian kernels
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem smoothMoment_integrable :
    Integrable (fun t : E => (1+‖t‖)^3) (stdGaussian E) := by
  have hm : MemLp (fun t : E => 1+‖t‖) 3 (stdGaussian E) :=
    (memLp_const (1:ℝ)).add (IsGaussian.memLp_id (stdGaussian E) 3 (by norm_num)).norm
  have hm' : MemLp (fun t : E => 1+‖t‖) (↑(3:ℕ)) (stdGaussian E) := by simpa using hm
  simpa only [show ∀ t : E, ‖1+‖t‖‖ = 1+‖t‖ from fun _ => Real.norm_of_nonneg (by positivity)] using
    hm'.integrable_norm_pow'

/-- Passing to the kernel loses a cubic power of the inverse smoothing radius. -/
theorem smoothKernel_compare {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε b : ℝ} (hε : 0 ≤ ε) (hb : 1 ≤ b)
    (h : ∀ t, ‖charFun P t - charFun Q t‖ ≤ ε * (1+‖t‖)^3) (y : E) :
    |(∫ x, smoothKernel (b • x - y) ∂P) - ∫ x, smoothKernel (b • x - y) ∂Q| ≤
      ε * b^3 * ∫ t : E, (1+‖t‖)^3 ∂stdGaussian E := by
  have hb0 : 0 ≤ b := by linarith
  have hi (M : Measure E) [IsProbabilityMeasure M] :
      Integrable (fun t => charFun M (b • t) * unitPhase (-⟪y,t⟫)) (stdGaussian E) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by unfold unitPhase; fun_prop)) 1 (ae_of_all _ fun t => ?_)
    rw [norm_mul,norm_unitPhase,mul_one]
    exact norm_charFun_le_one _
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
    smoothKernel_swap,smoothKernel_swap,← integral_sub (hi P) (hi Q),← integral_const_mul]
  refine norm_integral_le_of_norm_le (smoothMoment_integrable.const_mul _) (ae_of_all _ fun t => ?_)
  rw [← sub_mul,norm_mul,norm_unitPhase,mul_one,mul_assoc ε,← mul_pow]
  refine (h _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hε)
  rw [norm_smul,Real.norm_of_nonneg hb0]
  linarith

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
