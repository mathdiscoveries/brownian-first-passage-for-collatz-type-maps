/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.SmoothRate

/-!
# Contraction of the Gaussian comparison test
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem smooth_scale (Q : Measure E) [IsGaussian Q] {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    {f : E → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hl : LipschitzWith 1 f) :
    LipschitzWith 1 (fun x => f (a • x)) ∧
    (∫ x, f (a • x) ∂Q) - (∫ x, f x ∂Q) ≤ (1-a) * ∫ x, ‖x‖ ∂Q := by
  have hi : Integrable (fun x : E => ‖x‖) Q :=
    (show Integrable id Q from IsGaussian.integrable_id).norm
  have h (x y : E) : |f x - f y| ≤ ‖x-y‖ := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm,Real.norm_eq_abs] using hl.dist_le_mul x y
  have hb (x) : ‖f x‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (hf x).1]; exact (hf x).2
  have h1 : Integrable (fun x => f (a • x)) Q :=
    Integrable.of_bound (by have := hl.continuous; fun_prop) 1 (ae_of_all _ fun _ => hb _)
  have h2 : Integrable f Q := Integrable.of_bound hl.continuous.aestronglyMeasurable
    1 (ae_of_all _ fun _ => hb _)
  constructor
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm]
    refine (h _ _).trans ?_
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg ha]
    exact mul_le_of_le_one_left (norm_nonneg _) ha'
  rw [← integral_sub h1 h2,← integral_const_mul]
  refine integral_mono (h1.sub h2) (hi.const_mul _) fun x => ?_
  refine (le_abs_self _).trans ((h _ _).trans ?_)
  rw [← norm_neg,neg_sub,show x-a • x = (1-a) • x by rw [sub_smul,one_smul],
    norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ha')]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
