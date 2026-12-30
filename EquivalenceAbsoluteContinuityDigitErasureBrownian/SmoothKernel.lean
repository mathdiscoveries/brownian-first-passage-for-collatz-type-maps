/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PhaseRemove
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# A Gaussian kernel from the standard Gaussian characteristic function
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Unnormalized standard Gaussian kernel. We integrate it in coordinates
scaled by the smoothing radius. -/
noncomputable def smoothKernel (x : E) := Real.exp (-‖x‖^2 / 2)

theorem smoothKernel_char (x : E) :
    (smoothKernel x : ℂ) = ∫ t, unitPhase ⟪x,t⟫ ∂stdGaussian E := by
  have h := charFun_stdGaussian x
  rw [charFun_apply] at h
  simp only [smoothKernel,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg,
    Complex.ofReal_pow,Complex.ofReal_ofNat,unitPhase,real_inner_comm _ x,mul_comm Complex.I]
  exact h.symm

theorem smoothKernel_swap (P : Measure E) [IsProbabilityMeasure P] (b : ℝ) (y : E) :
    Complex.ofReal (∫ x, smoothKernel (b • x - y) ∂P) =
      ∫ t, charFun P (b • t) * unitPhase (-⟪y,t⟫) ∂stdGaussian E := by
  have hi : Integrable (Function.uncurry (fun x t : E => unitPhase ⟪b • x - y,t⟫))
      (P.prod (stdGaussian E)) := by
    refine Integrable.of_bound (by unfold Function.uncurry unitPhase; fun_prop)
      1 (ae_of_all _ fun z => (norm_unitPhase _).le)
  rw [← integral_complex_ofReal]
  simp_rw [smoothKernel_char]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [charFun_apply,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_right,sub_eq_add_neg,unitPhase_add]
  simp only [unitPhase,mul_comm Complex.I]

theorem smoothKernel_meas (P : Measure E) [IsProbabilityMeasure P] (b : ℝ) :
    Measurable (fun y => ∫ x, smoothKernel (b • x - y) ∂P) := by
  have hm : StronglyMeasurable
      (Function.uncurry (fun y x : E => smoothKernel (b • x - y))) := by
    unfold Function.uncurry smoothKernel
    fun_prop
  exact (hm.integral_prod_right' (ν := P)).measurable

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
