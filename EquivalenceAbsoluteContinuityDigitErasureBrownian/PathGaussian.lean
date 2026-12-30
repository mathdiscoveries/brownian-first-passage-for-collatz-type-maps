/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BrownProduct

/-!
# Uniqueness of finite Gaussian restrictions
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
open scoped ProbabilityTheory
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Compare the finite restrictions of scalar processes, including
degenerate laws, via the Gaussian measure on Euclidean space. -/
theorem gaussian_restrict_eq {T : Type} {X : T → Ω → ℝ} {Y : T → Ω' → ℝ}
    (hx : IsGaussianProcess X P) (hy : IsGaussianProcess Y Q)
    (hm : ∀ t, (∫ ω, X t ω ∂P) = ∫ ω, Y t ω ∂Q)
    (hc : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; Q]) (I : Finset T) :
    P.map (fun ω => I.restrict (X · ω)) = Q.map (fun ω => I.restrict (Y · ω)) := by
  apply (MeasurableEquiv.toLp 2 (_ → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
  have := (hx.hasGaussianLaw I).isGaussian_map
  have := (hy.hasGaussianLaw I).isGaussian_map
  apply IsGaussian.ext
  · rw [integral_map,integral_map,integral_map,integral_map]
    · simp only [id_eq]
      rw [ContinuousLinearEquiv.integral_comp_comm,ContinuousLinearEquiv.integral_comp_comm]
      congr 1
      ext i
      rw [eval_integral,eval_integral]
      · exact hm i
      · exact fun _ => (hy.hasGaussianLaw_eval _).integrable
      · exact fun _ => (hx.hasGaussianLaw_eval _).integrable
    any_goals fun_prop
    all_goals first | exact (hx.hasGaussianLaw I).aemeasurable | exact (hy.hasGaussianLaw I).aemeasurable
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun x ↦ ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [PiLp.coe_symm_continuousLinearEquiv,covarianceBilin_apply_pi,covarianceBilin_apply_pi]
    · congrm ∑ i, ∑ j, _ * ?_
      rw [covariance_map,covariance_map]
      · exact hc i j
      any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
      all_goals first | exact (hx.hasGaussianLaw I).aemeasurable | exact (hy.hasGaussianLaw I).aemeasurable
    · exact fun i => ((hy.hasGaussianLaw I).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two
    · exact fun i => ((hx.hasGaussianLaw I).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
