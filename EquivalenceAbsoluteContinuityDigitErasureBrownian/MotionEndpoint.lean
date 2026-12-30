/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MotionScale

/-!
# The law of the standardized endpoint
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

/-- Identify the endpoint law in the normalization used in the shell estimate. -/
theorem unit_endpoint [DecidableEq ι] {G : unitInterval → Ω → EuclideanSpace ℝ ι}
    (h : IsBrownianCov G S P) (hs : S.PosSemidef) :
    P.map (G 1) = multivariateGaussian 0 S := by
  have hg := h.gaussian.hasGaussianLaw_eval 1
  have := hg.isGaussian_map
  let U := fun i ω => G 1 ω i
  have hu (i) : HasGaussianLaw (U i) P := hg.map (PiLp.proj 2 (fun _ => ℝ) i)
  have hc (i j) : cov[U i,U j; P] = S i j := by
    rw [covariance_eq_sub (hu i).memLp_two (hu j).memLp_two]
    simp [U,h.mean,h.cov]
  apply IsGaussian.ext
  · rw [integral_id_multivariateGaussian',integral_map hg.aemeasurable (by fun_prop)]
    change (∫ ω, G 1 ω ∂P) = 0
    ext i
    let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
    change L (∫ ω, G 1 ω ∂P) = 0
    rw [← L.integral_comp_comm hg.integrable]
    exact h.mean 1 i
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun x ↦ ?_
    simp only [ContinuousLinearMap.toBilinForm_apply,covarianceBilin_multivariateGaussian hs]
    refine (covarianceBilin_apply_pi (X := U) (fun i => (hu i).memLp_two) x x).trans ?_
    simp only [hc,Matrix.mulVec,dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem motion_endpoint [DecidableEq ι] (h : MotionData X (motionCov S) P)
    (hs : S.PosSemidef) {L : ℝ} (hl : 0 < L) :
    MeasurePreserving (fun ω => (Real.sqrt L)⁻¹ • X L ω) P (multivariateGaussian 0 S) := by
  refine ⟨(show Measurable (fun _ : Ω => (Real.sqrt L)⁻¹) from measurable_const).smul (h.meas L),?_⟩
  have he : unitMotion X L 1 = fun ω => (Real.sqrt L)⁻¹ • X L ω := by
    funext ω
    simp [unitMotion]
  rw [← he]
  exact unit_endpoint (h.unit hl) hs

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
