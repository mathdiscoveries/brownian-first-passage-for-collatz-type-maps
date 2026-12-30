/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MotionData
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BrownExistence

/-!
# Brownian motion with rank at most one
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

/-- One column in a factorization of the covariance matrix. -/
theorem motion_line (u : EuclideanSpace ℝ ι) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ ι),
      IsProbabilityMeasure P ∧
      MotionData X (fun s t i j => max (min s t) 0 * (u i * u j)) P := by
  let G := fun t : ℝ => brownian t.toNNReal
  let V := fun t ω => (G t ω - brownian 0 ω) • u
  have h := isBrownianReal_brownian.toIsPreBrownianReal
  have he (t) : V t =ᵐ[gaussianLimit] (fun ω => G t ω • u) := by
    filter_upwards [h.eval_zero_ae_eq_zero] with ω hw
    simp [V,hw]
  have hg : IsGaussianProcess G gaussianLimit := h.isGaussianProcess.comp_right _
  refine ⟨ℝ≥0 → ℝ,inferInstance,gaussianLimit,V,hg.isProbabilityMeasure,?_⟩
  constructor
  · exact (hg.comp_left (fun _ => (ContinuousLinearMap.id ℝ ℝ).smulRight u)).congr
      (fun t => (he t).symm)
  · intro t
    exact ((measurable_brownian _).sub (measurable_brownian _)).smul_const u
  · intro ω
    simp [V,G]
  · intro ω
    exact (((continuous_brownian ω).comp (show Continuous Real.toNNReal by fun_prop)).sub continuous_const).smul
      continuous_const
  · intro t i
    refine (integral_congr_ae (g := fun ω => G t ω * u i) ?_).trans ?_
    · filter_upwards [he t] with ω hw
      simp [hw]
    rw [integral_mul_const,h.integral_eval t.toNNReal,zero_mul]
  · intro s t i j
    have hm := h.covariance_eval s.toNNReal t.toNNReal
    rw [covariance_eq_sub (hg.hasGaussianLaw_eval s).memLp_two
      (hg.hasGaussianLaw_eval t).memLp_two] at hm
    simp only [G,h.integral_eval,zero_mul,sub_zero] at hm
    refine (integral_congr_ae (g := fun ω => (G s ω * G t ω) * (u i * u j)) ?_).trans ?_
    · filter_upwards [he s,he t] with ω hs ht
      simp only [hs,ht,PiLp.smul_apply,smul_eq_mul]
      ring
    rw [integral_mul_const]
    congr 1
    refine hm.trans ?_
    change min (max s 0) (max t 0) = max (min s t) 0
    grind

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
