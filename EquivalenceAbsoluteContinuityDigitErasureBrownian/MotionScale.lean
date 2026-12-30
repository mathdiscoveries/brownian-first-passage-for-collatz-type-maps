/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MotionData

/-!
# Unit-time Brownian scaling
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

/-- Unit-time path from a motion parametrized by log distance. -/
noncomputable def unitMotion (X : ℝ → Ω → EuclideanSpace ℝ ι) (L : ℝ)
    (t : unitInterval) (ω : Ω) := (Real.sqrt L)⁻¹ • X (L * t) ω

omit [IsProbabilityMeasure P] in
theorem MotionData.unit (h : MotionData X (motionCov S) P) {L : ℝ} (hl : 0 < L) :
    IsBrownianCov (unitMotion X L) S P where
  gaussian := (h.gaussian.comp_right (fun t : unitInterval => L * t)).smul
    (fun _ => (Real.sqrt L)⁻¹)
  zero := ae_of_all _ fun ω => by simp [unitMotion,h.zero]
  cont := ae_of_all _ fun ω => (continuous_const (y := (Real.sqrt L)⁻¹)).smul
    ((h.cont ω).comp ((continuous_const (y := L)).mul (continuous_subtype_val (p := fun x : ℝ => x ∈ Set.Icc 0 1))))
  mean t i := by simp [unitMotion,integral_const_mul,h.mean]
  cov s t i j := by
    have he : max (min (L * (s:ℝ)) (L * (t:ℝ))) 0 = L * min (s:ℝ) (t:ℝ) := by
      rw [← mul_min_of_nonneg _ _ hl.le,max_eq_left (mul_nonneg hl.le (le_min s.2.1 t.2.1))]
    simp only [unitMotion,PiLp.smul_apply,smul_eq_mul,mul_mul_mul_comm (Real.sqrt L)⁻¹ _
      (Real.sqrt L)⁻¹ _,integral_const_mul,h.cov,motionCov,he,← mul_inv,Real.mul_self_sqrt hl.le]
    field_simp

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
