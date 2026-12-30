/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PhaseRemove
public import Mathlib.Probability.Independence.Integration

/-!
# Separating the first window from two successively shorter tails
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem phase_indep {x y : Ω → ℝ} (hi : IndepFun x y P) :
    (∫ u, (x u : ℂ) * unitPhase (y u) ∂P) =
      (↑(∫ u, x u ∂P) : ℂ) * ∫ u, unitPhase (y u) ∂P := by
  have hm : Measurable unitPhase := by unfold unitPhase; fun_prop
  have h := hi.comp Complex.measurable_ofReal hm
  rw [← integral_complex_ofReal]
  exact h.integral_fun_mul_eq_mul_integral
    (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable

/-- Integrate the Taylor comparison after separating the two tails. -/
theorem phase_expand {x y z w : Ω → ℝ} {r d : ℝ}
    (hb : ∀ u, |x u| + |y u| + |z u| ≤ r) (hr : r ≤ 1)
    (hi : IndepFun x (fun u => z u + w u) P)
    (hj : IndepFun (fun u => x u ^ 2/2 + x u*y u) w P)
    (hx : (∫ u, x u ∂P) = 0)
    (hd : (∫ u, (x u^2/2+x u*y u) ∂P) = d) :
    ‖(∫ u, unitPhase ((x u+y u)+(z u+w u)) ∂P) -
      (∫ u, unitPhase (y u+(z u+w u)) ∂P) +
      (d:ℂ) * (∫ u, unitPhase (w u) ∂P)‖ ≤ (2 * Real.exp 1 + 2) * r^3 := by
  rw [integral_add (.of_finite) (.of_finite)] at hd
  have h := norm_integral_le_of_norm_le_const (μ := P)
    (ae_of_all P fun u => phase_remove (w u) (hb u) hr)
  simp only [integral_add (.of_finite) (.of_finite),
    integral_sub (.of_finite) (.of_finite), mul_assoc Complex.I, integral_const_mul,
    phase_indep P hi,phase_indep P hj,hx,hd,Complex.ofReal_zero,zero_mul,mul_zero,sub_zero,
    probReal_univ,mul_one] at h
  exact h

theorem phase_short_diff (x y w : Ω → ℝ) {r : ℝ} (h : ∀ u, |x u| + |y u| ≤ r) :
    ‖(∫ u, unitPhase (x u+(y u+w u)) ∂P) - ∫ u, unitPhase (w u) ∂P‖ ≤ r := by
  rw [← integral_sub (.of_finite) (.of_finite)]
  refine (norm_integral_le_of_norm_le_const (C := r) (ae_of_all _ fun u => ?_)).trans ?_
  · rw [← add_assoc]
    exact (unitPhase_diff _ _).trans ((abs_add_le ..).trans (h u))
  · simp

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
