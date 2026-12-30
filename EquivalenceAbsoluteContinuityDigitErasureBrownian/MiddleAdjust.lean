/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.SmoothRate

/-!
# Deterministic estimates for the retained length
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Compare the retained and passage scales with a common negative power. -/
theorem middle_adjust {v Δ n a : ℝ} (hv : 0 < v) (hΔ : 1 ≤ Δ) (ha : 0 < a)
    (hl : Δ/(4*v) ≤ n) (hu : n ≤ Δ/v)
    (he : Δ/v - n ≤ 4*Δ^((201:ℝ)/202)) :
    let r := Real.sqrt v * Real.sqrt n / Real.sqrt Δ
    let c := min a (1/202)
    0 ≤ r ∧ r ≤ 1 ∧ 1-r ≤ 4*v * Δ^(-c) ∧
      (Real.sqrt Δ)⁻¹ ≤ Δ^(-c) ∧ n^(-a) ≤ (4*v)^a * Δ^(-c) := by
  intro r c
  have h0 : 0 < Δ := by linarith
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hl
  have hs : r^2 = v*n/Δ := by
    unfold r
    rw [div_pow,mul_pow,Real.sq_sqrt h0.le,Real.sq_sqrt hv.le,
      Real.sq_sqrt hn.le]
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := by
    have : v*n/Δ ≤ 1 := (div_le_one h0).mpr (by linarith [(le_div_iff₀ hv).mp hu])
    nlinarith
  have hc : c ≤ 1/202 := min_le_right _ _
  refine ⟨hr,hr',?_,?_,?_⟩
  · have ht := mul_le_mul_of_nonneg_left he hv.le
    calc
      1-r ≤ 1-v*n/Δ := by rw [← hs]; nlinarith
      _ ≤ 4*v * Δ^(-(1/202:ℝ)) := by
        rw [show -(1/202:ℝ) = 201/202-1 by norm_num,Real.rpow_sub h0,Real.rpow_one,
          ← mul_div_assoc,le_div_iff₀ h0,sub_mul,div_mul_cancel₀ _ h0.ne']
        rw [mul_sub,mul_div_cancel₀ _ hv.ne'] at ht
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hΔ (neg_le_neg hc))
        (by positivity)
  · rw [Real.sqrt_eq_rpow,← Real.rpow_neg h0.le]
    exact Real.rpow_le_rpow_of_exponent_le hΔ (by linarith)
  · refine (Real.rpow_le_rpow_of_nonpos (by positivity) hl (neg_nonpos.mpr ha.le)).trans ?_
    rw [Real.div_rpow h0.le (by positivity),Real.rpow_neg (by positivity : 0 ≤ 4*v),
      div_inv_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hΔ
      (neg_le_neg (show c ≤ a from min_le_left _ _))) (by positivity)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
