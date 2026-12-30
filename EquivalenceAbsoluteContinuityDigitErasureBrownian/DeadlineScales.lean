/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.DeadlineStep

/-!
# Summing the errors in the deadline comparison
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Sum the errors while halving log source size down to the base range. -/
theorem halve_scales {r c P D : ℝ} (hr : 2 ≤ r) (hc : 0 < c) (hD : 0 < D)
    (f : ℝ → ℝ) (base : ∀ R : ℝ, 2 ≤ R → R ≤ 2*r → f R ≤ P)
    (step : ∀ R : ℝ, r ≤ R → f (2*R) ≤ f R + D * R ^ (-c))
    {R : ℝ} (hR : 2 ≤ R) : f R ≤ P + D/(1-(2:ℝ)^(-c)) * r ^ (-c) := by
  have hr0 : 0 < r := by linarith
  have hp := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num : (1:ℝ) < 2) (neg_lt_zero.mpr hc))
  let E := D/(1-(2:ℝ)^(-c))
  have hE : 0 < E := div_pos hD hp
  have he : D + E * (2:ℝ)^(-c) = E := by
    have : E * (1-(2:ℝ)^(-c)) = D := div_mul_cancel₀ _ hp.ne'
    linarith
  by_cases h : R < r
  · exact (base R hR (by linarith)).trans (le_add_of_nonneg_right (by positivity))
  have hh : r ≤ R := le_of_not_gt h
  clear h
  suffices h : f R + E * R ^ (-c) ≤ P + E * r ^ (-c) from
    (le_add_of_nonneg_right (by have : 0 < R := by linarith
                                positivity : 0 ≤ E * R ^ (-c))).trans h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (R/r) (by norm_num : (1:ℝ) < 2)
  have hb := (div_lt_iff₀ hr0).mp hn
  clear hn
  induction n generalizing R with
  | zero => simp only [pow_zero,one_mul] at hb; linarith
  | succ n ih =>
    by_cases h : R ≤ 2*r
    · exact add_le_add (base _ hR h) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr0 hh (neg_nonpos.mpr hc.le)) hE.le)
    have ha : r ≤ R/2 := by linarith
    rw [pow_succ] at hb
    have hu := ih (R := R/2) (by linarith) ha (by linarith)
    have hs := step _ ha
    have ht : R ^ (-c) = (2:ℝ)^(-c) * (R/2)^(-c) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith : 0 ≤ R/2),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hs
    rw [ht]
    linarith [congrArg (· * (R/2)^(-c)) he]

/-- Pay the cubic cost from a sixth of the power saving in the record bound. -/
theorem base_miss {A K d y R : ℝ} (hA : 0 < A) (hK : 0 < K) (hy : 0 < y)
    (hR : 2 ≤ R) (hr : R ≤ 2 * y^(d/6))
    (hb : F.miss (Real.exp R) y (A*R) ≤ K * R^3 * y ^ (-d)) :
    F.miss (Real.exp R) y (2*A*R) ≤ 8*K * y ^ (-(d/2)) := by
  have hR0 : 0 < R := by linarith
  refine (F.miss_anti (by linarith [Real.add_one_le_exp R] : 1 ≤ Real.exp R)
    (by nlinarith : A*R ≤ 2*A*R)).trans (hb.trans ?_)
  calc
    _ ≤ K * (2 * y^(d/6))^3 * y ^ (-d) := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hy.le, mul_assoc, mul_assoc,
        ← Real.rpow_add hy]
      push_cast
      rw [show d/6 * 3 + -d = -(d/2) by ring]
      ring

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
