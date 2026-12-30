/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ClockUnique

/-!
# Centering the clock at a polylogarithmic floor
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Absorb the logarithmic centering error by reducing the power saving. -/
theorem clock_slack {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ c ∧ ∀ᶠ L : ℝ in atTop,
      L^((1:ℝ)/2-c) + A * Real.log L ≤ L^((1:ℝ)/2-d) := by
  let d := min (c/2) (1/4)
  have hd : d < c := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have he : 0 < (1:ℝ)/2-d := by linarith [show d ≤ 1/4 from min_le_right _ _]
  refine ⟨d,by unfold d; positivity,hd.le,?_⟩
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hd)).eventually_ge_atTop 2,
    ((isLittleO_log_rpow_atTop he).const_mul_left A).bound (by norm_num : (0:ℝ) < 1/2),
    eventually_gt_atTop 1] with L h1 h2 hl
  have h0 : 0 < L := by linarith
  simp only [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < L^((1:ℝ)/2-d))] at h2
  have hh := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L^((1:ℝ)/2-c))
  rw [← Real.rpow_add h0,show (1:ℝ)/2-c+(c-d) = 1/2-d by ring] at hh
  linarith [le_abs_self (A * Real.log L)]

theorem clock_center {v B X t : ℝ} (hv : 0 < v) (hB : 0 < B) (hX : 1 < X)
    (hL : 1 ≤ Real.log X) (ht : t ≤ 1) :
    |Real.log (X / max (Real.log X ^ B) (X ^ (1-t))) / v - 1/v*t*Real.log X| ≤
      B/v*Real.log (Real.log X) := by
  have hx := zero_lt_one.trans hX
  have hl := Real.log_pos hX
  have hb := mul_nonneg hB.le (Real.log_nonneg hL)
  have hc := mul_nonneg (sub_nonneg.mpr ht) hl.le
  rw [Real.log_div hx.ne' (by positivity)]
  rcases le_total (Real.log X ^ B) (X ^ (1-t)) with he|he
  · rw [max_eq_right he,Real.log_rpow hx,
      show (Real.log X - (1-t)*Real.log X)/v - 1/v*t*Real.log X = 0 by ring, abs_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg hL)
  · have hh := Real.log_le_log (by positivity) he
    rw [Real.log_rpow hx,Real.log_rpow hl] at hh
    rw [max_eq_left he,Real.log_rpow hl,abs_le]
    constructor <;> field_simp <;> nlinarith

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
