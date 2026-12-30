/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Inspection

/-!
# Time available before the mean cutoff
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Place the next inspection before the mean cutoff. The slack also pays for the
possible loss from the initial sum being below its mean. -/
theorem window_slack {μ α h x : ℝ} (hμ : 0 < μ) (hα : 0 < α) (hh : 0 < h)
    (hv : μ * α < 1) (hx : μ * (h * x) < 1) :
    ∃ y ρ : ℝ, 0 < ρ ∧ x + ρ < y ∧ μ * (h * y) < 1 ∧
      h * (x + ρ) + α * (1 - (μ * (h * x) - ρ)) + ρ ≤ h * y := by
  let r := h * x + α * (1 - μ * (h * x))
  have hr : μ * r < 1 := by
    unfold r
    nlinarith only [mul_pos (sub_pos.mpr hv) (sub_pos.mpr hx)]
  obtain ⟨z, hz, hz'⟩ := exists_between ((lt_div_iff₀ hμ).mpr (by rwa [mul_comm] : r * μ < 1))
  let ρ := (z - r) / (h + α + 1)
  have hp : 0 < ρ := div_pos (sub_pos.mpr hz) (by positivity)
  have he : ρ * (h + α + 1) = z - r := div_mul_cancel₀ _ (by positivity)
  have hc : h * (x + ρ) + α * (1 - (μ * (h * x) - ρ)) + ρ ≤ z := by
    unfold r at he
    linarith
  refine ⟨z / h, ρ, hp, (lt_div_iff₀ hh).mpr ?_, ?_, ?_⟩
  · nlinarith only [hc, hp, mul_pos hα (show 0 < 1 - (μ * (h * x) - ρ) by linarith)]
  · rw [mul_div_cancel₀ _ hh.ne', mul_comm]
    exact (lt_div_iff₀ hμ).mp hz'
  · rwa [mul_div_cancel₀ _ hh.ne']

/-- Space for rounding the grid, skipping shallow triangles and inspecting new starts. -/
theorem window_space {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop, let t := Real.exp (1/4 * Real.log n);
      (κ * Real.log n + 1) * (⌈t ^ 2⌉₊ + (2 : ℝ)) + 1 < ρ * n ∧
      B + t ≤ ρ * n := by
  filter_upwards [eventually_gt_atTop 0, log_large 1,
    log_margin (by norm_num : (0 : ℝ) < 1/4) ((4 * (κ + 1) + 2 + B) / ρ)] with n hn hl hm
  let t := Real.exp (1/4 * Real.log n)
  have ht : 1 ≤ t := Real.one_le_exp_iff.mpr (by linarith)
  have ht' : 0 < t := by linarith
  have h2 : 1 ≤ t ^ 2 := one_le_pow₀ ht
  have h3 : 1 ≤ t ^ 3 := one_le_pow₀ ht
  have h4 : t ^ 4 = (n : ℝ) := by
    unfold t
    rw [← Real.exp_nat_mul, show (↑(4 : ℕ) : ℝ) * (1/4 * Real.log n) = Real.log n by push_cast; ring,
      Real.exp_log (by positivity)]
  rw [div_mul_eq_mul_div, div_le_iff₀ hρ] at hm
  change _ ≤ t * ρ at hm
  have htop : (4 * (κ * Real.log n + 1) + 2 + B) * t ^ 3 ≤ ρ * n := by
    calc
      _ ≤ (t * ρ) * t ^ 3 := by gcongr; nlinarith
      _ = _ := by rw [← h4]; ring
  constructor
  · have hceil : (⌈t ^ 2⌉₊ : ℝ) + 2 ≤ 4 * t ^ 3 := by
      nlinarith [Nat.ceil_lt_add_one (sq_nonneg t), pow_le_pow_right₀ ht (by decide : 2 ≤ 3)]
    have hpos : 0 ≤ κ * Real.log n + 1 := by nlinarith
    change (κ * Real.log n + 1) * ((⌈t ^ 2⌉₊ : ℝ) + 2) + 1 < _
    nlinarith only [htop, mul_le_mul_of_nonneg_left hceil hpos, h3, mul_nonneg hB (by positivity : 0 ≤ t ^ 3)]
  · have ht3 : t ≤ t ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left h2 ht'.le]
    change B + t ≤ _
    nlinarith only [htop, ht3, h3, mul_le_mul_of_nonneg_left h3 hB,
      mul_nonneg (show 0 ≤ κ * Real.log n by nlinarith) (show 0 ≤ t ^ 3 by positivity)]

/-- A bad pair cannot take longer to leave than the height allowed by its remaining digits. -/
theorem depth_bound (hF : F.Admissible) {ε : ℝ} {K n i s : ℕ} {N c : ℤ}
    (hε : 2 * ε * (F.p : ℝ) ^ K * (F.q : ℝ) ^ K < 1) (hc : ¬ (F.q : ℤ) ∣ c)
    (hi : i < n) (hb : F.BadN ε n c i s N) :
    ((F.topH N - s : ℕ) : ℝ) ≤ Real.log F.q / Real.log F.p * (n - (i : ℝ)) := by
  have hp : (1 : ℝ) < F.p := by exact_mod_cast F.hp
  have hq : (1 : ℝ) < F.q := by exact_mod_cast hF.two_le_q
  have hε' : ε ≤ 1 := by
    have : (1 : ℝ) ≤ (F.p : ℝ) ^ K * (F.q : ℝ) ^ K :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp.le) (one_le_pow₀ hq.le)
    nlinarith
  have ht := (F.pow_topH_lt (F.badN_ne_zero hc hi hb) hb).1
  have hu := ht.le.trans (mul_le_of_le_one_left (by positivity) hε')
  have hl := Real.log_le_log (by positivity) hu
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub hi.le] at hl
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos hp), mul_comm (Real.log _)]
  exact hl

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
