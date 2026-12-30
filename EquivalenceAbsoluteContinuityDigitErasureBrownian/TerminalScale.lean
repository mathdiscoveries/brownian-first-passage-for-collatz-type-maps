/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.LocalScale

/-!
# Scale and prefix lengths for short terminal data
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Throughout the window of (5.1), the time covers both prefix lengths in
(5.2), and a period for the density fits under Y. -/
theorem terminal_scale (hF : F.Admissible) (hv : 0 < F.v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ Δ : ℝ in atTop, ∀ R : ℝ, Δ ≤ κ * R →
    ∀ m : ℕ, (m : ℝ) ≤ 2 * Δ^((3:ℝ)/10) →
    ∀ n : ℕ, |(n:ℝ) - Δ/F.v| ≤ Real.sqrt Δ * Real.log Δ →
      ⌊δ * m⌋₊ < n ∧ ⌈2 * (m:ℝ)/F.mu⌉₊ ≤ n ∧ m ≤ n * F.dstar ∧
      (F.q : ℝ)^(n * F.dstar) ≤ Real.exp (R-Δ) ∧ (n : ℝ) ≤ 2 / F.v * Δ := by
  have hu := F.mu_pos hF
  have hq := F.log_q_pos hF
  obtain ⟨j,hj⟩ := F.exists_d_pos hF
  have hd : 1 ≤ F.dstar := hj.trans_le (le_sup (f := F.d) (mem_univ j))
  let A := 2 * δ + 4 / F.mu + 3
  let B := 1 + (2 / F.v) * F.dstar * Real.log F.q
  have hB : 0 < B := by unfold B; positivity
  refine ⟨1/B,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0, local_margin (2*F.v) 0 (by positivity),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/10)).eventually
      (eventually_ge_atTop (A * (2*F.v)))] with Δ hΔ hw hA
  intro R hR m hm n hn
  have h1 := (abs_le.mp hn).1
  have h2 := (abs_le.mp hn).2
  have h3 := hw.2
  have h4 := div_mul_cancel₀ Δ hv.ne'
  have hlow : Δ ≤ (n : ℝ) * (2*F.v) := by
    linarith [mul_le_mul_of_nonneg_right h1 hv.le]
  have hupp : (n : ℝ) ≤ 2 / F.v * Δ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hv]
    linarith [mul_le_mul_of_nonneg_right h2 hv.le]
  let D := Δ ^ ((3 : ℝ)/10)
  have hD : 0 < D := by unfold D; positivity
  have hsmall : A * D ≤ (n : ℝ) := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < 2 * F.v)).mp
    refine le_trans ?_ hlow
    calc
      _ = (A * (2*F.v)) * D := by ring
      _ ≤ Δ ^ ((7:ℝ)/10) * D := by gcongr
      _ = Δ := by
        unfold D
        rw [← Real.rpow_add hΔ,show (7:ℝ)/10+3/10=1 by norm_num,Real.rpow_one]
  unfold A at hsmall
  change (m : ℝ) ≤ 2 * D at hm
  have hδD := mul_pos hδ hD
  have huD := mul_pos (by positivity : (0:ℝ) < 4/F.mu) hD
  refine ⟨?_,?_,?_,?_,hupp⟩
  · have he := Nat.floor_le (by positivity : 0 ≤ δ * m)
    exact_mod_cast (show (⌊δ * m⌋₊ : ℝ) < (n:ℝ) by
      linarith [mul_le_mul_of_nonneg_left hm hδ.le])
  · apply Nat.ceil_le.mpr
    rw [← div_mul_eq_mul_div]
    rw [show 4/F.mu = 2 * (2/F.mu) by ring] at hsmall
    linarith [mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 2/F.mu)]
  · have hmn : (m:ℝ) ≤ n := by linarith
    exact (Nat.cast_le.mp hmn).trans (Nat.le_mul_of_pos_right n hd)
  · have hq0 : (0 : ℝ) < F.q := by have := hF.two_le_q; positivity
    rw [← Real.exp_log (pow_pos hq0 _), Real.log_pow, Real.exp_le_exp, Nat.cast_mul]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hB] at hR
    unfold B at hR
    linarith [mul_le_mul_of_nonneg_right hupp
      (by positivity : 0 ≤ (F.dstar : ℝ) * Real.log F.q)]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
