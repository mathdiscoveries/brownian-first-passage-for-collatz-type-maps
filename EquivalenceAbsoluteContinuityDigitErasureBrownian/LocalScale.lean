/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.LocalCrossing
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Lemma6
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.OneDigitRange
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Entrance

/-!
# Uniform choices of scales for Lemma 12
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- A common margin for the hitting-time error and the horizon. -/
theorem local_margin (v K : ℝ) (hv : 0 < v) :
    ∀ᶠ Δ : ℝ in atTop,
      let W := Real.sqrt Δ * Real.log Δ
      K ≤ W ∧ W * v ≤ Δ := by
  have ha := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).bound
    (inv_pos.mpr hv)
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop K), ha] with Δ hΔ hK hh
  have hL := Real.log_nonneg hΔ
  have hs := Real.sqrt_nonneg Δ
  have he := Real.sq_sqrt (by linarith : 0 ≤ Δ)
  have hs' : 1 ≤ Real.sqrt Δ := by nlinarith
  simp only [Real.norm_eq_abs, abs_of_nonneg hL, ← Real.sqrt_eq_rpow, abs_of_nonneg hs] at hh
  constructor
  · exact hK.trans (le_mul_of_one_le_left hL hs')
  · calc
      _ ≤ Real.sqrt Δ * (v⁻¹ * Real.sqrt Δ) * v := by gcongr
      _ = Δ := by field_simp; nlinarith

/-- Convert the Gaussian prefix error to any requested power of the distance. -/
theorem local_prefix_rate {c C ε M A : ℝ} (hc : 0 < c) (hC : 0 < C)
    (he : 0 < ε) (hM : 0 < M) (hA : 0 < A) :
    ∀ᶠ Δ : ℝ in atTop, ∀ n : ℕ, 0 < n → (n : ℝ) ≤ M * Δ →
      (n + 1 : ℝ) * (C * Real.exp (-c * (ε * (Real.sqrt Δ * Real.log Δ))^2 / n)) ≤
      (M + 1) * C * Δ ^ (-A) := by
  filter_upwards [eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop ((A+1)*M / (c*ε^2)))] with Δ hΔ hL
  intro n hn hu
  have hΔ0 : 0 < Δ := by linarith
  have h1 := (div_le_iff₀ (by positivity : 0 < c*ε^2)).mp hL
  have h2 := Real.log_pos hΔ
  have h3 := Real.sq_sqrt hΔ0.le
  have h4 : Real.exp (-c * (ε * (Real.sqrt Δ * Real.log Δ))^2 / n) ≤
      Δ ^ (-(A+1)) := by
    rw [neg_mul, neg_div]
    apply exp_neg_le_rpow_neg hΔ0
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < n)]
    calc
      _ ≤ (A+1) * Real.log Δ * (M * Δ) := by gcongr
      _ = ((A+1) * M) * (Real.log Δ * Δ) := by ring
      _ ≤ (Real.log Δ * (c * ε^2)) * (Real.log Δ * Δ) := by gcongr
      _ = _ := by rw [mul_pow ε, mul_pow (Real.sqrt Δ), h3]; ring
  calc
    _ ≤ ((M+1)*Δ) * (C * Δ ^ (-(A+1))) := by
      gcongr
      linarith
    _ = (M+1)*C * (Δ ^ (-(A+1)) * Δ ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hΔ0, show -(A+1)+1 = -A by ring]

/-- The available logarithmic source size covers both the sampling
error and the accumulated deterministic errors. -/
theorem local_source_scale (k : ℕ) {M C : ℝ} (hM : 0 < M) (hC : 0 < C) (D : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ Δ : ℝ in atTop, ∀ (R : ℝ) (n : ℕ), Δ ≤ κ * R →
      (n : ℝ) ≤ M * Δ → 2 ≤ Real.exp R ∧ D ≤ Real.exp (R-Δ) ∧
      n * C ≤ Real.exp (R-Δ) ∧
      2 * (F.p : ℝ)^(n+k) / Real.exp R ≤ 2 * Real.exp (-Δ) := by
  have hp := F.p_pos_real
  have hl := Real.log_nonneg (show 1 ≤ (F.p : ℝ) by
    exact_mod_cast (by have := F.hp; omega : 1 ≤ F.p))
  let B := 2 + (M+k) * Real.log F.p
  have hB : 0 < B := by unfold B; positivity
  refine ⟨1/B, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop D,
    eventually_ge_atTop (4*M*C)] with Δ hΔ hD hΔ'
  intro R n hR hn
  have hd : 0 < Δ := by linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hB] at hR
  have hR' : Δ + Δ ≤ R := by
    unfold B at hR
    nlinarith [show 0 ≤ Δ * ((M+k)*Real.log F.p) by positivity]
  have hy := Real.exp_le_exp.mpr (show Δ ≤ R-Δ by linarith)
  refine ⟨by linarith [Real.add_one_le_exp R], by linarith [Real.add_one_le_exp Δ], ?_, ?_⟩
  · refine le_trans ?_ hy
    have h1 := Real.add_one_le_exp (Δ/2)
    have h2 : Real.exp Δ = Real.exp (Δ/2)^2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_right hn hC.le,
      mul_le_mul_of_nonneg_right hΔ' hd.le,
      pow_le_pow_left₀ (by positivity : 0 ≤ Δ / 2 + 1) h1 2]
  · rw [mul_div_assoc, ← Real.exp_log (pow_pos hp (n+k)), Real.log_pow, ← Real.exp_sub]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_add]
    have hnk : (n : ℝ) + k ≤ (M+k)*Δ := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    unfold B at hR
    linarith [mul_le_mul_of_nonneg_right hnk hl]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
