/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkEndpoints

/-!
# Polynomial scales for the endpoint errors
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Convert the scale in the renewal estimate to the local time window. -/
theorem walk_scale {v : ℝ} (hv : 0 < v) :
    ∀ᶠ Δ : ℝ in atTop,
    let P := Δ ^ ((1:ℝ)/101)
    P^100 * P^((1:ℝ)/2) ≤ Δ/(2*v) ∧
    3*(Real.sqrt Δ*Real.log Δ) ≤ P^51 := by
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/202)).eventually_ge_atTop (2*v),
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/202)).bound
      (by norm_num : (0:ℝ)<1/3)] with Δ h h1 h2
  have h0 : 0 < Δ := by linarith
  have hl := Real.log_pos h
  simp only [Real.norm_eq_abs,abs_of_pos hl,abs_of_pos
    (by positivity : 0 < Δ^((1:ℝ)/202))] at h2
  dsimp only
  constructor
  · rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul_natCast h0.le,← Real.rpow_mul h0.le,
      ← Real.rpow_add h0,← Real.rpow_add h0]
    norm_num
  · calc
      _ ≤ Real.sqrt Δ * Δ^((1:ℝ)/202) := by
        linarith [mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg Δ)]
      _ = _ := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_add h0,← Real.rpow_mul_natCast h0.le]
        norm_num

/-- At either endpoint the exponent fluctuation has a superpolynomial tail. -/
theorem window_tail {K : ℝ} (hK : 0 < K) (hF : F.Admissible) (hv : 0 < F.v) {e : ℝ} (he : 0 < e) :
    ∀ᶠ Δ : ℝ in atTop, ∀ n : ℕ, 0 < n → (n:ℝ) ≤ 2/F.v * Δ →
    let r := F.v/(K * Real.log F.q)*(Real.sqrt Δ * Real.log Δ)
    Real.exp (-2*r^2 / (n*(F.dstar:ℝ)^2)) ≤ Δ^(-e) := by
  have hq := F.log_q_pos hF
  obtain ⟨j,hj⟩ := F.exists_d_pos hF
  have hd : (0:ℝ) < F.dstar := by
    exact_mod_cast lt_of_lt_of_le hj (le_sup (f := F.d) (mem_univ j))
  let a := F.v/(K*Real.log F.q)
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop
    (e*(2/F.v)*(F.dstar:ℝ)^2/(2*a^2))] with Δ h hL
  have h0 : 0 < Δ := by linarith
  have hl := Real.log_pos h
  intro n hn hn'
  dsimp only
  rw [neg_mul,neg_div]
  apply exp_neg_le_rpow_neg h0
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ e*Real.log Δ * (2/F.v*Δ * (F.dstar:ℝ)^2) := by gcongr
    _ = (e*(2/F.v)*(F.dstar:ℝ)^2)*(Real.log Δ * Δ) := by ring
    _ ≤ Real.log Δ * (2*a^2) * (Real.log Δ * Δ) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hL) (by positivity)
    _ = _ := by
      rw [mul_pow _ (Real.sqrt Δ * Real.log Δ),mul_pow (Real.sqrt Δ),Real.sq_sqrt h0.le]
      unfold a
      ring

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
