/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkScale

/-!
# Uniform control of the center after fixing the prefix
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Even the worst fixed prefix in (5.2) changes the center by only
a small fraction of the time-window margin. -/
theorem walk_center (hF : F.Admissible) (hv : 0 < F.v) :
    ∀ᶠ Δ : ℝ in atTop, ∀ m : ℕ, (m:ℝ) ≤ 2*Δ^((3:ℝ)/10) →
    let b := ⌈2*(m:ℝ)/F.mu⌉₊
    let W := Real.sqrt Δ * Real.log Δ
    (b:ℝ) ≤ W ∧ ∀ r : ℝ, 0 ≤ r → r ≤ Real.log (2*F.p) → ∀ J,
      |F.idealDecrease b J - b*F.v - r| + F.v ≤ W*F.v/4 := by
  have hu := F.mu_pos hF
  have hq := F.log_q_pos hF
  have hL := Real.log_nonneg (show (1:ℝ) ≤ 2*F.p by
    have := F.p_pos_real
    have : (2:ℝ) ≤ F.p := by exact_mod_cast F.hp
    linarith)
  let A := 4/F.mu + 1
  let C := (F.mu + F.dstar) * Real.log F.q
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [eventually_ge_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop A,
    Real.tendsto_log_atTop.eventually_ge_atTop
      (4*(A*C+Real.log (2*F.p)+F.v)/F.v)] with Δ h hA hC
  intro m hm
  let b := ⌈2*(m:ℝ)/F.mu⌉₊
  have h1 : 1 ≤ Real.sqrt Δ := Real.one_le_sqrt.mpr h
  have h2 : (m:ℝ) ≤ 2 * Real.sqrt Δ := by
    rw [Real.sqrt_eq_rpow]
    exact hm.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h (by norm_num)) (by norm_num))
  have hb : (b:ℝ) ≤ A*Real.sqrt Δ := by
    have he : (b:ℝ) < 2*(m:ℝ)/F.mu + 1 := Nat.ceil_lt_add_one (by positivity)
    unfold A
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    linarith [div_le_div_of_nonneg_right (show 2*(m:ℝ) ≤ 4*Real.sqrt Δ by linarith) hu.le]
  refine ⟨hb.trans (by rw [mul_comm]; gcongr),?_⟩
  intro r hr hr' J
  have h3 : (F.expSum b J : ℝ) ≤ b*(F.dstar:ℝ) := by
    exact_mod_cast F.expSum_le_mul_dstar b J
  have h4 : |F.idealDecrease b J - b*F.v - r| ≤ b*C + Real.log (2*F.p) := by
    unfold idealDecrease v C
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right h3 hq.le,
      show 0 ≤ (b:ℝ)*F.mu*Real.log F.q by positivity,
      show 0 ≤ (b:ℝ)*F.dstar*Real.log F.q by positivity,
      show 0 ≤ (F.expSum b J:ℝ)*Real.log F.q by positivity]
  have h5 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hv).mp hC) (Real.sqrt_nonneg Δ)
  linarith [mul_le_mul_of_nonneg_right hb hc.le,
    mul_le_mul_of_nonneg_left h1 (add_nonneg hL hv.le)]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
