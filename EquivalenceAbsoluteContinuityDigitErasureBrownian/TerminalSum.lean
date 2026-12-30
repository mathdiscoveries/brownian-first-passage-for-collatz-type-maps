/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TerminalRate

/-!
# Summation over the local time window
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- A polynomial bound per time absorbs both the length of the window
and the union over possible violations. -/
theorem sum_terminal_rate {M C A Δ : ℝ} (hM : 0 < M) (hC : 0 < C) (hA : 0 < A)
    (hΔ : 1 ≤ Δ) {m : ℕ} (hm : Δ^((1:ℝ)/10)/2 ≤ (m:ℝ))
    (I : Finset ℕ) (hi : ∀ n ∈ I, (n:ℝ) ≤ M * Δ) :
    ∑ n ∈ I, C * n * (m:ℝ)^(-(10*(A+2))) ≤
      (M+1)*C*M*(1/2:ℝ)^(-(10*(A+2))) * Δ^(-A) := by
  have hd : 0 < Δ := by linarith
  have hsub : I ⊆ range (⌊M * Δ⌋₊+1) := fun n hn =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hi n hn)))
  have hc : (I.card : ℝ) ≤ (M+1)*Δ := by
    have hle := card_le_card hsub
    rw [card_range] at hle
    refine (Nat.cast_le.mpr hle).trans ?_
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ M * Δ)]
  let B := 10 * (A+2)
  have hB : 0 < B := by unfold B; positivity
  have he : (m : ℝ)^(-B) ≤ (1/2 : ℝ)^(-B) * Δ^(-(A+2)) := by
    have hh : (1/2:ℝ)*Δ^((1:ℝ)/10) ≤ (m:ℝ) := by linarith
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hh (neg_nonpos.mpr hB.le)).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hd.le,
      show (1:ℝ)/10 * -B = -(A+2) by unfold B; ring]
  calc
    _ ≤ ∑ _n ∈ I, C * (M * Δ) * ((1/2 : ℝ)^(-B) * Δ^(-(A+2))) := by
      refine sum_le_sum fun n hn => ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hi n hn) hC.le) he
        (by positivity) (by positivity)
    _ ≤ (M+1)*Δ * (C * (M * Δ) * ((1/2 : ℝ)^(-B) * Δ^(-(A+2)))) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (M+1)*C*M*(1/2:ℝ)^(-B) * (Δ^(2:ℝ) * Δ^(-(A+2))) := by
      rw [Real.rpow_two]; ring
    _ = _ := by rw [← Real.rpow_add hd,show (2:ℝ)+ -(A+2) = -A by ring]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
