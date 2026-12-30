/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ScorePhase

/-!
# Polynomial control at large and small frequencies
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Convert the small-frequency estimate to a polynomial majorant
that can be integrated over all frequencies. -/
theorem projected_rate {x t a u d : ℝ} {k : ℕ}
    (hx : x ≤ 2) (ht : 0 ≤ t) (ha : 1 ≤ a) (hu : 0 < u)
    (htr : (1+2*(k:ℝ))*t ≤ a/u) (hd : d ≤ (a/u)^2)
    (h : a/u ≤ 1 → x ≤ 2*k*(t+d) + u^2*((2*Real.exp 1+4)*(a/u)^3)) :
    x ≤ (4*k+2*Real.exp 1+4)*a^3/u := by
  have ha0 : 0 ≤ a := by linarith
  have h1 : a ≤ a^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a^2+a by positivity)]
  rcases le_or_gt (a/u) 1 with hl|hl
  · have h₁ : t ≤ a/u := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ht]
    have h₂ : d ≤ a/u := hd.trans (by nlinarith [show 0 ≤ a/u by positivity])
    refine (h hl).trans ?_
    have h₃ : 2*k*(t+d) ≤ 4*k*(a^3/u) := by
      rw [show (4:ℝ)*k*(a^3/u) = 2*k*(2*(a^3/u)) by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [div_le_div_of_nonneg_right h1 hu.le]
    refine le_trans (add_le_add h₃ le_rfl) ?_
    apply le_of_eq
    field_simp
    ring
  · have hu' := (one_lt_div hu).mp hl
    apply hx.trans
    rw [le_div_iff₀ hu]
    calc
      _ ≤ 2*a^3 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith [Nat.cast_nonneg (α := ℝ) k,Real.exp_pos 1]) (by positivity)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
