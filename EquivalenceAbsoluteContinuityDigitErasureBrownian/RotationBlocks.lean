/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RationalGrid

/-!
# Accumulating block errors in a rotation average
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Sum complete blocks and charge the final incomplete block at
the pointwise bound. The initial phase includes the start of the run. -/
theorem rotation_blocks {f : ℝ → ℝ} {b : ℕ} {ω C D : ℝ} (hb : 0 < b)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hf : ∀ x, |f x| ≤ D)
    (h : ∀ x, |∑ i ∈ range b, f (i * ω + x)| ≤ C) (M : ℕ) (x : ℝ) :
    |∑ i ∈ range M, f (i * ω + x)| ≤ C * (M / (b:ℝ)) + D * b := by
  have hb' : (0:ℝ) < b := by positivity
  induction M using Nat.strong_induction_on generalizing x with
  | h M ih =>
    by_cases hm : M < b
    · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hf _).trans ?_)
      rw [sum_const, card_range, nsmul_eq_mul, mul_comm (M : ℝ)]
      exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hm.le) hD)
    rw [← Nat.add_sub_of_le (not_lt.mp hm), sum_range_add]
    refine (abs_add_le _ _).trans ((add_le_add (h x)
      (show _ ≤ C * ((M-b:ℕ) / (b:ℝ)) + D * b from ?_)).trans ?_)
    · simp only [Nat.cast_add, add_mul, add_assoc, add_left_comm ((b:ℝ)*ω)]
      exact ih (M-b) (by omega) (b * ω + x)
    · rw [Nat.cast_add]
      rw [add_div, div_self hb'.ne']
      exact le_of_eq (by ring)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
