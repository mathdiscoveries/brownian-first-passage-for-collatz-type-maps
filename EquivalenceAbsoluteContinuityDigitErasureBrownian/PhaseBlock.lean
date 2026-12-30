/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.GridSum

/-!
# Uniform bounds for perturbed rational grids
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Translate the comparison grid towards the left. Reversing the
roles of the two grids will give the other inequality. -/
theorem sawExp_compare {A α β : ℝ} (hA : 0 < A) {b : ℕ} (hb : 0 < b)
    (h : |α - β| ≤ 1 / ((b:ℝ) * b)) (x : ℝ) :
    (∑ i ∈ range b, sawExp A (i * α + x)) -
    (∑ i ∈ range b, sawExp A (i * β + (x - 1 / b))) ≤
      2 * (Real.exp A * A / (Real.exp A - 1)) := by
  let C := Real.exp A * A / (Real.exp A - 1)
  have h₀ : (0:ℝ) < b := by positivity
  have hc : 0 ≤ C := by
    have : 0 < Real.exp A - 1 := by linarith [Real.add_one_le_exp A]
    unfold C
    positivity
  rw [← sum_sub_distrib]
  refine (sum_le_sum (g := fun _ => C * (2 / b)) ?_).trans ?_
  · intro i hi
    have hi' : (i:ℝ) ≤ b := by exact_mod_cast (mem_range.mp hi).le
    have ht : |(i:ℝ) * (α - β)| ≤ 1 / b := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine (mul_le_mul hi' h (abs_nonneg _) h₀.le).trans ?_
      apply le_of_eq
      field_simp
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    exact (sawExp_forward hA (show (i:ℝ) * β + (x - 1 / b) ≤ i * α + x by linarith)).trans
      (mul_le_mul_of_nonneg_left (by rw [show (2:ℝ) / b = 1 / b + 1 / b by ring]; linarith) hc)
  · simp only [sum_const, card_range, nsmul_eq_mul]
    change _ ≤ 2 * C
    apply le_of_eq
    field_simp

/-- The perturbation costs a constant per complete block, uniformly
in the starting phase. -/
theorem sawExp_block {A ω : ℝ} (hA : 0 < A) (r : ℚ)
    (h : |ω - (r:ℝ)| ≤ 1 / ((r.den:ℝ) * r.den)) (x : ℝ) :
    |(∑ i ∈ range r.den, sawExp A (i * ω + x)) - r.den / A| ≤
      1 + 2 * (Real.exp A * A / (Real.exp A - 1)) := by
  have hb : (0:ℝ) < r.den := by exact_mod_cast r.pos
  have hx (y : ℝ) :
      |(∑ i ∈ range r.den, sawExp A (i * (r:ℝ) + y)) - r.den / A| ≤ 1 := by
    rw [sawExp_rational hA, ← one_div_div A (r.den:ℝ)]
    exact sawExp_bound (div_pos hA hb) _
  have hu := sawExp_compare hA r.pos h x
  rw [abs_sub_comm] at h
  have hl := sawExp_compare hA r.pos h (x + 1 / r.den)
  rw [add_sub_cancel_right] at hl
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp (hx (x + 1 / r.den))).1]
  · linarith [(abs_le.mp (hx (x - 1 / r.den))).2]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
