/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RationalGrid

/-!
# Geometric summation over a rational block
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Geometric summation on the sorted grid gives the full rational block. -/
theorem sawExp_rational {A : ℝ} (hA : 0 < A) (r : ℚ) (x : ℝ) :
    ∑ i ∈ range r.den, sawExp A (i * (r:ℝ) + x) =
      sawExp (A / r.den) (x * r.den) := by
  have hb : (0:ℝ) < r.den := by exact_mod_cast r.pos
  have ht : 0 < A / r.den := by positivity
  have h : 0 < Real.exp A - 1 := by linarith [Real.add_one_le_exp A]
  have k : 0 < Real.exp (A / r.den) - 1 := by linarith [Real.add_one_le_exp (A/r.den)]
  unfold sawExp
  rw [← Finset.sum_div, rational_grid r x (fun y => Real.exp (A * y))]
  rw [div_eq_div_iff h.ne' k.ne']
  have hg := geom_sum_mul (Real.exp (A/r.den)) r.den
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hb.ne'] at hg
  rw [← hg, ← mul_assoc, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- A uniform additive error suffices even when the spacing tends to zero. -/
theorem sawExp_bound {A : ℝ} (hA : 0 < A) (x : ℝ) :
    |sawExp A x - 1 / A| ≤ 1 := by
  have h : 0 < Real.exp A - 1 := by linarith [Real.add_one_le_exp A]
  have he : Real.exp (A * Int.fract x) ≤ Real.exp A :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right hA.le (Int.fract_lt_one x).le)
  have hl := Real.one_le_exp_iff.mpr (mul_nonneg hA.le (Int.fract_nonneg x))
  have hn := Real.add_one_le_exp (-A)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at hn
  unfold sawExp
  rw [div_sub_div _ _ h.ne' hA.ne', abs_div, abs_of_pos (mul_pos h hA),
    div_le_iff₀ (mul_pos h hA), abs_le]
  constructor
  · nlinarith
  · nlinarith [Real.add_one_le_exp A]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
