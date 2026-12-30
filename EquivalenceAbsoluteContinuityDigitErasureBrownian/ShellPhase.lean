/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RationalGrid

/-!
# The periodic weight in Lemma 11
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Periodization of the shell weight. For the spacings in Lemma 11
only the term indexed by the floor can contribute. -/
noncomputable def shellPhase (A x : ℝ) : ℝ :=
  shellWeight (A * Int.fract x)

theorem shellPhase_sum {A : ℝ} (hA : Real.log 2 ≤ A) (x : ℝ) :
    ∑' j : ℤ, shellWeight (A * (x - j)) = shellPhase A x := by
  have h₀ := (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le hA
  rw [tsum_eq_single ⌊x⌋]
  · rfl
  intro j hj
  unfold shellWeight
  refine ite_eq_right fun ⟨hl,hu⟩ => hj ?_
  apply Eq.symm
  apply Int.floor_eq_iff.mpr
  constructor
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hl h₀)
  · have := (mul_lt_mul_iff_right₀ h₀).mp
      ((hu.trans_le hA).trans_eq (mul_one A).symm)
    linarith

/-- Splitting at the right endpoint keeps the half-open convention
even if a grid point is exactly at a jump. -/
theorem shellPhase_split {A : ℝ} (hA : Real.log 2 ≤ A) (x : ℝ) :
    shellPhase A x =
      2 * sawExp A (x - Real.log 2 / A) - sawExp A x := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₀ := h₂.trans_le hA
  have he : 0 < Real.exp A - 1 := by linarith [Real.add_one_le_exp A]
  have hf := Int.fract_nonneg x
  have ht := Int.fract_lt_one x
  have hp : 0 < Real.log 2 / A := by positivity
  have hq := (div_le_one h₀).mpr hA
  unfold shellPhase shellWeight sawExp
  rw [← Int.fract_fract_sub]
  by_cases h : A * Int.fract x < Real.log 2
  · have hx := (lt_div_iff₀' h₀).mpr h
    rw [ite_eq_left ⟨mul_nonneg h₀.le hf, h⟩, ← Int.fract_add_one (Int.fract x - _),
      Int.fract_eq_self.mpr (show 0 ≤ Int.fract x - Real.log 2 / A + 1 ∧
        Int.fract x - Real.log 2 / A + 1 < 1 by constructor <;> linarith), mul_add, mul_sub, mul_one,
      mul_div_cancel₀ _ h₀.ne', Real.exp_add, Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ)<2)]
    field_simp
  · have hx := (div_le_iff₀' h₀).mpr (not_lt.mp h)
    rw [ite_eq_right (fun hh => h hh.2), Int.fract_eq_self.mpr (show 0 ≤ Int.fract x - Real.log 2 / A ∧
        Int.fract x - Real.log 2 / A < 1 by constructor <;> linarith),
      mul_sub, mul_div_cancel₀ _ h₀.ne', Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ)<2)]
    ring

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
