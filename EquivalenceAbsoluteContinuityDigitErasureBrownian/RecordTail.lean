/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RecordSum

/-!
# Uniform summation over the dyadic record heights
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- The geometric series is uniform in the upper limit of the record search. -/
theorem record_dyadic {a b X d K y : ℝ} {T : ℕ} (hX : 2 ≤ X) (hd : 0 < d) (hK : 0 ≤ K)
    (hy : 0 < y)
    (hb : ∀ Z ≥ y, (shell X).real (F.badRecordIn a b X T Z (2*Z)) ≤ K * Z ^ (-d))
    (n : ℕ) : (shell X).real (F.badRecordIn a b X T y (2^n * y)) ≤
      K / (1 - (2:ℝ)^(-d)) * y ^ (-d) := by
  have := isProbabilityMeasure_shell (by linarith : 1 ≤ X)
  have hr := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (neg_lt_zero.mpr hd)
  have hp : 0 < 1 - (2:ℝ)^(-d) := sub_pos.mpr hr
  induction n generalizing y with
  | zero =>
    have he : F.badRecordIn a b X T y (2^0 * y) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨z,hz,hw,_⟩
      simpa using hz.not_gt (by simpa using hw : (z : ℝ) < y)
    rw [he, measureReal_empty]
    positivity
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    have hsub : F.badRecordIn a b X T y (2^n * (2*y)) ⊆
        F.badRecordIn a b X T y (2*y) ∪ F.badRecordIn a b X T (2*y) (2^n * (2*y)) := by
      rintro x ⟨z,hz,hw,he⟩
      rcases lt_or_ge (z : ℝ) (2*y) with h | h
      · exact Or.inl ⟨z,hz,h,he⟩
      · exact Or.inr ⟨z,h,hw,he⟩
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans ((add_le_add (hb _ le_rfl)
        (ih (by positivity) (fun Z hZ => hb Z (by linarith)))).trans ?_))
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hy.le]
    apply le_of_eq
    field_simp
    ring

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
