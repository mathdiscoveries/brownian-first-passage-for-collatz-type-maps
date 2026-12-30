/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ScoreMoment

/-!
# Pairing the positive and negative lags
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped Matrix

/-- Split the two-sided covariance into its central and paired lags,
using the indexing of the one-window recurrence. -/
theorem paired_lags (k i : ℕ) (f : ℤ → ℝ) (hf : ∀ a, f (-a) = f a) :
    ∑ a ∈ Icc (-(k:ℤ)) k, f a =
      f 0 + 2 * ∑ j ∈ Ico (i+1) (i+1+k), f ((j:ℤ)-i) := by
  have hp : ∑ j ∈ Ico (i+1) (i+1+k), f ((j:ℤ)-i) =
      ∑ a ∈ Ico (1:ℤ) ((k:ℤ)+1), f a := by
    refine sum_bij (fun j _ => (j:ℤ)-i) ?_ ?_ ?_ (fun _ _ => rfl)
    · simp only [mem_Ico]; intros; omega
    · intros; omega
    · intro a ha
      have := mem_Ico.mp ha
      exact ⟨(a+i).toNat,mem_Ico.mpr (by omega),by omega⟩
  have hn : ∑ a ∈ Ico (1:ℤ) ((k:ℤ)+1), f a = ∑ a ∈ Ico (-(k:ℤ)) 0, f a := by
    refine sum_bij (fun j _ => -j) ?_ ?_ ?_ (fun j _ => (hf j).symm)
    · simp only [mem_Ico]; intros; omega
    · intros; omega
    · intro a ha
      have := mem_Ico.mp ha
      exact ⟨-a,mem_Ico.mpr (by omega),by omega⟩
  rw [hp,show Icc (-(k:ℤ)) k = Ico (-(k:ℤ)) ((k:ℤ)+1) by
    ext; simp only [mem_Icc,mem_Ico]; omega,
    ← Ico_union_Ico_eq_Ico (show -(k:ℤ) ≤ 0 by omega) (show 0 ≤ (k:ℤ)+1 by omega), sum_union (Ico_disjoint_Ico_consecutive ..),
    ← Ico_union_Ico_eq_Ico (show (0:ℤ) ≤ 1 by omega) (show 1 ≤ (k:ℤ)+1 by omega), sum_union (Ico_disjoint_Ico_consecutive ..),
    ← hn,show Ico (0:ℤ) 1 = {0} by ext; simp only [mem_Ico,mem_singleton]; omega,
    sum_singleton]
  ring

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
