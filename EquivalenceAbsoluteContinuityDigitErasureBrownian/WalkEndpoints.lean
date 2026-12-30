/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkStep

/-!
# Concentration at the endpoints of the renewal sum
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- The cumulative test is a probability on the original product space. -/
theorem walkSlice_above (n : ℕ) (x : ℝ) :
    F.walkSlice above n x = F.letters.real {J | 0 ≤ x + F.idealDecrease n J} ∧
    MeasurableSet {J | 0 ≤ x + F.idealDecrease n J} := by
  let s := fun w : Fin n → Fin F.p =>
    0 ≤ x + (n * Real.log F.p - F.wordSum w * Real.log F.q)
  have he : {J | 0 ≤ x + F.idealDecrease n J} =
      {J : ℕ → Fin F.p | s (fun i : Fin n => J i)} := by
    ext J
    simp only [s,idealDecrease,expSum,wordSum,Set.mem_ofPred_eq,
      Fin.sum_univ_eq_sum_range (fun i => F.d (J i)) n]
  rw [he]
  constructor
  · classical
    let _ : DecidablePred s := fun w => inferInstanceAs (Decidable (0 ≤ x +
      (n * Real.log F.p - F.wordSum w * Real.log F.q)))
    rw [F.letters_real_eq_card_words n s]
    unfold walkSlice above
    rw [← Finset.mul_sum,Finset.sum_boole,inv_mul_eq_div]
  · exact F.measurable_restrict n (MeasurableSet.of_discrete (s := {w | s w}))

/-- Hoeffding applied on either side of the expected crossing. -/
theorem walkSlice_endpoints (hF : F.Admissible) (n : ℕ) (x r : ℝ) (hr : 0 ≤ r) :
    let E := Real.exp (-2*r^2 / (n*(F.dstar:ℝ)^2))
    (x+n*F.v ≤ -r*Real.log F.q → |F.walkSlice above n x| ≤ E) ∧
    (r*Real.log F.q ≤ x+n*F.v → |F.walkSlice above n x - 1| ≤ E) := by
  obtain ⟨h,hm⟩ := F.walkSlice_above n x
  have hq := F.log_q_pos hF
  rw [h,abs_of_nonneg measureReal_nonneg,abs_sub_comm,
    ← probReal_compl_eq_one_sub hm,abs_of_nonneg measureReal_nonneg]
  constructor
  · intro hx
    refine le_trans (measureReal_mono ?_) (F.letters_expSum_lt_le n hr)
    intro J hJ
    change 0 ≤ x + F.idealDecrease n J at hJ
    unfold idealDecrease at hJ
    unfold v at hx
    apply (mul_le_mul_iff_left₀ hq).mp
    linarith
  · intro hx
    refine le_trans (measureReal_mono ?_) (F.letters_expSum_gt_le n hr)
    intro J hJ
    change ¬ 0 ≤ x + F.idealDecrease n J at hJ
    unfold idealDecrease at hJ
    unfold v at hx
    apply (mul_le_mul_iff_left₀ hq).mp
    linarith

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
