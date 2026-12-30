/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PrefixBound

/-!
# The exceptional first blocks in the digit estimate
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Hoeffding at the cut point, uniformly for all cut positions on the indicated scale. -/
theorem cut_deviation (hF : F.Admissible) {A D η : ℝ} (hA : 0 < A) (hD : 0 < D) (hη : 0 < η) :
    ∃ C : ℝ, ∀ ℓ b : ℕ, 1 ≤ ℓ → (b : ℝ) ≤ D * ℓ →
      F.letters.real {J | η * ℓ ≤ |(F.expSum b J : ℝ) - F.mu * b|} ≤ C * (ℓ : ℝ) ^ (-A) := by
  obtain ⟨j, hj⟩ := F.exists_d_pos hF
  have hd : (0 : ℝ) < F.dstar := by
    exact_mod_cast lt_of_lt_of_le hj (le_sup (f := F.d) (mem_univ j))
  let c := 2 * η ^ 2 / (D * (F.dstar : ℝ) ^ 2)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨2 * (A / c) ^ A, fun ℓ b hℓ hb => ?_⟩
  have hL : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ from hℓ)
  by_cases h : b = 0
  · subst b
    have hx : 0 < η * ℓ := by positivity
    simp [expSum, hx.not_ge]
    positivity
  have hb' : (0 : ℝ) < b := by positivity
  refine (F.letters_expSum_dev_le b (r := η * ℓ) (by positivity)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr ?_).trans
    (exp_neg_mul_le_rpow_neg hc hA hL)) (by norm_num)
  rw [neg_mul, neg_div, neg_le_neg_iff]
  unfold c
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 2 * η ^ 2 * (ℓ : ℝ) * (F.dstar : ℝ) ^ 2 by positivity)]

open scoped Classical in
/-- Charge the two ways to discard a first block separately, before Fourier inversion. -/
theorem split_bad_mass (hF : F.Admissible) {δ A D : ℝ} (hδ : 0 < δ) (hA : 0 < A)
    (hD : 0 < D) :
    ∃ K : ℝ, 0 < K ∧ ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ ℓ b : ℕ, 1 ≤ ℓ → (b : ℝ) ≤ D * ℓ →
    2 * ((univ.filter fun w : Fin b → Fin F.p => ¬
      ((∀ i < b, (F.expSum i (F.extendWord w) : ℝ) ≤ (F.mu + δ) * i + K * Real.log ℓ) ∧
       |(F.expSum b (F.extendWord w) : ℝ) - F.mu * b| ≤ η * ℓ)).card : ℝ) /
        (F.p : ℝ) ^ b ≤ C * (ℓ : ℝ) ^ (-A) := by
  obtain ⟨K, hK, hbnd⟩ := F.prefix_bound hF hδ (show 0 < A + 1 by linarith)
  refine ⟨K, hK, fun η hη => ?_⟩
  obtain ⟨C, hC⟩ := F.cut_deviation hF hA hD hη
  refine ⟨2 * (D + C), fun ℓ b hℓ hb => ?_⟩
  have hL : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ from hℓ)
  rw [mul_div_assoc, ← F.letters_real_eq_card_words, mul_assoc, add_mul]
  refine mul_le_mul_of_nonneg_left (le_trans (measureReal_mono ?_)
    ((measureReal_union_le _ _).trans (add_le_add ((hbnd ℓ b hℓ).trans ?_)
      (hC ℓ b hℓ hb)))) (by norm_num)
  · intro J hJ
    by_contra hout
    apply hJ
    have he := F.expSum_congr (F.extendWord_restrict (n := b) J)
    constructor
    · intro i hi
      rw [he i hi.le]
      exact le_of_not_gt fun hg => hout (Or.inl ⟨i, hi, hg⟩)
    · rw [he b le_rfl]
      exact le_of_not_gt fun hg => hout (Or.inr hg.le)
  · refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc]
    congr 1
    calc
      _ = (ℓ : ℝ) ^ (1 : ℝ) * (ℓ : ℝ) ^ (-(A + 1)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hL]; ring_nf

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
