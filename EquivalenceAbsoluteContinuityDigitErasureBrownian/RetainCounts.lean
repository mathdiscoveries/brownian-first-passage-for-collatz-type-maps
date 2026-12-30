/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainTypical

/-!
# Deterministic cost of removing the ends of the word
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

theorem middleWord_sum (a n : ℕ) (J : ℕ → Fin F.p) :
    F.wordSum (F.middleWord a n J) = F.expSum n (fun i => J (a+i)) := by
  unfold expSum wordSum middleWord
  rw [← Fin.sum_univ_eq_sum_range]

theorem middleWord_string (a n : ℕ) (J : ℕ → Fin F.p) :
    F.forwardString n (F.extendWord (F.middleWord a n J)) =
      F.forwardString n (fun i => J (a+i)) := by
  simp [forwardString,extendWord,middleWord]

theorem cross_at_cut {p k : ℕ} (A B : List (Fin p)) (w : Fin k → Fin p) :
    crossWordCount k (A.drop (A.length-k)) (B.take k) w ≤ k := by
  unfold crossWordCount
  refine (card_filter_le ..).trans ?_
  rw [card_range,List.length_drop]
  omega

/-- Delete both ends of the inverse word, charging all windows at
each cut whether or not the ends are shorter than the window. -/
theorem middle_counts {k a l c : ℕ} (hk : 1 ≤ k) {r : ℝ} {J : ℕ → Fin F.p}
    (ha : F.TypicalWord k r (F.middleWord 0 a J))
    (hc : F.TypicalWord k r (F.middleWord (a+l) c J)) :
    let n := a+l+c
    let u := F.middleWord a l J
    |((F.expSum n J:ℝ) - n*F.mu) - ((F.wordSum u:ℝ) - l*F.mu)| ≤ 2*r ∧
    ∀ w : Fin k → Fin F.p,
      |((listWordCount k (F.forwardString n J) w:ℝ) - ((F.p:ℝ)^k)⁻¹*n) -
        ((listWordCount k (F.forwardString l (F.extendWord u)) w:ℝ) -
          ((F.p:ℝ)^k)⁻¹*l)| ≤ 2*r + 4*k := by
  obtain ⟨h₁,h₂⟩ := ha
  obtain ⟨h₃,h₄⟩ := hc
  simp only [middleWord_sum,middleWord_string,zero_add] at h₁ h₂ h₃ h₄
  dsimp only
  constructor
  · rw [F.expSum_add_split (a+l),F.expSum_add_split a,F.middleWord_sum]
    push_cast
    rw [abs_le] at h₁ h₃ ⊢
    constructor <;> linarith
  intro w
  specialize h₂ w
  specialize h₄ w
  have hu := cross_at_cut (F.forwardString c (fun i => J (a+l+i)))
    (F.forwardString (a+l) J) w
  have hv := cross_at_cut (F.forwardString l (fun i => J (a+i))) (F.forwardString a J) w
  rw [F.middleWord_string,F.forwardString_add_split (a+l), listWordCount_append hk,
    F.forwardString_add_split a, listWordCount_append hk]
  rw [F.forwardString_add_split a] at hu
  push_cast
  rw [abs_le] at h₂ h₄ ⊢
  have hbound {z : ℕ} (hz : z ≤ k) : 0 ≤ (z:ℝ) ∧ (z:ℝ) ≤ k :=
    ⟨Nat.cast_nonneg _,by exact_mod_cast hz⟩
  constructor <;> linarith [hbound hu,hbound hv]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
