/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.InverseBand

/-!
# Inverse passage estimates for tests of the full reversed word
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped Classical

/-- Joint shell probability for Lemma 13 before the mark projection. -/
noncomputable def passageMass (X Y : ℝ) (n : ℕ) (w : Fin n → Fin F.p) (y : ℕ) : ℝ :=
  (shell X).real {x | F.tau Y x = n ∧ F.hit Y x = .height y ∧ F.reverseCode n x = w}

theorem passageMass_sum {X : ℝ} (hX : 1 ≤ X) (Y : ℝ) (n : ℕ) (w : Fin n → Fin F.p)
    (S : Finset ℕ) : ∑ y ∈ S, F.passageMass X Y n w y ≤ 1 := by
  have := isProbabilityMeasure_shell hX
  let E (y : ℕ) := {x | F.tau Y x = n ∧ F.hit Y x = .height y ∧ F.reverseCode n x = w}
  have hd : Set.PairwiseDisjoint (↑S) E := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hi hj => hij (Height.height.inj (hi.2.1.symm.trans hj.2.1))
  change ∑ y ∈ S, (shell X).real (E y) ≤ 1
  rw [← measureReal_biUnion_finset hd (fun _ _ => Set.to_countable _ |>.measurableSet)]
  exact measureReal_le_one

/-- The error from using X in place of the number of source integers, scaled by X. -/
theorem inverse_normalization (hF : F.Admissible) {X Y : ℝ} (hX : 2 ≤ X) (hY : Y < X)
    (n : ℕ) (w : Fin n → Fin F.p) (y : ℕ) :
    |X * F.passageMass X Y n w y -
      (if F.inverseCell X Y n y (F.extendWord w) then 1 else 0)| ≤
      F.passageMass X Y n w y := by
  let m := ((Ico ⌈X⌉₊ ⌈2*X⌉₊).card : ℝ)
  have h₁ := Nat.le_ceil X
  have h₂ := Nat.le_ceil (2*X)
  have h₃ := Nat.ceil_lt_add_one (by linarith : 0 ≤ X)
  have h₄ := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*X)
  have h₅ : ⌈X⌉₊ ≤ ⌈2*X⌉₊ := Nat.ceil_mono (by linarith)
  have hd : |X-m| ≤ 1 := by
    unfold m
    rw [Nat.card_Ico,Nat.cast_sub h₅,abs_le]
    constructor <;> linarith
  have hm : 0 < m := by linarith [(abs_le.mp hd).2]
  have he : m * F.passageMass X Y n w y =
      (if F.inverseCell X Y n y (F.extendWord w) then 1 else 0) := by
    unfold passageMass
    rw [F.inverse_cell_mass hF (by linarith) hY]
    exact mul_div_cancel₀ _ hm.ne'
  have hp : 0 ≤ F.passageMass X Y n w y := measureReal_nonneg
  rw [← he,← sub_mul,abs_mul,abs_of_nonneg hp]
  exact mul_le_of_le_one_left hp hd

/-- Sum over any finite set of landing heights, keeping the reversed word fixed. -/
theorem inverse_word_error (hF : F.Admissible) {X Y : ℝ} (hX : 2 ≤ X) (hY : Y < X)
    (n : ℕ) (w : Fin n → Fin F.p) (S : Finset ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ i ≤ n, |(F.realP i (F.extendWord w) : ℝ)| ≤ M) :
    ∑ y ∈ S, |X * F.passageMass X Y n w y -
      (if F.idealCell X Y n y (F.extendWord w) then 1 else 0)| ≤
        1 + (n+2 : ℝ)*(2*M+1) := by
  let J := F.extendWord w
  let T := F.inverseBands S M X Y J n
  have h (y : ℕ) (hy : y ∈ S) :
      |X * F.passageMass X Y n w y - (if F.idealCell X Y n y J then 1 else 0)| ≤
        F.passageMass X Y n w y + (if y ∈ T then 1 else 0) := by
    refine (abs_sub_le _ (if F.inverseCell X Y n y J then (1:ℝ) else 0) _).trans
      (add_le_add (F.inverse_normalization hF hX hY n w y) ?_)
    by_cases ht : y ∈ T
    · rw [ite_eq_left ht]
      split_ifs <;> norm_num
    · have hi : F.inverseCell X Y n y J ↔ F.idealCell X Y n y J :=
        F.idealCell_off_bands hy hm ht
      simp [ht,hi]
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine add_le_add (F.passageMass_sum (by linarith) Y n w S) ?_
  exact le_trans (Nat.cast_le.mpr (card_le_card
    (show (S.filter (· ∈ T)) ⊆ T from fun _ hy => (mem_filter.mp hy).2)))
    (F.inverseBands_card S hM X Y J n)

/-- Finite inverse passage estimate for arbitrary bounded tests of the entire word.
The error on the right bounds the difference after multiplying both sums by X. -/
theorem inverse_sum_error (hF : F.Admissible) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {X Y : ℝ}, 2 ≤ X → Y < X → ∀ (I S : Finset ℕ)
      (f : (n : ℕ) → (Fin n → Fin F.p) → ℕ → ℝ), (∀ n w y, |f n w y| ≤ 1) →
      |∑ n ∈ I, ∑ w : Fin n → Fin F.p, ∑ y ∈ S,
        f n w y * (X * F.passageMass X Y n w y -
          (if F.idealCell X Y n y (F.extendWord w) then 1 else 0))| ≤
        ∑ n ∈ I, (F.p : ℝ)^n * (1 + (n+2 : ℝ)*(2*A^n+1)) := by
  obtain ⟨A,ha,he⟩ := F.realP_envelope hF
  refine ⟨A,ha,fun {X Y} hX hY I S f hf => ?_⟩
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  have hc : (F.p : ℝ)^n * (1 + (n+2 : ℝ)*(2*A^n+1)) =
      ∑ _w : Fin n → Fin F.p, (1 + (n+2 : ℝ)*(2*A^n+1)) := by
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    push_cast
    rfl
  rw [hc]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (F.inverse_word_error hF hX hY n w S
    (by positivity : 0 ≤ A^n) (fun i hi => (he i _).trans (pow_le_pow_right₀ ha hi))))
  refine sum_le_sum fun y _ => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf n w y)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
