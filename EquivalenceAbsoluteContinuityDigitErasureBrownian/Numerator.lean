/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.DigitSplit

/-!
# Polynomial losses in the first block of Lemma 7
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open Classical in
/-- Counting the possible marks uses only the lengths of the two ends and the ranges
of the counts. In particular the exponent of the polynomial is independent of the cut. -/
theorem marks_card_bound (k n : ℕ) :
    (univ.image fun w : Fin n → Fin F.p => F.marks k 0 n 1 (F.extendWord w)).card ≤
      (n * F.dstar + 1) * (n + 2) ^ (F.p ^ k) * F.p ^ k * F.p ^ k := by
  let V := List.Vector (Fin F.p) (min k n)
  let D := ((Fin (n * F.dstar + 1) × ((Fin k → Fin F.p) → Fin (n + 2))) × V) × V
  let decode : D → Marks F.p k := fun x =>
    ⟨x.1.1.1, fun w => x.1.1.2 w, x.1.2.val, x.2.val, []⟩
  refine le_trans (b := (univ.image decode).card) (card_le_card ?_) ?_
  · intro x hx
    obtain ⟨w, -, rfl⟩ := mem_image.mp hx
    let J := F.extendWord w
    have hl : (F.forwardString n J).length = n := by simp [forwardString]
    have hc : ∀ u, listWordCount k (F.forwardString n J) u < n + 2 := by
      intro u
      unfold listWordCount
      apply lt_of_le_of_lt (card_filter_le _ _)
      rw [card_range, hl]
      omega
    refine mem_image.mpr ⟨(((⟨_, Nat.lt_succ_of_le (F.expSum_le_mul_dstar n J)⟩,
      fun u => ⟨_, hc u⟩), ⟨(F.forwardString n J).take k, by simp [hl]⟩),
      ⟨(F.forwardString n J).drop (n - k), by rw [List.length_drop, hl]; omega⟩),
      mem_univ _, ?_⟩
    simp [decode, marks, J]
  · refine card_image_le.trans ?_
    rw [card_univ]
    simp only [D, V, Fintype.card_prod, Fintype.card_congr (Equiv.vectorEquivFin (Fin F.p) (min k n)), Fintype.card_fun, Fintype.card_fin]
    have hp : 1 ≤ F.p := by have := F.hp; omega
    gcongr <;> exact min_le_left _ _

/-- A bound on all the prefix sums prevents unusually large real numerators.
Here the final factor of the elementary termwise bound absorbs all offsets. -/
theorem numerator_bound (hF : F.Admissible) {δ K R : ℝ} (hδ : (F.mu + δ) * Real.log F.q ≤
    Real.log F.p) (hR : ∀ j, |(F.r j : ℝ)| ≤ R) {b ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (J : ℕ → Fin F.p) (h : ∀ i < b, (F.expSum i J : ℝ) ≤ (F.mu + δ) * i + K * Real.log ℓ) :
    |(F.realP b J : ℝ)| ≤ b * ((F.p : ℝ) ^ b * (ℓ : ℝ) ^ (K * Real.log F.q) * R) := by
  have hp := F.p_pos_real
  have hq := F.log_q_pos hF
  have hq' : (0 : ℝ) < F.q := by have := hF.two_le_q; positivity
  have hl : (0 : ℝ) < ℓ := by positivity
  have hp1 : (1 : ℝ) ≤ F.p := by exact_mod_cast (by have := F.hp; omega : 1 ≤ F.p)
  unfold realP
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs =>
    rw [← nsmul_eq_mul]
    arg 1
    rw [← card_range b]
  rw [← sum_const]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  have hpow : (F.q : ℝ) ^ F.expSum i J ≤ (F.p : ℝ) ^ i * (ℓ : ℝ) ^ (K * Real.log F.q) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_pow, Real.log_rpow hl]
    linarith [mul_le_mul_of_nonneg_right (h i hi') hq.le,
      mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) i)]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (F.q : ℝ) ^ F.expSum i J *
    (F.p : ℝ) ^ (b - 1 - i))]
  refine mul_le_mul ?_ (hR _) (abs_nonneg _) (by positivity)
  calc
    _ ≤ ((F.p : ℝ) ^ i * (ℓ : ℝ) ^ (K * Real.log F.q)) * (F.p : ℝ) ^ (b - i) := by gcongr; omega
    _ = _ := by rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hi'.le]

open Classical in
/-- Apply the decoding lemma only inside a single exponent fibre. -/
theorem fibre_card_bound (hF : F.Admissible) {b ℓ : ℕ} {M : ℝ}
    (G : (Fin b → Fin F.p) → Prop) (hM : ∀ x, G x → |(F.realP b (F.extendWord x) : ℝ)| ≤ M)
    (x : Fin b → Fin F.p) :
    ((univ.filter fun y => G y ∧
        F.expSum b (F.extendWord y) = F.expSum b (F.extendWord x) ∧
        AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ ℓ (F.offset b (F.extendWord y)) =
          AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ ℓ (F.offset b (F.extendWord x))).card :
            ℝ) ≤ 2 * (⌊M⌋₊ : ℝ) / (F.q : ℝ) ^ ℓ + 1 := by
  have hq : 0 < F.q := by have := hF.two_le_q; omega
  let Y := (levelRep F.q ℓ (F.offset b (F.extendWord x)) : ℤ)
  have he := eval_eq_levelRep hq ℓ (F.offset b (F.extendWord x))
  have hcard := card_Icc_filter_dvd_le ⌊M⌋₊ (F.q ^ ℓ) (pow_pos hq _) ((F.p : ℤ) ^ b * Y)
  simp only [Nat.cast_pow] at hcard
  refine le_trans ?_ hcard
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun w => F.realP b (F.extendWord w)) ?_ ?_
  · intro w hw
    obtain ⟨-, hG, -, hwe⟩ := mem_filter.mp hw
    have hh : (F.realP b (F.extendWord w)).natAbs ≤ ⌊M⌋₊ := by
      apply Nat.le_floor
      simpa using hM w hG
    exact mem_filter.mpr ⟨mem_Icc.mpr (by dsimp only; omega), by apply F.dvd_realP_sub hF; rw [hwe]; exact he⟩
  · intro w hw w' hw' heq
    have hs := (mem_filter.mp hw).2.2.1.trans (mem_filter.mp hw').2.2.1.symm
    funext i
    simpa [extendWord, i.isLt] using F.eq_of_realP_eq hF b hs heq i i.isLt

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
