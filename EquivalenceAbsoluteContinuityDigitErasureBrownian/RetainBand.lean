/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainRate

/-!
# Perturbing the marked inverse sum
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Charge bounded errors on the exceptional set and small errors
against the positive mass elsewhere. -/
theorem band_perturb (hq : 0 < F.q) {X Y : ℝ} {S : Finset ℕ} (hY : 0 < Y)
    (hS : ∀ y ∈ S, Y / (2 * F.p) ≤ (y : ℝ) ∧ (y : ℝ) ≤ Y)
    (n d a m : ℕ) (hm : (F.q:ℝ)^m ≤ Y)
    (f g : (ℕ → Fin F.p) → ℕ → ℝ) (hf : ∀ J y, |f J y| ≤ 1)
    (hg : ∀ J y, |g J y| ≤ 1)
    (E : Set (ℕ → Fin F.p)) {K : ℝ} (hK : 0 ≤ K)
    (he : ∀ J, J ∉ E → ∀ y ∈ S,
      let W := F.extendWord (fun i : Fin n => J i)
      shellWeight (F.idealDecrease n W - Real.log (X/Y) - Real.log (Y/y)) ≠ 0 →
      |f W y - g W y| ≤ K) :
    let T := fun φ => F.bandForm S n (F.frontTest X Y n d φ) (fun _ => m) (F.offset a)
    |T f - T g| ≤ 16 * F.p * F.letters.real E + K * T (fun _ _ => 1) := by
  intro T
  let b := fun J y => if |f J y - g J y| ≤ K then f J y else g J y
  have hb (J y) : |b J y| ≤ 1 := by unfold b; split; exact hf ..; exact hg ..
  have h₁ : |T f - T b| ≤ 16 * F.p * F.letters.real E := by
    apply F.band_change hq hY hS n _ _ (F.frontTest_le _ _ _ _ _ hf)
      (F.frontTest_le _ _ _ _ _ hb) _ _ (fun _ => hm) (fun _ => hm)
    intro J hJ y hy W
    by_cases hs : shellWeight (F.idealDecrease n W - Real.log (X/Y) - Real.log (Y/y)) = 0
    · simp [frontTest,hs]
    · have heq : b W y = f W y := ite_eq_left (he J hJ y hy hs)
      unfold frontTest
      split_ifs <;> simp [heq]
  refine (abs_sub_le _ (T b) _).trans (add_le_add h₁ ?_)
  unfold T bandForm
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun w _ => ?_)
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => ?_)
  let J := F.extendWord w
  have hb' : |b J y - g J y| ≤ K := by
    unfold b
    split
    · assumption
    · simpa using hK
  have hp := F.p_pos_real
  have hn : 0 ≤ shellWeight (F.idealDecrease n J - Real.log (X/Y) - Real.log (Y/y)) := by
    unfold shellWeight
    split <;> positivity
  have hh := residueDensity_nonneg F.q m y (F.offset a J)
  simp only [frontTest,← sub_div,← sub_mul]
  split
  · rw [← sub_mul,abs_div,abs_mul,abs_mul,abs_mul,abs_of_nonneg hn,abs_of_nonneg hh,
      abs_of_nonneg (by positivity : 0 ≤ ((F.p:ℝ)^n)⁻¹),abs_of_nonneg (Nat.cast_nonneg (α := ℝ) y)]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb' hn) (by positivity)) hh)
      (Nat.cast_nonneg _)).trans_eq (by unfold J; ring)
  · simp

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
