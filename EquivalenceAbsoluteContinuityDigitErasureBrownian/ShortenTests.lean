/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.StopDensity
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.FrontTest

/-!
# Truncating the crossing conditions in the inverse sum
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped Classical

/-- The word-only exception in R1. -/
def lateViolation (a n : ℕ) : Set (ℕ → Fin F.p) :=
  {J | ∃ i, a < i ∧ i < n ∧ F.idealDecrease i J ≤ Real.log (2 * F.p)}

/-- R1. The upper bound on the residual logarithm is uniform over the landing band. -/
theorem shorten_tests (hq : 0 < F.q) {Y : ℝ} {S : Finset ℕ} (hY : 0 < Y)
    (hS : ∀ y ∈ S, Y / (2 * F.p) ≤ (y : ℝ) ∧ (y : ℝ) ≤ Y)
    (X : ℝ) {n a : ℕ} (ha : a < n) (ht : (F.q : ℝ)^(n * F.dstar) ≤ Y)
    (f : (ℕ → Fin F.p) → ℕ → ℝ) (hf : ∀ J y, |f J y| ≤ 1) :
    |F.bandForm S n (F.frontTest X Y n (n-1) f) (F.expSum n) (F.offset n) -
     F.bandForm S n (F.frontTest X Y n a f) (F.expSum n) (F.offset n)| ≤
      16 * F.p * F.letters.real (F.lateViolation a n) := by
  have hp := F.p_pos_real
  have hq1 : (1 : ℝ) ≤ F.q := by exact_mod_cast hq
  have hqY : ∀ J, (F.q : ℝ)^(F.expSum n J) ≤ Y := fun J =>
    (pow_le_pow_right₀ hq1 (F.expSum_le_mul_dstar n J)).trans ht
  refine F.band_change hq hY hS n _ _ (F.frontTest_le X Y n _ f hf)
    (F.frontTest_le X Y n _ f hf) _ _ hqY hqY _ _ _ ?_
  intro J hJ y hy
  let W := F.extendWord (fun i : Fin n => J i)
  have hy0 : 0 < (y : ℝ) := lt_of_lt_of_le (by positivity) (hS y hy).1
  have hlog : Real.log (Y/y) ≤ Real.log (2 * F.p) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hy0,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (hS y hy).1
  have he : (∀ i, 1 ≤ i → i ≤ n-1 → Real.log (Y/y) < F.idealDecrease i W) ↔
      ∀ i, 1 ≤ i → i ≤ a → Real.log (Y/y) < F.idealDecrease i W := by
    constructor
    · exact fun h i h1 h2 => h i h1 (by omega)
    intro h i h1 h2
    by_cases hi : i ≤ a
    · exact h i h1 hi
    have hd : F.idealDecrease i W = F.idealDecrease i J := by
      unfold idealDecrease
      rw [F.expSum_congr (F.extendWord_restrict (n := n) J) i (by omega)]
    rw [hd]
    exact hlog.trans_lt (lt_of_not_ge fun h' => hJ ⟨i,by omega,by omega,h'⟩)
  dsimp only
  unfold frontTest
  rw [he]

/-- Recover the original inverse sum before R1. -/
theorem bandForm_inverse (X Y : ℝ) (S : Finset ℕ) (n : ℕ)
    (f : (ℕ → Fin F.p) → ℕ → ℝ) :
    F.bandForm S n (F.frontTest X Y n (n-1) f) (F.expSum n) (F.offset n) =
    ∑ w : Fin n → Fin F.p, ∑ y ∈ S,
      f (F.extendWord w) y * F.inverseWeight X Y n y (F.extendWord w) := by
  refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
  let J := F.extendWord w
  have he : (∀ i, 1 ≤ i → i ≤ n-1 → Real.log (Y/y) < F.idealDecrease i J) ↔
      ∀ i, 1 ≤ i → i < n → Real.log (Y/y) < F.idealDecrease i J := by
    constructor <;> intro h i h1 h2 <;> exact h i h1 (by omega)
  unfold frontTest inverseWeight residueDensity
  rw [he]
  split_ifs <;> first | ring1 | (exfalso; tauto)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
