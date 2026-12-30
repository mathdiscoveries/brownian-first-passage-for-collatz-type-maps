/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ResidueBand
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.OneDigitRange

/-!
# Removing exceptional words from inverse sums
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped Classical

/-- Sum against the word law and the inverse landing weight. Here f includes the
logarithmic shell weight and the inequality tests. -/
noncomputable def bandForm (S : Finset ℕ) (n : ℕ) (f : (ℕ → Fin F.p) → ℕ → ℝ)
    (t : (ℕ → Fin F.p) → ℕ) (x : (ℕ → Fin F.p) → QAdic F.q) : ℝ :=
  ∑ w : Fin n → Fin F.p, ∑ y ∈ S, f (F.extendWord w) y * ((F.p : ℝ)^n)⁻¹ *
    residueDensity F.q (t (F.extendWord w)) y (x (F.extendWord w)) / y

/-- Compare two inverse sums agreeing outside a word event.
Their depths and offsets can both vary with the word. -/
theorem band_change (hq : 0 < F.q) {Y : ℝ} {S : Finset ℕ} (hY : 0 < Y)
    (hS : ∀ y ∈ S, Y / (2 * F.p) ≤ (y : ℝ) ∧ (y : ℝ) ≤ Y)
    (n : ℕ) (f g : (ℕ → Fin F.p) → ℕ → ℝ) (hf : ∀ J y, |f J y| ≤ 2)
    (hg : ∀ J y, |g J y| ≤ 2)
    (t u : (ℕ → Fin F.p) → ℕ) (ht : ∀ J, (F.q : ℝ)^(t J) ≤ Y)
    (hu : ∀ J, (F.q : ℝ)^(u J) ≤ Y)
    (x z : (ℕ → Fin F.p) → QAdic F.q)
    (E : Set (ℕ → Fin F.p))
    (he : ∀ J, J ∉ E → ∀ y ∈ S,
      let W := F.extendWord (fun i : Fin n => J i)
      f W y * residueDensity F.q (t W) y (x W) = g W y * residueDensity F.q (u W) y (z W)) :
    |F.bandForm S n f t x - F.bandForm S n g u z| ≤ 16 * F.p * F.letters.real E := by
  let A := fun J => ∑ y ∈ S, f J y * ((F.p : ℝ)^n)⁻¹ * residueDensity F.q (t J) y (x J) / y
  let B := fun J => ∑ y ∈ S, g J y * ((F.p : ℝ)^n)⁻¹ * residueDensity F.q (u J) y (z J) / y
  let P := fun w : Fin n → Fin F.p => A (F.extendWord w) ≠ B (F.extendWord w)
  have hsub : {J | P (fun i : Fin n => J i)} ⊆ E := by
    intro J hJ
    by_contra h
    apply hJ
    refine sum_congr rfl fun y hy => ?_
    rw [mul_right_comm (f _ y),mul_right_comm (g _ y),he J h y hy]
  have hp := measureReal_mono hsub (μ := F.letters)
  rw [F.letters_real_eq_card_words n P] at hp
  unfold bandForm
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ w : Fin n → Fin F.p, if P w then 16 * F.p / (F.p : ℝ)^n else 0 := by
      refine sum_le_sum fun w _ => ?_
      change |A (F.extendWord w) - B (F.extendWord w)| ≤ _
      split
      · refine (abs_sub _ _).trans ?_
        have ha : |A (F.extendWord w)| ≤ 8 * F.p / (F.p : ℝ)^n :=
          F.word_test_band hq hY hS (ht _) _ _ (hf _) n
        have hb : |B (F.extendWord w)| ≤ 8 * F.p / (F.p : ℝ)^n :=
          F.word_test_band hq hY hS (hu _) _ _ (hg _) n
        exact (add_le_add ha hb).trans (le_of_eq (by ring))
      · rename_i h
        rw [not_ne_iff.mp h,sub_self,abs_zero]
    _ = 16 * F.p * (((univ.filter P).card : ℝ) / (F.p : ℝ)^n) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
