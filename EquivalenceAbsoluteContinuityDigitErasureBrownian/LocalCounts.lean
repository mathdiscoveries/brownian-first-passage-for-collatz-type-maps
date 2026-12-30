/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.LocalPrefix

/-!
# Window boundary and the first-passage vector in Lemma 12
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

theorem prefixVec_exponent (k x j : ℕ) :
    |(F.wordSum (F.itinerary j x) : ℝ) - j * F.mu| ≤ ‖F.prefixVec k j (F.orbitZ x)‖ := by
  have hh := PiLp.norm_apply_le (F.prefixVec k j (F.orbitZ x)) none
  rw [Real.norm_eq_abs] at hh
  unfold wordSum itinerary
  rw [Fin.sum_univ_eq_sum_range (fun i => F.d (F.res (F.T^[i] x))) j]
  simpa [prefixVec, Yvec, orbitZ, sum_sub_distrib] using hh

/-- Delete windows that straddle the stopping time. -/
theorem prefixVec_word {k : ℕ} (hk : 1 ≤ k) (x : ℕ) (y : ℝ) (w : Fin k → Fin F.p) :
    let s := (F.tau y x).toNat
    |(F.wordCount k y x w : ℝ) - ((F.p : ℝ) ^ k)⁻¹ * s| ≤
      ‖F.prefixVec k s (F.orbitZ x)‖ + (k - 1 : ℝ) := by
  intro s
  let P (a : ℕ) := ∀ i : Fin k, F.res (F.T^[a + i] x) = w i
  let f (a : ℕ) : ℝ := if P a then 1 else 0
  have he : (F.wordCount k y x w : ℝ) = ∑ a ∈ range (s + 1 - k), f a := by
    have heq : F.wordCount k y x w = ((range (s + 1 - k)).filter P).card := by
      unfold wordCount
      congr 1
      ext a
      simp only [mem_filter, mem_range]
      change a < s + 1 ∧ a + k ≤ s ∧ P a ↔ a < s + 1 - k ∧ P a
      grind
    rw [heq, natCast_card_filter]
  have hs : s + 1 - k ≤ s := by omega
  have hc : ((Ico (s+1-k) s).card : ℝ) ≤ k - 1 := by
    rw [Nat.card_Ico, le_sub_iff_add_le]
    exact_mod_cast (show s - (s+1-k) + 1 ≤ k by omega)
  have htail : |∑ a ∈ Ico (s+1-k) s, f a| ≤ (k : ℝ) - 1 := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
      (g := fun _ => (1 : ℝ)) (fun i _ => ?_)).trans ?_)
    · unfold f; split <;> norm_num
    · simpa using hc
  have h1 := PiLp.norm_apply_le (F.prefixVec k s (F.orbitZ x)) (some w)
  rw [Real.norm_eq_abs] at h1
  have h2 : |(∑ a ∈ range s, f a) - s * ((F.p : ℝ) ^ k)⁻¹| ≤
      ‖F.prefixVec k s (F.orbitZ x)‖ := by
    have heq (a b : ℕ) : ((a : ℤ) + b).toNat = a + b := by omega
    simpa [prefixVec, Yvec, orbitZ, sum_sub_distrib, f, P, heq] using h1
  rw [← sum_range_add_sum_Ico f hs] at h2
  rw [he, mul_comm (((F.p : ℝ) ^ k)⁻¹)]
  rw [abs_le] at htail h2 ⊢
  constructor <;> linarith

theorem Vk_le_of_prefix {k : ℕ} (hk : 1 ≤ k) (x : ℕ) {X y W : ℝ}
    (ht : |((F.tau y x).toNat : ℝ) - Real.log (X/y) / F.v| ≤ W)
    (hp : ‖F.prefixVec k (F.tau y x).toNat (F.orbitZ x)‖ + (k - 1 : ℝ) ≤ W) :
    ‖F.Vk k X x y‖ ≤ Fintype.card (Option (Fin k → Fin F.p)) * W := by
  refine (euclidean_le_oneNorm _).trans ((sum_le_sum (g := fun _ => W) ?_).trans ?_)
  · intro o _
    cases o with
    | none => exact ht
    | some w => exact (F.prefixVec_word hk x y w).trans hp
  · simp

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
