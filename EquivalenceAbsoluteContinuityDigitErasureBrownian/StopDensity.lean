/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BandChange

/-!
# Refreshing digits and stopping the offset prefix
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
local notation:max "𝓔" q:max => AdicCompletion.eval (Ideal.span {((q : ℕ) : ℤ)}) ℤ

/-- R3. Once b letters supply m digits, the refreshed density uses only their offset. -/
theorem stop_density (hq : 0 < F.q) {Y : ℝ} {S : Finset ℕ} (hY : 0 < Y)
    (hS : ∀ y ∈ S, Y / (2 * F.p) ≤ (y : ℝ) ∧ (y : ℝ) ≤ Y)
    {b n m : ℕ} (hb : b ≤ n) (hm : (F.q : ℝ)^m ≤ Y)
    (f : (ℕ → Fin F.p) → ℕ → ℝ) (hf : ∀ J y, |f J y| ≤ 2) :
    |F.bandForm S n f (fun J => min (F.expSum n J) m) (F.offset n) -
     F.bandForm S n f (fun _ => m) (F.offset b)| ≤
     16 * F.p * F.letters.real {J | F.expSum b J < m} := by
  have hq1 : (1 : ℝ) ≤ F.q := by exact_mod_cast hq
  refine F.band_change hq hY hS n f f hf hf _ _
    (fun J => le_trans (pow_le_pow_right₀ hq1 (min_le_right _ _)) hm)
    (fun _ => hm) _ _ _ ?_
  intro J hJ y _
  let W := F.extendWord (fun i : Fin n => J i)
  have h : m ≤ F.expSum b W := by
    rw [F.expSum_congr (F.extendWord_restrict (n := n) J) b hb]
    exact le_of_not_gt hJ
  dsimp only
  rw [min_eq_right (h.trans (F.expSum_mono W hb))]
  unfold residueDensity
  rw [F.eval_offset_eq W h hb]

/-- R2 with the same summation order as the inverse formula. -/
theorem refresh_density (hq : 0 < F.q) {Y : ℝ} {S : Finset ℕ} (hY : 0 < Y)
    (hS : ∀ y ∈ S, Y / (2 * F.p) ≤ (y : ℝ) ∧ (y : ℝ) ≤ Y)
    (k : ℕ) (δ : ℝ) (n m L : ℕ) (hnL : n * F.dstar ≤ L) (hmL : m ≤ L)
    (hT : (F.q : ℝ) ^ L ≤ Y) (f : ℕ → Marks F.p k → ℝ) (hf : ∀ y z, |f y z| ≤ 2) :
    let g := fun J y => f y (F.marks k δ n m J)
    |F.bandForm S n g (F.expSum n) (F.offset n) -
     F.bandForm S n g (fun J => min (F.expSum n J) m) (F.offset n)| ≤
     16 * F.p * F.markedTV k δ n m := by
  have h := F.weighted_erasure hq hY hS k δ n m L hnL hmL hT f hf
  have he : ∀ J, min (F.expSum n J) L = F.expSum n J :=
    fun J => min_eq_left ((F.expSum_le_mul_dstar n _).trans hnL)
  simp only [cutDensity,he,sum_div] at h
  rw [sum_comm, sum_comm (s := S)] at h
  exact h

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
