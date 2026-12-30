/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.LocalCounts
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PathTimes

/-!
# Changing the terminal height in the path vector
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Only new window endpoints can change an overlapping count. -/
theorem word_increment (x k : ℕ) (w : Fin k → Fin F.p) {y z : ℝ}
    (ht : (F.tau z x).toNat ≤ (F.tau y x).toNat) :
    0 ≤ (F.wordCount k y x w : ℝ) - F.wordCount k z x w ∧
      (F.wordCount k y x w : ℝ) - F.wordCount k z x w ≤
        ((F.tau y x).toNat : ℝ) - (F.tau z x).toNat := by
  let P (a : ℕ) := ∀ i : Fin k, F.res (F.T^[a + i] x) = w i
  have he (u : ℝ) : F.wordCount k u x w =
      ((range ((F.tau u x).toNat + 1 - k)).filter P).card := by
    unfold wordCount
    congr 1
    ext a
    simp only [mem_filter, mem_range]
    unfold P
    grind
  rw [he,he]
  let a := (F.tau z x).toNat + 1 - k
  let b := (F.tau y x).toNat + 1 - k
  have hab : a ≤ b := by unfold a b; omega
  have h := filter_subset_filter P (range_mono hab)
  have hs : (range b).filter P \ (range a).filter P ⊆ Ico a b := by
    intro i hi
    rw [mem_Ico]
    grind
  have hc := card_le_card hs
  rw [card_sdiff_of_subset h,Nat.card_Ico] at hc
  have hu := card_le_card h
  refine ⟨sub_nonneg.mpr (Nat.cast_le.mpr hu),?_⟩
  rw [← Nat.cast_sub hu,← Nat.cast_sub ht]
  exact Nat.cast_le.mpr (hc.trans (by unfold a b; omega))

theorem vector_increment (x k : ℕ) {X y z L : ℝ} (hv : 0 < F.v)
    (hX : 0 < X) (hy : 1 ≤ y) (hyz : y ≤ z)
    (ht : (F.tau z x).toNat ≤ (F.tau y x).toNat)
    (hL : ((F.tau y x).toNat : ℝ) - (F.tau z x).toNat ≤ L) :
    ‖F.Vk k X x y - F.Vk k X x z‖ ≤
      Fintype.card (Option (Fin k → Fin F.p)) * (L + z / F.v) := by
  have hy' : 0 < y := by linarith
  have hz : 0 < z := hy'.trans_le hyz
  have ht' : ((F.tau z x).toNat : ℝ) ≤ (F.tau y x).toNat := by exact_mod_cast ht
  refine (euclidean_le_oneNorm _).trans ((sum_le_sum (g := fun _ => L + z/F.v) ?_).trans ?_)
  · intro o _
    cases o with
    | none =>
      change |(_ - Real.log (X/y)/F.v) - (_ - Real.log (X/z)/F.v)| ≤ _
      rw [Real.log_div hX.ne' hy'.ne', Real.log_div hX.ne' hz.ne', abs_le]
      have hm := Real.log_le_log hy' hyz
      have hb := Real.log_le_sub_one_of_pos hz
      have hh := Real.log_nonneg hy
      simp only [sub_div]
      have hu := div_le_div_of_nonneg_right (show Real.log z ≤ z by linarith) hv.le
      have hh' := div_le_div_of_nonneg_right hm hv.le
      have := div_nonneg hh hv.le
      constructor <;> linarith
    | some w =>
      let p := ((F.p:ℝ)^k)⁻¹
      have hp : p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀
        (show 1 ≤ (F.p:ℝ) by exact_mod_cast (show 1 ≤ F.p by have := F.hp; omega)))
      have hp' : 0 ≤ p := by unfold p; positivity
      have hd := F.word_increment x k w ht
      change |((F.wordCount k y x w : ℝ) - p*(F.tau y x).toNat) -
        ((F.wordCount k z x w : ℝ) - p*(F.tau z x).toNat)| ≤ _
      have := div_nonneg hz.le hv.le
      rw [abs_le]
      constructor <;> nlinarith [hd.1,hd.2]
  · rw [sum_const,card_univ,nsmul_eq_mul]

/-- On landing at a finite endpoint with a short remaining journey,
compare every level in the two floor conventions at once. -/
theorem path_floor (x k : ℕ) {X y z : ℝ} (hv : 0 < F.v)
    (hX : 0 < X) (hy : 1 ≤ y) (hyz : y ≤ z)
    (ht : F.tau y x ≠ ⊤) (hs : F.hit z x ∉ F.slowLanding y (z^2)) (w : ℝ) :
    ‖F.Vk k X x (max y w) - F.Vk k X x (max z w)‖ ≤
      Fintype.card (Option (Fin k → Fin F.p)) * (z^2 + z / F.v) := by
  have hz : 0 < z := by linarith
  rcases le_total z w with hw | hw
  · rw [max_eq_right (hyz.trans hw),max_eq_right hw,sub_self,norm_zero]
    positivity
  rw [max_eq_left hw]
  have h := F.time_split (le_max_left y w) ht
  have hb := F.time_split (max_le hyz hw) h.1
  have hu := F.time_split hyz ht
  apply F.vector_increment x k hv hX (hy.trans (le_max_left _ _)) (max_le hyz hw)
  · exact (Nat.le_add_right ..).trans hb.2.ge
  have hs' : ((F.tau y (F.T^[(F.tau z x).toNat] x)).toNat : ℝ) ≤ z^2 :=
    le_of_not_gt fun he => hs ⟨_,by rw [hit,ite_eq_right hu.1],he⟩
  have ha : ((F.tau (max y w) x).toNat : ℝ) ≤ (F.tau y x).toNat :=
    Nat.cast_le.mpr ((Nat.le_add_right ..).trans h.2.ge)
  rw [hu.2,Nat.cast_add] at ha
  linarith

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
