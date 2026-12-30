/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PathVector

/-!
# Splicing overlapping counts at a common entrance
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Count starts without imposing a terminal boundary. -/
noncomputable def runningWord {k : ℕ} (w : Fin k → Fin F.p) (x n : ℕ) : ℝ :=
  ∑ a ∈ range n, if ∀ i : Fin k, F.res (F.T^[a+i] x) = w i then (1:ℝ) else 0

theorem running_error {k : ℕ} (hk : 1 ≤ k) (w : Fin k → Fin F.p) (x : ℕ) (z : ℝ) :
    |(F.wordCount k z x w : ℝ) - F.runningWord w x (F.tau z x).toNat| ≤ k := by
  let n := (F.tau z x).toNat
  let P (a : ℕ) := ∀ i : Fin k, F.res (F.T^[a+i] x) = w i
  have he : F.wordCount k z x w = ((range (n+1-k)).filter P).card := by
    unfold wordCount
    congr 1
    ext a
    simp only [mem_filter,mem_range]
    unfold n P
    grind
  let f (a : ℕ) : ℝ := if P a then 1 else 0
  rw [he,natCast_card_filter]
  change |(∑ a ∈ range (n+1-k), f a) - ∑ a ∈ range n, f a| ≤ _
  rw [← sum_range_add_sum_Ico f (show n+1-k ≤ n by omega),sub_add_cancel_left,abs_neg]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans ?_)
  · intro i hi
    unfold f
    split <;> norm_num
  · rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (by omega)

theorem running_split {k : ℕ} (w : Fin k → Fin F.p) {x : ℕ} {y z : ℝ}
    (hyz : y ≤ z) (ht : F.tau y x ≠ ⊤) :
    F.runningWord w x (F.tau y x).toNat = F.runningWord w x (F.tau z x).toNat +
    F.runningWord w (F.T^[(F.tau z x).toNat] x)
      (F.tau y (F.T^[(F.tau z x).toNat] x)).toNat := by
  unfold runningWord
  rw [(F.time_split hyz ht).2,sum_range_add]
  simp only [← Function.iterate_add_apply,add_assoc,add_left_comm,add_comm]

/-- The two itineraries have a common tail below a matched entrance. -/
theorem splice_vector {k : ℕ} (hk : 1 ≤ k) {x x' : ℕ} {X X' y z : ℝ}
    (hX : 0 < X) (hX' : 0 < X') (hy : 0 < y) (hyz : y ≤ z)
    (ht : F.tau y x ≠ ⊤) (ht' : F.tau y x' ≠ ⊤) (he : F.hit z x = F.hit z x') :
    ‖(F.Vk k X x y - F.Vk k X x z) - (F.Vk k X' x' y - F.Vk k X' x' z)‖ ≤
      Fintype.card (Option (Fin k → Fin F.p)) * (4*(k : ℝ)) := by
  rw [hit,hit,ite_eq_right (F.time_split hyz ht).1,ite_eq_right (F.time_split hyz ht').1] at he
  have hh := Height.height.inj he
  have ha := (F.time_split hyz ht).2
  have hb := (F.time_split hyz ht').2
  rw [hh] at ha
  refine (euclidean_le_oneNorm _).trans ((sum_le_sum (g := fun _ => 4*(k:ℝ)) ?_).trans ?_)
  · intro o _
    simp only [PiLp.sub_apply,Vk]
    cases o with
    | none =>
      have hz := hy.trans_le hyz
      simp only [ha,hb,Nat.cast_add,Real.log_div hX.ne' hy.ne',Real.log_div hX.ne' hz.ne',
        Real.log_div hX'.ne' hy.ne',Real.log_div hX'.ne' hz.ne']
      ring_nf
      simp
    | some w =>
      have he' := F.running_split w hyz ht
      rw [hh] at he'
      have he'' := F.running_split w hyz ht'
      have a := abs_le.mp (F.running_error hk w x y)
      have b := abs_le.mp (F.running_error hk w x z)
      have c := abs_le.mp (F.running_error hk w x' y)
      have d := abs_le.mp (F.running_error hk w x' z)
      simp only [ha,hb,Nat.cast_add]
      rw [abs_le]
      constructor <;> linarith
  · rw [sum_const,card_univ,nsmul_eq_mul]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
