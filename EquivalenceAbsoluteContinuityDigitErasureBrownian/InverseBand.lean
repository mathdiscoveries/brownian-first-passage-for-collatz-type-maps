/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.InverseCell

/-!
# Counting shifts of the real inequalities in Lemma 13
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- A uniform exponential envelope for the integer numerators in the inverse formula. -/
theorem realP_envelope (hF : F.Admissible) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (n : ℕ) (J : ℕ → Fin F.p), |(F.realP n J : ℝ)| ≤ A^n := by
  let R := ∑ j, |(F.r j : ℝ)|
  let A := 1 + (F.p : ℝ) + (F.q : ℝ)^F.dstar + R
  have hr : 0 ≤ R := sum_nonneg fun _ _ => abs_nonneg _
  have hq : (1 : ℝ) ≤ F.q := by exact_mod_cast (by have := hF.two_le_q; omega : 1 ≤ F.q)
  have ha : 1 ≤ A := by
    unfold A
    linarith [show (0:ℝ) ≤ (F.q : ℝ)^F.dstar by positivity]
  refine ⟨A,ha,fun n J => ?_⟩
  induction n with
  | zero => simp [realP]
  | succ n ih =>
    have he : (F.q : ℝ)^F.expSum n J ≤ A^n := by
      calc
        _ ≤ (F.q : ℝ)^(F.dstar*n) := pow_le_pow_right₀ hq (by
          rw [mul_comm]; exact F.expSum_le_mul_dstar n J)
        _ ≤ A^n := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (by positivity) (by unfold A; linarith) _
    have hj : |(F.r (J n) : ℝ)| ≤ R := single_le_sum (f := fun j => |(F.r j : ℝ)|)
      (fun _ _ => abs_nonneg _) (mem_univ _)
    rw [F.realP_succ]
    push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg F.p : (0:ℝ) ≤ _),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (F.q : ℝ)^F.expSum n J)]
    calc
      _ ≤ (F.p : ℝ)*A^n + A^n*R := by gcongr
      _ = A^n * ((F.p : ℝ) + R) := by ring
      _ ≤ A^(n+1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (by unfold A; linarith [show (0:ℝ) ≤ (F.q : ℝ)^F.dstar by positivity]) (by positivity)

/-- Count possible changes at one boundary by its two extreme integer endpoints. -/
theorem affine_band_card (S : Finset ℕ) {a M : ℝ} (ha : 1 ≤ a) (hM : 0 ≤ M) (b : ℝ) :
    (((S.filter fun y : ℕ => |a * (y : ℝ) - b| ≤ M).card) : ℝ) ≤ 2*M+1 := by
  let T := S.filter fun y : ℕ => |a * (y : ℝ) - b| ≤ M
  change (T.card : ℝ) ≤ _
  rcases T.eq_empty_or_nonempty with he|hne
  · rw [he, card_empty,Nat.cast_zero]; positivity
  let i := T.min' hne
  let j := T.max' hne
  have hi : i ∈ T := min'_mem _ _
  have hj : j ∈ T := max'_mem _ _
  have hij : i ≤ j := min'_le _ _ hj
  have hsub : T ⊆ Icc i j := fun x hx => mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hcast : (T.card : ℝ) ≤ ((j+1-i : ℕ) : ℝ) := by exact_mod_cast hc
  rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at hcast
  have h₁ := (abs_le.mp (mem_filter.mp hi).2).1
  have h₂ := (abs_le.mp (mem_filter.mp hj).2).2
  have h₃ : (i : ℝ) ≤ j := by exact_mod_cast hij
  nlinarith

/-- Boundary set for a single inequality after dropping the real offset. -/
noncomputable def inverseBand (S : Finset ℕ) (M z : ℝ) (J : ℕ → Fin F.p) (i : ℕ) : Finset ℕ :=
  S.filter fun y : ℕ => |(F.p : ℝ)^i * y - (F.q : ℝ)^F.expSum i J * z| ≤ M

/-- A union covering both source boundaries and all intermediate time tests. -/
noncomputable def inverseBands (S : Finset ℕ) (M X Y : ℝ) (J : ℕ → Fin F.p) (n : ℕ) :
    Finset ℕ :=
  F.inverseBand S M X J n ∪ F.inverseBand S M (2*X) J n ∪
    (range n).biUnion (F.inverseBand S M Y J)

theorem inverseBands_card (S : Finset ℕ) {M : ℝ} (hM : 0 ≤ M) (X Y : ℝ)
    (J : ℕ → Fin F.p) (n : ℕ) :
    ((F.inverseBands S M X Y J n).card : ℝ) ≤ (n+2 : ℝ)*(2*M+1) := by
  have hp : (1:ℝ) ≤ F.p := by exact_mod_cast (by have := F.hp; omega : 1 ≤ F.p)
  have h (z : ℝ) (i : ℕ) : ((F.inverseBand S M z J i).card : ℝ) ≤ 2*M+1 :=
    affine_band_card S (one_le_pow₀ hp) hM _
  have hu (A B : Finset ℕ) : ((A ∪ B).card : ℝ) ≤ (A.card : ℝ) + B.card := by
    exact_mod_cast card_union_le A B
  have hs : (((range n).biUnion (F.inverseBand S M Y J)).card : ℝ) ≤
      (n:ℝ)*(2*M+1) := by
    calc
      _ ≤ ∑ i ∈ range n, ((F.inverseBand S M Y J i).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ _i ∈ range n, (2*M+1) := sum_le_sum fun i _ => h Y i
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  unfold inverseBands
  exact (hu _ _).trans ((add_le_add ((hu _ _).trans (add_le_add (h X n) (h (2*X) n))) hs).trans
    (by linarith))

/-- The inverse cell with the real offsets removed from the inequalities only. -/
def idealCell (X Y : ℝ) (n y : ℕ) (J : ℕ → Fin F.p) : Prop :=
  (y : ℝ) ≤ Y ∧
  AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ (F.expSum n J) (F.offset n J) =
    Submodule.Quotient.mk (y : ℤ) ∧
  (F.q : ℝ)^F.expSum n J * X ≤ (F.p : ℝ)^n * y ∧
  (F.p : ℝ)^n * y < (F.q : ℝ)^F.expSum n J * (2*X) ∧
  ∀ i, 1 ≤ i → i < n → (F.q : ℝ)^F.expSum i J * Y < (F.p : ℝ)^i * y

/-- Strict and weak tests are stable off the same closed band. -/
theorem off_band {S : Finset ℕ} {M z : ℝ} {J : ℕ → Fin F.p} {i y : ℕ}
    (hy : y ∈ S) (hm : |(F.realP i J : ℝ)| ≤ M) (h : y ∉ F.inverseBand S M z J i) :
    ((F.q : ℝ)^F.expSum i J * z ≤ F.inverseNumerator i J y ↔
      (F.q : ℝ)^F.expSum i J * z ≤ (F.p : ℝ)^i * y) ∧
    ((F.q : ℝ)^F.expSum i J * z < F.inverseNumerator i J y ↔
      (F.q : ℝ)^F.expSum i J * z < (F.p : ℝ)^i * y) := by
  simp only [inverseBand,mem_filter,hy,true_and,not_le] at h
  unfold inverseNumerator
  push_cast
  rw [abs_le] at hm
  rcases lt_abs.mp h with h|h <;> constructor <;> constructor <;> intro ha <;> linarith

theorem idealCell_off_bands {S : Finset ℕ} {M X Y : ℝ} {J : ℕ → Fin F.p} {n y : ℕ}
    (hy : y ∈ S) (hm : ∀ i ≤ n, |(F.realP i J : ℝ)| ≤ M)
    (h : y ∉ F.inverseBands S M X Y J n) :
    F.inverseCell X Y n y J ↔ F.idealCell X Y n y J := by
  simp only [inverseBands,mem_union,mem_biUnion,mem_range,not_or,not_exists,not_and] at h
  have h₁ := (F.off_band hy (hm n le_rfl) h.1.1).1
  have h₂ := not_congr (F.off_band hy (hm n le_rfl) h.1.2).1
  simp only [not_le] at h₂
  unfold inverseCell idealCell
  rw [h₁,h₂]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi =>
      (F.off_band hy (hm i hi.le) (h.2 i hi)).2

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
