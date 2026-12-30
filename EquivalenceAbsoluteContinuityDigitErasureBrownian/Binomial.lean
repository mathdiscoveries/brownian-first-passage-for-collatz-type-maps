/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.LocalBound

public import Mathlib.Data.Nat.Choose.Sum
/-!
# Adjacent fair binomial masses on the full lattice
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- The entries between a binomial coefficient and its reflection
pay for its distance from the middle of the row. -/
theorem choose_displacement_left {n j : ℕ} (hj : 2*j ≤ n) :
    (n - 2*j) * n.choose j ≤ 2^n := by
  have hm (k : ℕ) (hk : j ≤ k) (hl : k ≤ n/2) : n.choose j ≤ n.choose k := by
    induction hk with
    | refl => exact le_rfl
    | step h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hb : ∀ k ∈ Icc j (n-j), n.choose j ≤ n.choose k := by
    intro k hk
    obtain ⟨h,h'⟩ := mem_Icc.mp hk
    by_cases hl : k ≤ n/2
    · exact hm k h hl
    · rw [← Nat.choose_symm (by omega : k ≤ n)]
      exact hm _ (by omega) (by omega)
  calc
    _ ≤ ∑ _ ∈ Icc j (n-j), n.choose j := by
      rw [sum_const, Nat.card_Icc, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ ∑ i ∈ Icc j (n-j), n.choose i := sum_le_sum hb
    _ ≤ ∑ i ∈ range (n+1), n.choose i := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; omega)
      intro k hk
      exact mem_range.mpr (by have := (mem_Icc.mp hk).2; omega)
    _ = _ := Nat.sum_range_choose n

/-- Symmetric form used at both endpoints of the support. -/
theorem choose_displacement {n j : ℕ} (hj : j ≤ n) :
    |(n : ℝ) - 2*j| * n.choose j ≤ (2:ℝ)^n := by
  rcases le_total (2*j) n with h|h
  · have he : |(n : ℝ) - 2*j| = ((n - 2*j : ℕ) : ℝ) := by
      rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h : (2:ℝ)*j ≤ n))]
      push_cast
      rfl
    rw [he]
    exact_mod_cast choose_displacement_left h
  · have hh : 2*(n-j) ≤ n := by omega
    have he : |(n : ℝ) - 2*j| = ((n - 2*(n-j) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hh,Nat.cast_mul,Nat.cast_sub hj,abs_of_nonpos
        (sub_nonpos.mpr (by exact_mod_cast h : (n:ℝ) ≤ 2*j))]
      push_cast
      ring
    rw [he, ← Nat.choose_symm hj]
    exact_mod_cast choose_displacement_left hh

/-- Fair binomial masses on the whole integer lattice. -/
noncomputable def fairBin (m : ℕ) (i : ℤ) : ℝ :=
  if 0 ≤ i then (m.choose i.toNat : ℝ) / (2:ℝ)^m else 0

/-- Pascal's identity with the weight that gives the discrete derivative. -/
theorem fairBin_adjacent_nat (m i : ℕ) (hi : i ≤ m) :
    |fairBin m (i+1) - fairBin m i| ≤ 2 / (m+1 : ℝ) := by
  have h : (m.choose (i+1) : ℝ) * (m+1) =
      ((m+1).choose (i+1) : ℝ) * ((m:ℝ)+1-(i+1)) := by
    have he := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq m (i+1))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at he
    push_cast at he
    exact he
  have h' : (m+1 : ℝ) * (m.choose i : ℝ) = ((m+1).choose (i+1) : ℝ) * (i+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m i
  have hd := choose_displacement (Nat.succ_le_succ hi)
  push_cast at hd
  simp only [fairBin, Int.natCast_nonneg, show 0 ≤ (i:ℤ)+1 by omega, ite_true,
    Int.toNat_natCast, show ((i:ℤ)+1).toNat = i+1 by omega]
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^m),
    div_le_div_iff₀ (by positivity) (by positivity), ← abs_of_pos
      (by positivity : (0:ℝ) < m+1), ← abs_mul]
  rw [show ((m.choose (i+1) : ℝ) - m.choose i) * (m+1) =
      ((m:ℝ)+1 - 2*(i+1)) * (↑((m+1).choose (i+1)) : ℝ) by linarith,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg ((m+1).choose (i+1)) : (0:ℝ) ≤ ↑((m+1).choose (i+1)))]
  simpa [pow_succ,mul_comm] using hd

/-- Lemma 2(b), including the two jumps to zero outside the support. -/
theorem fairBin_adjacent (m : ℕ) (i : ℤ) :
    |fairBin m (i+1) - fairBin m i| ≤ 2 / (m+1 : ℝ) := by
  rcases lt_trichotomy i (-1) with h|rfl|h
  · simp only [fairBin,ite_eq_right (by omega : ¬0 ≤ i+1),ite_eq_right (by omega : ¬0 ≤ i),
      sub_zero,abs_zero]
    positivity
  · simpa [fairBin] using fairBin_adjacent_nat m m le_rfl
  lift i to ℕ using (by omega : 0 ≤ i)
  by_cases hi : i ≤ m
  · exact fairBin_adjacent_nat m i hi
  simp [fairBin, Nat.choose_eq_zero_of_lt (by omega : m < i),
    Nat.choose_eq_zero_of_lt (by omega : m < i+1),show ((i:ℤ)+1).toNat = i+1 by omega]
  positivity

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
