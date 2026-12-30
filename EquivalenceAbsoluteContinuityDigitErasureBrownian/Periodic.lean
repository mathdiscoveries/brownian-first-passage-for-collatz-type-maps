/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.InverseWeight

/-!
# Periodic sums over the landing band
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Count the possible quotients in a single residue class for (5.3). -/
theorem residue_count {S : Finset ℕ} {Y : ℝ} (hY : 0 ≤ Y) (hS : ∀ y ∈ S, (y : ℝ) ≤ Y)
    {T : ℕ} (hT : 0 < T) (u : ℕ) :
    ((S.filter fun y => y % T = u).card : ℝ) ≤ 1 + Y / T := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hle : (S.filter fun y => y % T = u).card ≤ (range (⌊Y / T⌋₊ + 1)).card := by
    apply card_le_card_of_injOn (fun y => y / T)
    · intro y hy
      obtain ⟨hy,_⟩ := mem_filter.mp hy
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      apply (le_div_iff₀ ht).mpr
      exact le_trans (by exact_mod_cast Nat.div_mul_le_self y T : ((y / T : ℕ) : ℝ) * T ≤ y)
        (hS _ hy)
    · intro x hx y hy h
      have hxy := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      change x / T = y / T at h
      calc
        x = x % T + T * (x / T) := (Nat.mod_add_div x T).symm
        _ = y := by rw [hxy, h, Nat.mod_add_div]
  rw [card_range] at hle
  refine le_trans (Nat.cast_le.mpr hle) ?_
  push_cast
  linarith [Nat.floor_le (div_nonneg hY ht.le)]

/-- Equation (5.3), with an arbitrary finite subset of the landing band. -/
theorem periodic_sum_le {S : Finset ℕ} {Y : ℝ} (hY : 0 < Y) (hp : 0 < F.p)
    (hS : ∀ y ∈ S, Y / (2 * F.p) ≤ (y : ℝ) ∧ (y : ℝ) ≤ Y)
    {T : ℕ} (hT : 0 < T) (g : ℕ → ℝ) (hg : ∀ y, 0 ≤ g y)
    (hmod : ∀ y, g y = g (y % T)) :
    ∑ y ∈ S, g y / (y : ℝ) ≤ 2 * F.p * (1 + T / Y) / T * ∑ u ∈ range T, g u := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hp' : (0 : ℝ) < F.p := by exact_mod_cast hp
  rw [← sum_fiberwise_of_maps_to (s := S) (t := range T) (g := fun y => y % T)
    (fun y _ => mem_range.mpr (Nat.mod_lt _ hT)), mul_sum]
  refine sum_le_sum fun u _ => ?_
  let D := S.filter fun y => y % T = u
  calc
    _ ≤ ∑ _y ∈ D, g u / (Y / (2 * F.p)) := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨h1,h2⟩ := mem_filter.mp hy
      rw [hmod y,h2]
      exact div_le_div_of_nonneg_left (hg u) (by positivity) (hS y h1).1
    _ = D.card * (g u / (Y / (2 * F.p))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (1 + Y / T) * (g u / (Y / (2 * F.p))) :=
      mul_le_mul_of_nonneg_right (residue_count hY.le (fun y hy => (hS y hy).2) hT u)
        (div_nonneg (hg u) (by positivity))
    _ = _ := by field_simp; ring

/-- A period no larger than the top of the band costs at most a factor four times p. -/
theorem periodic_average_le {S : Finset ℕ} {Y c : ℝ} (hY : 0 < Y)
    (hS : ∀ y ∈ S, Y / (2 * F.p) ≤ (y : ℝ) ∧ (y : ℝ) ≤ Y)
    {T : ℕ} (hT : 0 < T) (hTY : (T : ℝ) ≤ Y) (g : ℕ → ℝ) (hg : ∀ y, 0 ≤ g y)
    (hmod : ∀ y, g y = g (y % T)) (havg : ∑ u ∈ range T, g u ≤ T * c) :
    ∑ y ∈ S, g y / (y : ℝ) ≤ 4 * F.p * c := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  refine (F.periodic_sum_le hY (by have := F.hp; omega) hS hT g hg hmod).trans ?_
  calc
    _ ≤ 2 * F.p * (1 + 1) / (T : ℝ) * (T * c) := by
      have h := (div_le_one hY).mpr hTY
      exact mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_right h _) (by positivity)) ht.le) havg
        (sum_nonneg fun i _ => hg i) (by positivity)
    _ = _ := by field_simp; ring

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
