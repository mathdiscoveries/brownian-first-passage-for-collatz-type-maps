/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.CellVariation
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Periodic

/-!
# Residue densities and marked test functions
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
local notation:max "𝓔" q:max => AdicCompletion.eval (Ideal.span {((q : ℕ) : ℤ)}) ℤ

open scoped Classical

/-- Density on a residue class relative to the uniform law on residues. -/
noncomputable def residueDensity (q t y : ℕ) (x : QAdic q) : ℝ :=
  if 𝓔 q t x = 𝓔 q t (y : QAdic q) then (q : ℝ)^t else 0

/-- Convert a grid of marked masses back to an average over words. -/
theorem sum_cell_test {ι β : Type*} [Fintype ι] {q L t : ℕ} (hq : 0 < q)
    (ht : t ≤ L) (M : ι → β) (S : ι → ℕ) (x : ι → QAdic q) (c : ℝ)
    (Z : Finset β) (hZ : ∀ i, M i ∈ Z) (f : β → ℝ) (y : ℕ) :
    ∑ z ∈ Z, f z * ((q : ℝ)^L * cellMass q L t M S x c z y) =
      ∑ i, f (M i) * c * residueDensity q (min (S i) t) y (x i) := by
  simp only [cellMass,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (M i) (hZ i)]
  · unfold residueDensity
    by_cases h : 𝓔 q (min (S i) t) (x i) = 𝓔 q (min (S i) t) (y : QAdic q)
    · rw [ite_eq_left ⟨rfl,h.symm⟩,ite_eq_left h]
      have he : (q : ℝ)^L = (q : ℝ)^(L - min (S i) t) * (q : ℝ)^min (S i) t := by
        rw [← pow_add,Nat.sub_add_cancel ((min_le_right _ _).trans ht)]
      rw [he]
      field_simp
    · rw [ite_eq_right (fun ha => h ha.2.symm),ite_eq_right h]
      ring
  · intro z _ hz
    rw [ite_eq_right (fun h => hz h.1.symm),mul_zero,mul_zero]

/-- In R2, y is fixed while the marks range over Z. -/
theorem abs_test_change {β : Type*} (Z : Finset β) (P Q f : β → ℝ)
    (hf : ∀ z, |f z| ≤ 2) {T : ℝ} (hT : 0 ≤ T) :
    |(∑ z ∈ Z, f z * (T * P z)) - ∑ z ∈ Z, f z * (T * Q z)| ≤
      T * (2 * ∑ z ∈ Z, |P z - Q z|) := by
  rw [← sum_sub_distrib,mul_sum,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z _ => ?_)
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hT,mul_left_comm T]
  exact mul_le_mul_of_nonneg_right (hf z) (by positivity)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
