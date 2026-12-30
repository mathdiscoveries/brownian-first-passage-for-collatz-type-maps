/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.GridVariation

/-!
# Erasure for tests in the inverse sum
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped Classical

/-- Conditional density in R2 with an upper cutoff t on the number of retained digits. -/
noncomputable def cutDensity (n y t : ℕ) (J : ℕ → Fin F.p) : ℝ :=
  residueDensity F.q (min (F.expSum n J) t) y (F.offset n J)

/-- Lemma 14, R2 for a fixed time. The mark includes the revealed prefix.
The test can vary with the height and the entire mark. -/
theorem weighted_erasure (hq : 0 < F.q) {Y : ℝ} {S : Finset ℕ} (hY : 0 < Y)
    (hS : ∀ y ∈ S, Y / (2 * F.p) ≤ (y : ℝ) ∧ (y : ℝ) ≤ Y)
    (k : ℕ) (δ : ℝ) (n m L : ℕ) (hnL : n * F.dstar ≤ L) (hmL : m ≤ L)
    (hT : (F.q : ℝ) ^ L ≤ Y) (f : ℕ → Marks F.p k → ℝ) (hf : ∀ y z, |f y z| ≤ 2) :
    |(∑ y ∈ S, (∑ w : Fin n → Fin F.p, f y (F.marks k δ n m (F.extendWord w)) *
      ((F.p : ℝ)^n)⁻¹ * F.cutDensity n y L (F.extendWord w)) / y) -
    ∑ y ∈ S, (∑ w : Fin n → Fin F.p, f y (F.marks k δ n m (F.extendWord w)) *
      ((F.p : ℝ)^n)⁻¹ * F.cutDensity n y m (F.extendWord w)) / y| ≤
      16 * F.p * F.markedTV k δ n m := by
  let M := fun w : Fin n → Fin F.p => F.marks k δ n m (F.extendWord w)
  let Z := univ.image M
  have hZ : ∀ w, M w ∈ Z := fun w => mem_image_of_mem M (mem_univ w)
  have h := F.grid_variation hq hY hS k δ n m L hT Z f hf
  let s := fun w : Fin n → Fin F.p => F.expSum n (F.extendWord w)
  let x := fun w : Fin n → Fin F.p => F.offset n (F.extendWord w)
  have hP : ∀ y z, F.gridMass (F.markedLaw k δ n m) L y z =
      cellMass F.q L L M s x ((F.p : ℝ)^n)⁻¹ z y :=
    fun y z => F.markedLaw_real_cell hq hnL z y
  have hQ : ∀ y z, F.gridMass (F.refreshedLaw k δ n m) L y z =
      cellMass F.q L m M s x ((F.p : ℝ)^n)⁻¹ z y :=
    fun y z => F.refreshedLaw_real_cell hq hmL z y
  simp only [hP,hQ, sum_cell_test hq (le_refl L) M s x _ Z hZ,
    sum_cell_test hq hmL M s x _ Z hZ] at h
  exact h

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
