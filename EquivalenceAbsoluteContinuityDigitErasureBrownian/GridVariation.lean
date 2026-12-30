/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ResidueDensity

/-!
# Weighted variation over the landing band
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
local notation:max "𝓔" q:max => AdicCompletion.eval (Ideal.span {((q : ℕ) : ℤ)}) ℤ

/-- A marked grid cell evaluated at a natural landing height. -/
noncomputable def gridMass {k : ℕ} (P : Measure (Marks F.p k × QAdic F.q))
    (L y : ℕ) (z : Marks F.p k) : ℝ :=
  P.real ({z} ×ˢ cyl F.q L (𝓔 F.q L (y : QAdic F.q)))

theorem gridMass_mod {k : ℕ} (P : Measure (Marks F.p k × QAdic F.q))
    (L y : ℕ) (z : Marks F.p k) :
    F.gridMass P L y z = F.gridMass P L (y % F.q ^ L) z := by
  unfold gridMass
  rw [eval_natCast_mod le_rfl y]

/-- The height sum in R2, prior to substituting the word formulas for both laws. -/
theorem grid_variation (hq : 0 < F.q) {Y : ℝ} {S : Finset ℕ} (hY : 0 < Y)
    (hS : ∀ y ∈ S, Y / (2 * F.p) ≤ (y : ℝ) ∧ (y : ℝ) ≤ Y)
    (k : ℕ) (δ : ℝ) (n m L : ℕ) (hT : (F.q : ℝ) ^ L ≤ Y)
    (Z : Finset (Marks F.p k)) (f : ℕ → Marks F.p k → ℝ) (hf : ∀ y z, |f y z| ≤ 2) :
    |(∑ y ∈ S, (∑ z ∈ Z, f y z * ((F.q : ℝ)^L *
        F.gridMass (F.markedLaw k δ n m) L y z)) / y) -
      ∑ y ∈ S, (∑ z ∈ Z, f y z * ((F.q : ℝ)^L *
        F.gridMass (F.refreshedLaw k δ n m) L y z)) / y| ≤ 16 * F.p * F.markedTV k δ n m := by
  let P := F.gridMass (F.markedLaw k δ n m) L
  let Q := F.gridMass (F.refreshedLaw k δ n m) L
  let g := fun y => (F.q : ℝ)^L * (2 * ∑ z ∈ Z, |P y z - Q y z|)
  have hmod : ∀ y, g y = g (y % F.q ^ L) := by
    intro y
    unfold g P Q
    congr 2
    refine sum_congr rfl fun z _ => ?_
    rw [F.gridMass_mod _ L y, F.gridMass_mod (F.refreshedLaw k δ n m) L y]
  have hd : ∑ z ∈ Z, ∑ y ∈ range (F.q ^ L), |P y z - Q y z| ≤ 2 * F.markedTV k δ n m :=
    F.sum_cells_le_markedTV hq k δ n m L Z
  have havg : ∑ y ∈ range (F.q ^ L), g y ≤ ((F.q ^ L : ℕ) : ℝ) * (4 * F.markedTV k δ n m) := by
    unfold g
    rw [← mul_sum, ← mul_sum, sum_comm, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    ((F.periodic_average_le hY hS (pow_pos hq L) (by exact_mod_cast hT)
      g (fun y => by unfold g; positivity) hmod havg).trans (le_of_eq (by ring))))
  refine sum_le_sum fun y _ => ?_
  rw [← sub_div,abs_div,abs_of_nonneg (show (0 : ℝ) ≤ y from Nat.cast_nonneg y)]
  exact div_le_div_of_nonneg_right (abs_test_change Z (P y) (Q y) (f y) (hf y)
    (by positivity)) (by positivity)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
