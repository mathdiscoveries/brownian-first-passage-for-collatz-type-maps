/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkEnergy

/-!
# A uniform shift bound by an approximate maximum principle
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- A maximum principle on the whole real line. An approximate
maximizer suffices even for discontinuous interval tests. -/
theorem walk_shift {p : ℕ} (t : Fin p → ℝ) (f : ℝ → ℝ) (i : Fin p)
    {B ε L : ℝ} (hL : 0 < L) (hε : 0 < ε) (hf : ∀ x, |f x| ≤ B)
    (he : ∀ x, |walkDefect t f x| ≤ ε) (x : ℝ) :
    |f (x+t i) - f x| ≤ (B^2 + ε) / L +
      Real.sqrt ((p + 2 * (B + L)) * ε) := by
  let g (y : ℝ) := (f y)^2 + L * |f (y+t i) - f y|
  have hg : BddAbove (Set.range g) := by
    refine ⟨B^2 + L * (B + B), ?_⟩
    rintro _ ⟨y,rfl⟩
    refine add_le_add (sq_le_sq.mpr ((hf y).trans (le_abs_self _))) ?_
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hf _) (hf _))) hL.le
  obtain ⟨z,hz⟩ := exists_lt_of_lt_ciSup (f := g) (sub_lt_self (⨆ y, g y) hε)
  have hu (y : ℝ) : g y - g z ≤ ε := by linarith [le_ciSup hg y]
  have hh : walkDefect t g z ≤ p * ε := by
    refine (sum_le_sum fun j _ => hu (z + t j)).trans_eq ?_
    simp
  have hsq : (f (z+t i) - f z)^2 ≤ (p + 2 * (B + L)) * ε := by
    have hh' := defect_energy t f i hL.le hf he z
    change _ ≤ walkDefect t g z + _ at hh'
    linarith
  have hr := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs] at hr
  have hm := mul_le_mul_of_nonneg_left hr hL.le
  rw [← sub_le_iff_le_add, le_div_iff₀ hL]
  have hz' := hu x
  unfold g at hz'
  linarith [sq_le_sq.mpr ((hf z).trans (le_abs_self _)), sq_nonneg (f x)]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
