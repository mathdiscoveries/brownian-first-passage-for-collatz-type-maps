/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.LocalBound

/-!
# Approximate harmonicity and branch shifts
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Unnormalized defect of the averaging equation for a random walk
whose increments are the entries of t. -/
noncomputable def walkDefect {p : ℕ} (t : Fin p → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j, (f (x + t j) - f x)

/-- The differences commute with averaging. This allows the same
defect estimate at a translate of the initial point. -/
theorem defect_difference {p : ℕ} (t : Fin p → ℝ) (f : ℝ → ℝ) (a x : ℝ) :
    walkDefect t (fun y => f (y+a) - f y) x =
      walkDefect t f (x+a) - walkDefect t f x := by
  unfold walkDefect
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [add_right_comm x (t i) a]
  ring

/-- Energy estimate behind the comparison of nearby renewal windows.
The auxiliary function combines the square and an absolute difference. -/
theorem defect_energy {p : ℕ} (t : Fin p → ℝ) (f : ℝ → ℝ) (i : Fin p)
    {B ε L : ℝ} (hL : 0 ≤ L) (hf : ∀ x, |f x| ≤ B)
    (he : ∀ x, |walkDefect t f x| ≤ ε) (x : ℝ) :
    (f (x+t i) - f x)^2 ≤ walkDefect t
      (fun y => (f y)^2 + L * |f (y+t i) - f y|) x + 2 * (B + L) * ε := by
  let g := fun y => f (y+t i) - f y
  have hd : |walkDefect t g x| ≤ 2 * ε := by
    rw [show walkDefect t g x = _ from defect_difference t f (t i) x]
    exact (abs_sub _ _).trans ((add_le_add (he _) (he _)).trans_eq (two_mul ε).symm)
  have hh : -(2*ε) ≤ walkDefect t (fun y => |g y|) x := by
    rcases le_total 0 (g x) with h|h
    · refine (abs_le.mp hd).1.trans (sum_le_sum fun j _ => ?_)
      dsimp only
      rw [abs_of_nonneg h]
      linarith [le_abs_self (g (x + t j))]
    · refine (neg_le_neg (abs_le.mp hd).2).trans ?_
      unfold walkDefect
      rw [← sum_neg_distrib]
      apply sum_le_sum
      intro j _
      dsimp only
      rw [abs_of_nonpos h]
      linarith [neg_le_abs (g (x + t j))]
  have hm : -(B * ε) ≤ f x * walkDefect t f x := by
    apply (abs_le.mp _).1
    rw [abs_mul]
    exact mul_le_mul (hf x) (he x) (abs_nonneg _) ((abs_nonneg _).trans (hf x))
  have eq : walkDefect t (fun y => (f y)^2 + L * |g y|) x =
      (∑ j, (f (x+t j) - f x)^2) + 2 * (f x * walkDefect t f x) +
        L * walkDefect t (fun y => |g y|) x := by
    unfold walkDefect
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq]
  have hi := single_le_sum (f := fun j => (f (x+t j) - f x)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  linarith [mul_le_mul_of_nonneg_left hh hL]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
