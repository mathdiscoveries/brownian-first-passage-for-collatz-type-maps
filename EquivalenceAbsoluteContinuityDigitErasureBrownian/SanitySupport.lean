/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Probability.UniformOn

/-!
# Auxiliary estimates for the examples

Finite uniform laws and elementary analytic estimates used to test the
first-passage definitions on specific tables.
-/

public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian.Sanity

open EquivalenceAbsoluteContinuityDigitErasureBrownian
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal


/-- The threshold `h(t) = max{1, X^{1-t}}` lies in `[1, X]` for `0 ≤ t`. -/
theorem threshold_mem {X t : ℝ} (hX : 1 ≤ X) (ht : 0 ≤ t) :
    1 ≤ max 1 (X ^ (1 - t)) ∧ max 1 (X ^ (1 - t)) ≤ X := by
  refine ⟨le_max_left _ _, max_le hX ?_⟩
  calc X ^ (1 - t) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    _ = X := Real.rpow_one X

theorem four_le_rpow {L : ℝ} (hL : 256 ≤ L) : 4 ≤ L ^ ((1 : ℝ) / 2 - 1 / 4) := by
  calc (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 2 - 1 / 4) := by
        rw [show (256 : ℝ) = 4 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) hL (by norm_num)

theorem three_le_exp : (3 : ℝ) ≤ Real.exp 256 := by
  linarith [Real.add_one_le_exp (256 : ℝ)]

theorem one_lt_log_of_three_le {X : ℝ} (hX : 3 ≤ X) : 1 < Real.log X := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  exact lt_of_lt_of_le Real.exp_one_lt_three hX

/-- For every `c > 0`, `C` and `X₀` there is `X ≥ max(X₀, 3)` with `C (log X)^{-c} < 1`. -/
theorem exists_large {c : ℝ} (hc : 0 < c) (C X₀ : ℝ) :
    ∃ X : ℝ, X₀ ≤ X ∧ 3 ≤ X ∧ C * Real.log X ^ (-c) < 1 := by
  have h : Tendsto (fun X : ℝ => C * Real.log X ^ (-c)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hc).comp Real.tendsto_log_atTop).const_mul C
  obtain ⟨X, hX1, hX2⟩ :=
    ((eventually_ge_atTop (max X₀ 3)).and (h.eventually (gt_mem_nhds zero_lt_one))).exists
  exact ⟨X, le_of_max_le_left hX1, le_of_max_le_right hX1, hX2⟩

theorem uniformOn_fin_three (x : Fin 3) :
    uniformOn (Set.univ : Set (Fin 3)) {x} = 1 / 3 := by
  rw [uniformOn_univ, Measure.count_singleton]
  simp

theorem uniformOn_fin_two (x : Fin 2) : uniformOn (Set.univ : Set (Fin 2)) {x} = 1 / 2 := by
  rw [uniformOn_univ, Measure.count_singleton]
  simp

theorem shell_three_set :
    {n : ℕ | (3 : ℝ) ≤ n ∧ (n : ℝ) < 2 * 3} = ((({3, 4, 5} : Finset ℕ)) : Set ℕ) := by
  ext n
  simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : 3 ≤ n := by exact_mod_cast h1
    have h2' : n < 6 := by exact_mod_cast (by linarith : (n : ℝ) < 6)
    omega
  · rintro (rfl | rfl | rfl) <;> norm_num

end EquivalenceAbsoluteContinuityDigitErasureBrownian.Sanity
