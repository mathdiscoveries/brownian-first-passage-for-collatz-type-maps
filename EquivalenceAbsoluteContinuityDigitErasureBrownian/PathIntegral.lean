/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Comparing bounded expectations outside exceptional events
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Exceptional events may involve a supremum over all real times.
Estimate their cost using an outer measure cover. -/
theorem integral_bad_set {f g : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (hg : AEStronglyMeasurable g P) {M ε : ℝ} (hε : 0 < ε)
    (h1 : ∀ ω, |f ω| ≤ M) (h2 : ∀ ω, |g ω| ≤ M) (A : Set Ω)
    (h : ∀ᵐ ω ∂P, ω ∉ A → |f ω - g ω| ≤ ε) :
    |(∫ ω, f ω ∂P) - ∫ ω, g ω ∂P| ≤ ε + 2*M*P.real A := by
  classical
  have hf' : Integrable f P := .of_bound hf M (.of_forall fun ω => h1 ω)
  have hg' : Integrable g P := .of_bound hg M (.of_forall fun ω => h2 ω)
  let B := toMeasurable P A
  have hm : MeasurableSet B := measurableSet_toMeasurable ..
  have hi := (integrable_const (μ := P) ε).add
    ((integrable_const (μ := P) (2*M)).indicator hm)
  rw [← integral_sub hf' hg', ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [h] with ω hw
    simp only [Pi.add_apply, Real.norm_eq_abs]
    by_cases ha : ω ∈ B
    · rw [Set.indicator_of_mem ha]
      exact (abs_sub _ _).trans (by linarith [h1 ω,h2 ω])
    rw [Set.indicator_of_notMem ha,add_zero]
    exact hw fun he => ha (subset_toMeasurable P A he)
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hm),
    integral_const,probReal_univ,one_smul,integral_indicator_const _ hm,smul_eq_mul]
  simp only [B,Measure.real,measure_toMeasurable]
  exact le_of_eq (by ring)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
