/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BrownProduct

/-!
# Continuing a Brownian path by time inversion
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The original process is stopped at time one. -/
noncomputable def stopTime (t : ℝ≥0) : unitInterval :=
  ⟨min (t:ℝ) 1, le_min t.2 zero_le_one, min_le_right _ _⟩

/-- Reciprocal of the time bounded below by one. -/
noncomputable def backTime (t : ℝ≥0) : unitInterval :=
  ⟨(max (t:ℝ) 1)⁻¹, by positivity, inv_le_one_of_one_le₀ (le_max_right _ _)⟩

/-- Time inversion applied to the tied-down process in the second copy. -/
noncomputable def extraPath (X : unitInterval → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  max (t:ℝ) 1 * X (backTime t) ω - X 1 ω

variable {X : unitInterval → Ω → ℝ}

theorem gaussian_extraPath (hg : IsGaussianProcess X P) :
    IsGaussianProcess (extraPath X) P := by
  classical
  apply hg.of_isGaussianProcess
  intro t
  refine ⟨{backTime t, 1},
    { toFun := fun x => max (t:ℝ) 1 * x ⟨backTime t, by simp⟩ - x ⟨1, by simp⟩
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp; ring }, ?_⟩
  intro ω
  rfl

theorem extraPath_mean (hg : IsGaussianProcess X P)
    (hm : ∀ t, ∫ ω, X t ω ∂P = 0) (t : ℝ≥0) :
    ∫ ω, extraPath X t ω ∂P = 0 := by
  have hi (u) := (hg.hasGaussianLaw_eval u).integrable
  unfold extraPath
  rw [integral_sub ((hi _).const_mul _) (hi _), integral_const_mul, hm, hm, mul_zero, sub_zero]

/-- The second copy contributes exactly the part of the covariance
past time one. -/
theorem extraPath_moment (hg : IsGaussianProcess X P)
    (hc : ∀ s t, ∫ ω, X s ω * X t ω ∂P = min (s:ℝ) (t:ℝ))
    (s t : ℝ≥0) (hst : s ≤ t) :
    ∫ ω, extraPath X s ω * extraPath X t ω ∂P = max (s:ℝ) 1 - 1 := by
  have hi (u v) : Integrable (fun ω => X u ω * X v ω) P :=
    (hg.hasGaussianLaw_eval u).memLp_two.integrable_mul (hg.hasGaussianLaw_eval v).memLp_two
  have hs : 0 < max (s:ℝ) 1 := by positivity
  have ht : 0 < max (t:ℝ) 1 := by positivity
  have hle : (backTime t : ℝ) ≤ (backTime s : ℝ) :=
    (inv_le_inv₀ ht hs).mpr (max_le_max (show (s:ℝ) ≤ t from hst) le_rfl)
  simp only [extraPath, sub_mul]
  simp only [mul_sub, mul_assoc]
  simp_rw [mul_left_comm (X _ _) (max (t:ℝ) 1)]
  erw [integral_sub (((hi _ _).const_mul _ |>.const_mul _).sub ((hi _ _).const_mul _))
    (((hi _ _).const_mul _).sub (hi _ _)), integral_sub ((hi _ _).const_mul _ |>.const_mul _)
      ((hi _ _).const_mul _), integral_sub ((hi _ _).const_mul _) (hi _ _)]
  simp only [integral_const_mul,hc,show ((1:unitInterval):ℝ) = 1 from rfl,min_eq_right hle,
    min_eq_left (backTime s).2.2,min_eq_right (backTime t).2.2,min_self]
  change max (s:ℝ) 1 * (max (t:ℝ) 1 * (max (t:ℝ) 1)⁻¹) -
    max (s:ℝ) 1 * (max (s:ℝ) 1)⁻¹ - (max (t:ℝ) 1 * (max (t:ℝ) 1)⁻¹ - 1) = _
  rw [mul_inv_cancel₀ ht.ne',mul_inv_cancel₀ hs.ne',mul_one,sub_self,sub_zero]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
