/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BrownTime

/-!
# Extending a unit-interval motion to all nonnegative times
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
open scoped NNReal ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The original path up to time one, followed by the independent
continuation constructed from a second path on the same interval. -/
noncomputable def longPath (X : unitInterval → Ω → ℝ) (t : ℝ≥0) (ω : Ω × Ω) : ℝ :=
  X (stopTime t) ω.1 + extraPath X t ω.2

omit [MeasurableSpace Ω] in
theorem longPath_eq (X : unitInterval → Ω → ℝ) (t : ℝ≥0) (ht : t ≤ 1) (ω : Ω × Ω) :
    longPath X t ω = X ⟨t, t.2, ht⟩ ω.1 := by
  have ht' : (t:ℝ) ≤ 1 := ht
  have he : backTime t = 1 := Subtype.ext (by simp [backTime, max_eq_right ht'])
  have he' : stopTime t = ⟨t, t.2, ht⟩ := Subtype.ext (min_eq_left ht')
  simp [longPath, extraPath, he, he', max_eq_right ht']

theorem brownian_longPath {X : unitInterval → Ω → ℝ} (hg : IsGaussianProcess X P)
    (hm : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hc : ∀ s t, ∫ ω, X s ω * X t ω ∂P = min (s:ℝ) (t:ℝ))
    (hct : ∀ᵐ ω ∂P, Continuous fun t => X t ω) :
    IsBrownianReal (longPath X) (P.prod P) := by
  have h1 := hg.comp_right stopTime
  have h2 := gaussian_extraPath hg
  have hG : IsGaussianProcess (longPath X) (P.prod P) := gaussian_sum_prod h1 h2
  have hM (t) : ∫ ω, longPath X t ω ∂P.prod P = 0 := by
    unfold longPath
    erw [integral_add (gaussian_pull (hg.hasGaussianLaw_eval (stopTime t))
      (measurePreserving_fst (ν := P))).integrable
      (gaussian_pull (h2.hasGaussianLaw_eval t) (measurePreserving_snd (μ := P))).integrable]
    simp only [Function.comp_apply]
    rw [integral_fun_fst,integral_fun_snd,hm,extraPath_mean hg hm]
    simp
  refine ⟨hG.isPreBrownianReal_of_covariance hM ?_, ?_⟩
  · intro s t hst
    rw [covariance_eq_sub (hG.hasGaussianLaw_eval s).memLp_two
      (hG.hasGaussianLaw_eval t).memLp_two, hM, zero_mul, sub_zero]
    refine (sum_prod_moment h1 h2 (fun u => hm _) s t).trans ?_
    simp only [Function.comp_apply,hc,extraPath_moment hg hc s t hst]
    have hst' : (s:ℝ) ≤ t := hst
    change min (min (s:ℝ) 1) (min (t:ℝ) 1) + _ = _
    rw [min_eq_left (min_le_min hst' le_rfl)]
    linarith [min_add_max (s:ℝ) 1]
  · filter_upwards [(measurePreserving_fst (ν := P)).quasiMeasurePreserving.ae hct,
      (measurePreserving_snd (μ := P)).quasiMeasurePreserving.ae hct] with ω hω hω'
    have hs : Continuous stopTime := by unfold stopTime; fun_prop
    have hb : Continuous backTime := by
      unfold backTime
      exact Continuous.subtype_mk (Continuous.inv₀ (by fun_prop) (by intro; positivity)) _
    exact (hω.comp hs).add (((show Continuous (fun t : ℝ≥0 => max (t:ℝ) 1) by
      fun_prop).mul (hω'.comp hb)).sub continuous_const)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
