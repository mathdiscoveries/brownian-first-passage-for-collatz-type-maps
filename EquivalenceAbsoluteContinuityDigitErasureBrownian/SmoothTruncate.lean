/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.SmoothVolume
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# One-sided Lipschitz cutoff
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Cut off the test from below. Only the reference law needs a moment. -/
theorem smooth_truncate {P Q : Measure E} [IsProbabilityMeasure P] [IsGaussian Q]
    {b : ℝ} (hb : 1 ≤ b) (f : E → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hl : LipschitzWith 1 f) :
    ∃ g : E → ℝ, (∀ x, |g x| ≤ 1) ∧ LipschitzWith 1 g ∧ (∀ x, b ≤ ‖x‖ → g x = 0) ∧
      (∫ x, f x ∂Q) - (∫ x, f x ∂P) ≤ (∫ x, g x ∂Q) - (∫ x, g x ∂P) +
        ((∫ x, ‖x‖ ∂Q) + 1) / b := by
  have hb0 : 0 < b := by linarith
  let g := fun x => min (f x) (max 0 (b-‖x‖))
  have hl' : LipschitzWith 1 (fun x : E => b-‖x‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq,dist_eq_norm,abs_sub_comm] using abs_norm_sub_norm_le x y
  have hg : LipschitzWith 1 g := by simpa [g] using hl.min (hl'.const_max 0)
  have hle (x : E) : g x ≤ f x := min_le_left _ _
  have hge (x : E) : 0 ≤ g x := le_min (hf x).1 (le_max_left _ _)
  have hab (x : E) : |g x| ≤ 1 := by rw [abs_of_nonneg (hge x)]; exact (hle x).trans (hf x).2
  refine ⟨g,hab,hg,fun x hx => ?_,?_⟩
  · simp only [g,max_eq_left (sub_nonpos.mpr hx),min_eq_right (hf x).1]
  have hi (M : Measure E) [IsProbabilityMeasure M] : Integrable g M ∧ Integrable f M := by
    exact ⟨Integrable.of_bound hg.continuous.aestronglyMeasurable 1 (ae_of_all _ fun x => hab x),
      Integrable.of_bound hl.continuous.aestronglyMeasurable 1 (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hf x).1]; exact (hf x).2)⟩
  have hQ : Integrable (fun x : E => ‖x‖) Q := (show Integrable id Q from IsGaussian.integrable_id).norm
  have he : (∫ x, f x ∂Q) - (∫ x, g x ∂Q) ≤ ((∫ x, ‖x‖ ∂Q) + 1) / b := by
    rw [← integral_sub (hi Q).2 (hi Q).1]
    have h1 : (1:ℝ) = ∫ _ : E, (1:ℝ) ∂Q := by simp
    conv_rhs => rw [h1,← integral_add hQ (integrable_const _),← integral_div]
    refine integral_mono ((hi Q).2.sub (hi Q).1) ((hQ.add (integrable_const _)).div_const b)
      (fun x => ?_)
    dsimp only
    by_cases hx : ‖x‖+1 ≤ b
    · rw [show g x = f x from min_eq_left ((hf x).2.trans ((by linarith : 1 ≤ b-‖x‖).trans
        (le_max_right _ _))),sub_self]
      positivity
    exact (sub_le_self _ (hge x)).trans ((hf x).2.trans ((one_le_div hb0).mpr (le_of_not_ge hx)))
  linarith only [he, integral_mono (hi P).1 (hi P).2 hle]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
