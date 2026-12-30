/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Independent sums of Gaussian processes
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem gaussian_pull {Ω' E : Type} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E]
    {X : Ω → E} {f : Ω' → Ω} (h : HasGaussianLaw X P)
    (hf : MeasurePreserving f Q P) : HasGaussianLaw (X ∘ f) Q := by
  have hx := h.aemeasurable
  refine ⟨hx.comp_quasiMeasurePreserving hf.quasiMeasurePreserving, ?_⟩
  have hy : AEMeasurable X (Q.map f) := by rwa [hf.map_eq]
  rw [← hy.map_map_of_aemeasurable hf.measurable.aemeasurable,
    hf.map_eq]
  exact h.isGaussian_map

/-- Sum independent processes on a product space, allowing
only almost everywhere measurability of each evaluation. -/
theorem gaussian_sum_prod {T : Type} {X Y : T → Ω → ℝ} (hx : IsGaussianProcess X P)
    (hy : IsGaussianProcess Y P) :
    IsGaussianProcess (fun t (ω : Ω × Ω) => X t ω.1 + Y t ω.2) (P.prod P) where
  hasGaussianLaw I := by
    have ha := hx.hasGaussianLaw I
    have hb := hy.hasGaussianLaw I
    exact ((indepFun_prod₀ ha.aemeasurable hb.aemeasurable).hasGaussianLaw
      (gaussian_pull ha measurePreserving_fst)
      (gaussian_pull hb measurePreserving_snd)).fun_add

/-- Mixed moments vanish by integration over the two copies separately. -/
theorem sum_prod_moment {T : Type} {X Y : T → Ω → ℝ} (hx : IsGaussianProcess X P)
    (hy : IsGaussianProcess Y P) (hm : ∀ t, ∫ ω, X t ω ∂P = 0) (s t : T) :
    ∫ ω, (X s ω.1 + Y s ω.2) * (X t ω.1 + Y t ω.2) ∂P.prod P =
    (∫ ω, X s ω * X t ω ∂P) + ∫ ω, Y s ω * Y t ω ∂P := by
  have ha (u) := (gaussian_pull (hx.hasGaussianLaw_eval u)
    (measurePreserving_fst (ν := P))).memLp_two
  have hb (u) := (gaussian_pull (hy.hasGaussianLaw_eval u)
    (measurePreserving_snd (μ := P))).memLp_two
  simp only [add_mul]
  simp only [mul_add]
  erw [integral_add ((ha s).integrable_mul (ha t) |>.add ((ha s).integrable_mul (hb t)))
    ((hb s).integrable_mul (ha t) |>.add ((hb s).integrable_mul (hb t))),
    integral_add ((ha s).integrable_mul (ha t)) ((ha s).integrable_mul (hb t)),
    integral_add ((hb s).integrable_mul (ha t)) ((hb s).integrable_mul (hb t))]
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [integral_fun_fst (fun ω => X s ω * X t ω),
      integral_fun_snd (fun ω => Y s ω * Y t ω), integral_prod_mul (X s) (Y t)]
  simp_rw [mul_comm (Y s _) (X t _)]
  rw [integral_prod_mul (X t) (Y s)]
  simp [hm]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
