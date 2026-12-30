/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BrownProduct

/-!
# Continuous Gaussian processes under products and time changes
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
open scoped NNReal ProbabilityTheory
variable {ι Ω Ξ : Type} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {X : ℝ → Ω → EuclideanSpace ℝ ι} {Y : ℝ → Ξ → EuclideanSpace ℝ ι}
  {C D : ℝ → ℝ → ι → ι → ℝ} {S : Matrix ι ι ℝ}

/-- Continuous centered vector Gaussian process with prescribed second moments.
We use versions with measurable evaluations and paths vanishing at zero. -/
structure MotionData (G : ℝ → Ω → EuclideanSpace ℝ ι)
    (K : ℝ → ℝ → ι → ι → ℝ) (μ : Measure Ω) : Prop where
  gaussian : IsGaussianProcess G μ
  meas : ∀ t, Measurable (G t)
  zero : ∀ ω, G 0 ω = 0
  cont : ∀ ω, Continuous fun t => G t ω
  mean : ∀ t i, ∫ ω, G t ω i ∂μ = 0
  cov : ∀ s t i j, ∫ ω, G s ω i * G t ω j ∂μ = K s t i j

/-- Brownian second moments, extending the process by zero to negative times. -/
noncomputable def motionCov (S : Matrix ι ι ℝ) (s t : ℝ) (i j : ι) : ℝ :=
  max (min s t) 0 * S i j

omit [IsProbabilityMeasure P] in
theorem MotionData.coord (h : MotionData X C P) (t : ℝ) (i : ι) :
    HasGaussianLaw (fun ω => X t ω i) P :=
  (h.gaussian.hasGaussianLaw_eval t).map (PiLp.proj 2 (fun _ => ℝ) i)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem MotionData.pull {f : Ξ → Ω} (h : MotionData X C P)
    (hf : MeasurePreserving f Q P) : MotionData (fun t => X t ∘ f) C Q where
  gaussian := ⟨fun I => gaussian_pull (h.gaussian.hasGaussianLaw I) hf⟩
  meas t := (h.meas t).comp hf.measurable
  zero ω := h.zero (f ω)
  cont ω := h.cont (f ω)
  mean t i := (hf.hasLaw.integral_comp (h.coord t i).aemeasurable.aestronglyMeasurable).trans
    (h.mean t i)
  cov s t i j := (hf.hasLaw.integral_comp
    ((h.coord s i).aemeasurable.mul (h.coord t j).aemeasurable).aestronglyMeasurable).trans
    (h.cov s t i j)

omit [IsProbabilityMeasure P] in
theorem MotionData.time (h : MotionData X C P) {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : f 0 = 0) :
    MotionData (X ∘ f) (fun s t => C (f s) (f t)) P where
  gaussian := h.gaussian.comp_right f
  meas t := h.meas _
  zero ω := by simp [h0,h.zero]
  cont ω := (h.cont ω).comp hf
  mean t i := h.mean _ _
  cov s t i j := h.cov _ _ _ _

theorem MotionData.add (h : MotionData X C P) (g : MotionData Y D Q) :
    MotionData (fun t (ω : Ω × Ξ) => X t ω.1 + Y t ω.2)
      (fun s t i j => C s t i j + D s t i j) (P.prod Q) where
  gaussian := by
    constructor
    intro I
    have ha := h.gaussian.hasGaussianLaw I
    have hb := g.gaussian.hasGaussianLaw I
    exact ((indepFun_prod₀ ha.aemeasurable hb.aemeasurable).hasGaussianLaw
      (gaussian_pull ha measurePreserving_fst)
      (gaussian_pull hb measurePreserving_snd)).fun_add
  meas t := ((h.meas t).comp measurable_fst).add ((g.meas t).comp measurable_snd)
  zero ω := by simp [h.zero,g.zero]
  cont ω := (h.cont ω.1).add (g.cont ω.2)
  mean t i := by
    simp only [PiLp.add_apply]
    erw [integral_add (gaussian_pull (h.coord t i) measurePreserving_fst).integrable
      (gaussian_pull (g.coord t i) measurePreserving_snd).integrable]
    simp only [Function.comp_apply]
    rw [integral_fun_fst (fun ω => X t ω i),integral_fun_snd (fun ω => Y t ω i),h.mean,g.mean,smul_zero,smul_zero,add_zero]
  cov s t i j := by
    have ha (u l) := (gaussian_pull (h.coord u l) (measurePreserving_fst (ν := Q))).memLp_two
    have hb (u l) := (gaussian_pull (g.coord u l) (measurePreserving_snd (μ := P))).memLp_two
    simp only [PiLp.add_apply,add_mul]
    simp only [mul_add]
    erw [integral_add (((ha s i).integrable_mul (ha t j)).add
        ((ha s i).integrable_mul (hb t j))) (((hb s i).integrable_mul (ha t j)).add
        ((hb s i).integrable_mul (hb t j))),
      integral_add ((ha s i).integrable_mul (ha t j)) ((ha s i).integrable_mul (hb t j)),
      integral_add ((hb s i).integrable_mul (ha t j)) ((hb s i).integrable_mul (hb t j))]
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [integral_fun_fst (fun ω => X s ω i * X t ω j),
      integral_fun_snd (fun ω => Y s ω i * Y t ω j),
      integral_prod_mul (fun ω => X s ω i) (fun ω => Y t ω j)]
    simp_rw [mul_comm (Y s _ i) (X t _ j)]
    rw [integral_prod_mul (fun ω => X t ω j) (fun ω => Y s ω i)]
    simp [h.mean,h.cov,g.cov]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
