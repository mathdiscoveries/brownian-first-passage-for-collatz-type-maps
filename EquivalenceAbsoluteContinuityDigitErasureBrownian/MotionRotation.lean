/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PathDecode
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Rotation invariance on continuous path space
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

local notation "E" => C(unitInterval, EuclideanSpace ℝ ι)

/-- Test product rotation through finite lists of evaluations at dense times. -/
theorem motion_rotation {μ : Measure E} [IsProbabilityMeasure μ]
    (h : ∀ I : Finset (ℕ × ι), ∀ θ : ℝ,
      let ν := μ.map (fun g : E => I.restrict (pathSample g))
      (ν.prod ν).map (ContinuousLinearMap.rotation θ) = ν.prod ν)
    (θ : ℝ) : (μ.prod μ).map (ContinuousLinearMap.rotation θ) = μ.prod μ := by
  let J := fun (z : E × E) (i : ℕ × ι) => (pathSample z.1 i,pathSample z.2 i)
  have hj : MeasurableEmbedding J := by
    apply Continuous.measurableEmbedding
    · unfold J pathSample
      fun_prop
    intro z z' he
    exact Prod.ext (path_embedding.injective (funext fun i => congrArg Prod.fst (congrFun he i)))
      (path_embedding.injective (funext fun i => congrArg Prod.snd (congrFun he i)))
  apply hj.map_injective
  have ha := isProjectiveLimit_map (X := fun i z => J z i) (hj.measurable.aemeasurable (μ :=
    (μ.prod μ).map (ContinuousLinearMap.rotation θ)))
  have hb := isProjectiveLimit_map (X := fun i z => J z i) (hj.measurable.aemeasurable (μ := μ.prod μ))
  have he (I : Finset (ℕ × ι)) :
      ((μ.prod μ).map (ContinuousLinearMap.rotation θ)).map (fun z => I.restrict (fun i => J z i)) =
      (μ.prod μ).map (fun z => I.restrict (fun i => J z i)) := by
    let f := fun g : E => I.restrict (pathSample g)
    let g := fun z : (I → ℝ) × (I → ℝ) => fun i => (z.1 i,z.2 i)
    have hf : Measurable f := I.measurable_restrict.comp path_embedding.measurable
    have hg : Measurable g := by unfold g; fun_prop
    have e := congrArg (Measure.map g) (h I θ)
    let rot := (ContinuousLinearMap.rotation θ : ((I → ℝ) × (I → ℝ)) →L[ℝ] _)
    have hr : Measurable rot := rot.continuous.measurable
    rw [Measure.map_prod_map _ _ hf hf,Measure.map_map hg hr,
      Measure.map_map (hg.comp hr) (hf.prodMap hf),
      Measure.map_map hg (hf.prodMap hf)] at e
    change ((μ.prod μ).map (ContinuousLinearMap.rotation θ)).map (g ∘ Prod.map f f) = _
    rw [Measure.map_map (hg.comp (hf.prodMap hf)) (by fun_prop)]
    exact e
  simp_rw [he] at ha
  exact ha.unique hb

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
