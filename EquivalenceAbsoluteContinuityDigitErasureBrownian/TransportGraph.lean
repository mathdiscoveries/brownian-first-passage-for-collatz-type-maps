/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TransportMix
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Lifting finite assignments to the target measure space
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
variable {I J Ω : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] [MeasurableSpace Ω]

theorem integral_cells (Q : Measure Ω) [IsProbabilityMeasure Q] {s : Ω → J}
    (hs : Measurable s) (f : J → ℝ) :
    (∫ x, f (s x) ∂Q) = ∑ j, (Q.map s).real {j} * f j := by
  have : IsProbabilityMeasure (Q.map s) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  rw [← integral_map hs.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  rfl

/-- Lift an assignment on the cells to a graph measure over the original target. -/
theorem graph_plan (Q : Measure Ω) [IsProbabilityMeasure Q] {s : Ω → J}
    (hs : Measurable s) {D : Set (I × Ω)} (hD : MeasurableSet D)
    {c : I → J → ℝ} (hc : ∀ i ω, D.indicator (fun _ => (1 : ℝ)) (i,ω) = c i (s ω)) :
    Set.range (planPoint (fun j => (Q.map s).real {j}) c) ⊆ planSet I Q D := by
  classical
  rintro _ ⟨d,rfl⟩
  let T := fun ω => (d (s ω),ω)
  have ht : Measurable T := ((measurable_of_countable d).comp hs).prodMk measurable_id
  refine ⟨Q.map T,(Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance,?_,fun i => ?_,?_⟩
  · rw [Measure.map_map measurable_snd ht]
    exact Measure.map_id
  · have hA : MeasurableSet ((Prod.fst : I × Ω → I) ⁻¹' {i}) :=
      measurable_fst (measurableSet_singleton i)
    rw [← integral_indicator_one hA,Pi.one_def,integral_map ht.aemeasurable
      ((measurable_const (a := (1:ℝ))).indicator hA).aestronglyMeasurable]
    simp only [planPoint,Prod.fst_sum,Prod.smul_fst,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine Eq.trans ?_ (integral_cells Q hs (fun j => (Pi.single (d j) (1:ℝ) : I → ℝ) i))
    apply integral_congr_ae
    filter_upwards with ω
    simp [T,Set.indicator,Pi.single_apply,eq_comm]
  · rw [← integral_indicator_one hD,Pi.one_def,integral_map ht.aemeasurable
      ((measurable_const (a := (1:ℝ))).indicator hD).aestronglyMeasurable]
    simp only [planPoint,Prod.snd_sum,Prod.smul_snd,smul_eq_mul]
    refine Eq.trans ?_ (integral_cells Q hs (fun j => c (d j) j))
    apply integral_congr_ae
    filter_upwards with ω
    exact hc (d (s ω)) ω

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
