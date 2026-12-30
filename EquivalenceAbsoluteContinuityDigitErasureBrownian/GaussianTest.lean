/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TransportLanding
public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn

/-!
# Testing a product of a height law and a vector law
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

variable {α : Type*} [MeasurableSpace α]

theorem unit_integrable {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hm : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h x).1]; exact (h x).2)

theorem integral_unit_tv (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} (hm : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x ∂μ) - (∫ x, f x ∂ν) ≤ tvSup μ ν := by
  obtain ⟨s,hs⟩ := exists_isHahnDecomposition ν μ
  have h1 := integral_mono_measure hs.ge_on_compl (ae_of_all _ fun x => (h x).1)
    (unit_integrable hm h)
  have h2 := integral_mono_measure hs.le_on (f := fun x => 1 - f x)
    (ae_of_all _ fun x => sub_nonneg.mpr (h x).2)
    ((integrable_const _).sub (unit_integrable hm h))
  rw [integral_sub (integrable_const _) (unit_integrable hm h),
    integral_sub (integrable_const _) (unit_integrable hm h),setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h2
  rw [← integral_add_compl hs.measurableSet (unit_integrable (μ := μ) hm h),
    ← integral_add_compl hs.measurableSet (unit_integrable (μ := ν) hm h)]
  linarith only [h1,h2,(abs_le.mp (le_tvSup μ ν hs.measurableSet)).2]

variable {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]

/-- Evaluate the test on a target retaining additional random variables. -/
theorem labelled_integral {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Height} [IsProbabilityMeasure μ] {Q : Measure E} [IsProbabilityMeasure Q]
    {B : Ω → Height} {Z : Ω → E} (hB : Measurable B) (hZ : Measurable Z)
    (h : P.map (fun ω => (B ω,Z ω)) = μ.prod Q)
    {φ : Height → E → ℝ} (hm : ∀ y, Measurable (φ y))
    (hf : ∀ y x, φ y x ∈ Set.Icc (0:ℝ) 1) :
    (∫ ω, φ (B ω) (Z ω) ∂P) = ∫ y, (∫ x, φ y x ∂Q) ∂μ := by
  have : MeasurableSingletonClass Height := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have := height_countable
  have hm' : Measurable (Function.uncurry φ) := measurable_from_prod_countable_right hm
  change _ = ∫ y, (∫ x, Function.uncurry φ (y,x) ∂Q) ∂μ
  rw [← integral_prod (Function.uncurry φ) (unit_integrable hm' (fun p => hf p.1 p.2)),
    ← h,integral_map (hB.prodMk hZ).aemeasurable hm'.aestronglyMeasurable]
  rfl

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
