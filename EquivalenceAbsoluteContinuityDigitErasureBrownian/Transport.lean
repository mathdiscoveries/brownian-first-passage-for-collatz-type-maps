/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TransportGraph

/-!
# Coupling a finite law to a general target with a measurable failure event
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
variable {I Ω : Type} [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
  [Nonempty I] [MeasurableSpace Ω]

/-- Finite-source coupling criterion. Tests are ordered on the good pairs.
Only the target test needs an explicit measurability assumption. -/
theorem finite_transport (P : Measure I) (Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {D : Set (I × Ω)} (hD : MeasurableSet D) {ε : ℝ}
    (ht : ∀ (f : I → ℝ) (g : Ω → ℝ), Measurable g →
      (∀ i, f i ∈ Set.Icc (0:ℝ) 1) → (∀ ω, g ω ∈ Set.Icc (0:ℝ) 1) →
      (∀ i ω, (i,ω) ∉ D → f i ≤ g ω) → (∫ i, f i ∂P) ≤ (∫ ω, g ω ∂Q) + ε) :
    ∃ μ : Measure (I × Ω), IsProbabilityMeasure μ ∧ μ.map Prod.fst = P ∧
      μ.map Prod.snd = Q ∧ μ.real D ≤ ε := by
  classical
  let s := fun ω i => if (i,ω) ∈ D then (1 : Fin 2) else 0
  let c := fun i (j : I → Fin 2) => if j i = 1 then (1 : ℝ) else 0
  have hs : Measurable s := Measurable.of_eval fun i =>
    Measurable.ite (((measurable_const (a := i)).prodMk measurable_id) hD) measurable_const measurable_const
  have : IsProbabilityMeasure (Q.map s) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have hc (i ω) : D.indicator (fun _ => (1 : ℝ)) (i,ω) = c i (s ω) := by
    by_cases h : (i,ω) ∈ D <;> simp [c,s,Set.indicator,h]
  have hsub := convexHull_min (graph_plan Q hs hD hc) (convex_planSet I Q D)
  have hplan : ∃ r ≤ ε, ((fun i => P.real {i}),r) ∈
      convexHull ℝ (Set.range (planPoint (fun j => (Q.map s).real {j}) c)) := by
    apply plan_dual (fun _ => measureReal_nonneg) (by simp) (by simp)
    · intro i j; unfold c; split <;> simp
    intro f g hf hg hfg
    have ht' := ht f (fun ω => g (s ω)) ((measurable_of_countable g).comp hs)
      hf (fun ω => hg _) (fun i ω h => by simpa [c,s,h] using hfg i (s ω))
    rw [integral_cells Q hs g, integral_fintype (f := f) Integrable.of_finite] at ht'
    exact ht'
  obtain ⟨r,hr,h⟩ := hplan
  obtain ⟨μ,hμ,hm,hp,hc'⟩ := hsub h
  refine ⟨μ,hμ,Measure.ext_of_singleton fun i => ?_,hm,hc'.trans_le hr⟩
  rw [Measure.map_apply measurable_fst (measurableSet_singleton i)]
  have he : (μ (Prod.fst ⁻¹' {i})).toReal = (P {i}).toReal := hp i
  simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal he

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
