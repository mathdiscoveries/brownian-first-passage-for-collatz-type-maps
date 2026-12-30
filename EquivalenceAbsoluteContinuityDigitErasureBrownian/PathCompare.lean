/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PathIntegral
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PathFactor
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PathScale

/-!
# Comparison of endpoint-weighted path tests
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {k : ℕ} {ν : ℝ → Measure Height}

local notation "E" => EuclideanSpace ℝ (Option (Fin k → Fin F.p))

/-- Bound the error in the unnormalized conditional expectation.
The three exceptional sets are the coupling failure, a slow remaining
passage and a Brownian path outside the chosen compact set. -/
theorem path_comparison {X y z c δ ε : ℝ} (hv : 0 < F.v) (hX : 1 < X)
    (hy : 1 ≤ y) (hyz : y ≤ z) (i : ℕ) (hν : F.IsEntranceLimit ν)
    {G : unitInterval → Ω → E} (hg : IsBrownianCov G (F.SigmaCov k) P)
    {H : unitInterval → Ω' → E} (hh : IsBrownianCov H (F.SigmaCov k) Q)
    {N : Ω' → ℕ} (hn : HasLaw N (shell X) Q)
    {Z : Ω' → Height} (hz : HasLaw Z (ν z) Q) (hi : IndepFun Z (fun ω t => H t ω) Q)
    (Φ : BoundedContinuousFunction (UniformFun unitInterval E) ℝ)
    (K : Set C(unitInterval,E)) (hε : 0 < ε)
    (hu : ∀ g ∈ K, ∀ f : unitInterval → E, (∀ t, ‖f t - g t‖ < δ) →
      |Φ (UniformFun.ofFun f) - Φ (UniformFun.ofFun g)| ≤ ε)
    (hd : Fintype.card (Option (Fin k → Fin F.p)) * (z^2 + z / F.v) +
      Real.log X ^ ((1:ℝ)/2-c) < Real.sqrt (Real.log X) * δ)
    (A : Set Ω') (ha : ∀ ω ∉ A, F.hit z (N ω) = Z ω ∧
      ∀ t : unitInterval, ‖F.Vk k X (N ω) (max z (X ^ (1 - (t:ℝ)))) -
        Real.sqrt (Real.log X) • H t ω‖ ≤ Real.log X ^ ((1:ℝ)/2-c)) :
    |(∫ n in F.hit y ⁻¹' {Height.height i}, Φ (UniformFun.ofFun fun t : unitInterval =>
      (Real.sqrt (Real.log X))⁻¹ • F.Vk k X n (max y (X ^ (1 - (t:ℝ))))) ∂shell X) -
      (ν y).real {Height.height i} * ∫ ω, Φ (UniformFun.ofFun fun t => G t ω) ∂P| ≤
      ε + 2*‖Φ‖*(Q.real A + (ν z).real (F.slowLanding y (z^2)) +
        Q.real {ω | decodePath (fun t => H t ω) ∉ K}) := by
  classical
  let f := fun n => Φ (UniformFun.ofFun fun t : unitInterval =>
    (Real.sqrt (Real.log X))⁻¹ • F.Vk k X n (max y (X ^ (1 - (t:ℝ)))))
  let D := F.hit y ⁻¹' {Height.height i}
  let B := Z ⁻¹' F.slowLanding y (z^2)
  let U := {ω | decodePath (fun t => H t ω) ∉ K}
  have hb : Q.real B = (ν z).real (F.slowLanding y (z^2)) :=
    hz.measureReal_eq (p := fun o => o ∈ F.slowLanding y (z^2)) MeasurableSpace.measurableSet_top
  have hm := measurable_of_countable (D.indicator f)
  have hfac := path_factor hg hh Φ hz hi (F.endpointPreimage y i)
  rw [← integral_indicator (show MeasurableSet D from Set.to_countable D |>.measurableSet),
    ← hn.integral_comp hm.aestronglyMeasurable,← F.endpoint_mass hν hy hyz,← hfac.2]
  refine (integral_bad_set (hm.comp_aemeasurable hn.aemeasurable).aestronglyMeasurable
    hfac.1 hε (M := ‖Φ‖) ?_ ?_ (A ∪ B ∪ U) ?_).trans ?_
  · intro ω
    simp only [Function.comp_apply,Set.indicator]
    split
    · exact Φ.norm_coe_le_norm _
    · simp
  · intro ω
    simp only [Set.indicator]
    split
    · rw [one_mul]; exact Φ.norm_coe_le_norm _
    · simp
  · filter_upwards [hh.cont] with ω hω
    intro hbad
    simp only [Set.mem_union,not_or] at hbad
    obtain ⟨he,ht⟩ := ha ω hbad.1.1
    have heq : Z ω ∈ F.endpointPreimage y i ↔ N ω ∈ D := by
      rw [← he]
      have hc := F.hit_comp hyz (N ω)
      cases e : F.hit z (N ω) <;> rw [e] at hc <;>
        simp only [endpointPreimage,Set.mem_ofPred_eq,D,Set.mem_preimage,
          Set.mem_singleton_iff] <;> exact iff_of_eq (congrArg (· = Height.height i) hc)
    simp only [Function.comp_apply,Set.indicator,heq]
    split
    · rename_i h
      have hfin : F.tau y (N ω) ≠ ⊤ := by
        change F.hit y (N ω) = .height i at h
        intro e
        simp [hit,e] at h
      have hs : F.hit z (N ω) ∉ F.slowLanding y (z^2) := by rw [he]; exact hbad.1.2
      rw [one_mul]
      apply hu _ (not_not.mp hbad.2)
      intro t
      rw [decodePath_eq hω]
      exact F.path_distance hv hX hy hyz k _ hd hfin hs _ _ (ht t)
    · simpa using hε.le
  · rw [← hb]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
      (by positivity))

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
