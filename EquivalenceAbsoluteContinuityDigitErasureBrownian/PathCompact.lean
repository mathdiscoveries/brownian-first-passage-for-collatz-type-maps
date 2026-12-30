/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PathDecode
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Compact sets for testing the uniform path limit
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
open TopologicalSpace
variable {Ω Ω' ι : Type} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {G : unitInterval → Ω → EuclideanSpace ℝ ι}
  {H : unitInterval → Ω' → EuclideanSpace ℝ ι}
  {S : Matrix ι ι ℝ}


omit [Fintype ι] in
theorem continuous_path_inclusion : Continuous (fun g : C(unitInterval, EuclideanSpace ℝ ι) =>
    UniformFun.ofFun g) :=
  (ContinuousMap.continuous_iff_continuous_uniformFun id).mp continuous_id

/-- In Lemma 21(b) the comparison path may have jumps. Only the
Brownian argument of the test needs to lie in the compact set. -/
theorem path_uniform (Φ : BoundedContinuousFunction
    (UniformFun unitInterval (EuclideanSpace ℝ ι)) ℝ)
    {K : Set C(unitInterval, EuclideanSpace ℝ ι)} (hk : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g ∈ K, ∀ f : unitInterval → EuclideanSpace ℝ ι,
      (∀ t, ‖f t - g t‖ < δ) →
      |Φ (UniformFun.ofFun f) - Φ (UniformFun.ofFun g)| ≤ ε := by
  have hu := (hk.image continuous_path_inclusion).uniformContinuousAt_of_continuousAt Φ
    (fun _ _ => Φ.continuous.continuousAt) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ,hδ,h⟩ := (UniformFun.hasBasis_uniformity_of_basis unitInterval
    (EuclideanSpace ℝ ι) Metric.uniformity_basis_dist).mem_iff.mp hu
  refine ⟨δ,hδ,fun g hg f hf => ?_⟩
  rw [← Real.dist_eq,dist_comm]
  refine le_of_lt (h (a := (UniformFun.ofFun g,UniformFun.ofFun f)) ?_ ⟨g,hg,rfl⟩)
  intro t
  change dist (g t) (f t) < δ
  rw [dist_comm,dist_eq_norm]
  exact hf t

theorem path_compact (hg : IsBrownianCov G S P) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set C(unitInterval, EuclideanSpace ℝ ι), IsCompact K ∧
      ∀ {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
        {H : unitInterval → Ω' → EuclideanSpace ℝ ι}, IsBrownianCov H S Q →
        Q.real {ω | decodePath (fun t => H t ω) ∉ K} ≤ ε := by
  let μ := P.map fun ω => decodePath (fun t => G t ω)
  obtain ⟨K,hK,h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := μ)) _ (ENNReal.ofReal_pos.mpr hε)
  refine ⟨K,hK,?_⟩
  intro Ω' _ Q _ H hh
  have hD := decoded_law hg hh
  change Q.real ((fun ω => decodePath (fun t => H t ω)) ⁻¹' Kᶜ) ≤ ε
  rw [Measure.real,← Measure.map_apply_of_aemeasurable hD.aemeasurable_snd
    hK.isClosed.measurableSet.compl,← hD.map_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h μ rfl)).trans
    (ENNReal.toReal_ofReal hε.le).le

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
