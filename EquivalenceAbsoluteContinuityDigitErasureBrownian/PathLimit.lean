/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PathCompare

/-!
# Asymptotic factorization at a fixed endpoint
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

variable {k : ℕ} {ν : ℝ → Measure Height}
local notation "E" => EuclideanSpace ℝ (Option (Fin k → Fin F.p))

/-- Pass to a fixed integer endpoint before dividing by its probability. -/
theorem path_weighted_limit (hv : 0 < F.v) (hν : F.IsEntranceLimit ν)
    (hd : F.Deadline ν) (hj : F.JointCoupling k (1/8) ν)
    {y : ℝ} (hy : 1 ≤ y) (i : ℕ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : unitInterval → Ω → E} (hg : IsBrownianCov G (F.SigmaCov k) P)
    (Φ : BoundedContinuousFunction (UniformFun unitInterval E) ℝ) :
    Tendsto (fun X : ℝ => ∫ n in F.hit y ⁻¹' {Height.height i},
      Φ (UniformFun.ofFun fun t : unitInterval =>
        (Real.sqrt (Real.log X))⁻¹ • F.Vk k X n (max y (X ^ (1 - (t:ℝ))))) ∂shell X)
      atTop (𝓝 ((ν y).real {Height.height i} * ∫ ω, Φ (UniformFun.ofFun fun t => G t ω) ∂P)) := by
  obtain ⟨c,C,X₀,hc,_,hX₀,h⟩ := hj
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / (2 + 6 * ‖Φ‖)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,hprob⟩ := path_compact hg hη
  obtain ⟨δ,hδ,hu⟩ := path_uniform Φ hK hη
  have hz := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp Real.tendsto_log_atTop
  have hslow := (F.slow_tendsto hν hd hy).comp hz
  have hcost : Tendsto (fun X => C * Real.log X ^ (-c)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hc).comp Real.tendsto_log_atTop).const_mul C
  filter_upwards [eventually_ge_atTop X₀,hz.eventually_ge_atTop y,
    hslow.eventually (gt_mem_nhds hη),hcost.eventually (gt_mem_nhds hη),
    Real.tendsto_log_atTop.eventually (path_scale hc hδ (Fintype.card (Option (Fin k → Fin F.p)))
      F.v)] with X hX hyz hs he hh
  obtain ⟨Ω',m,Q,N,H,Z,hQ,hn,hh',hZ,hi,hA⟩ := h X hX
  rw [Real.dist_eq]
  refine (F.path_comparison hv (by linarith : 1 < X) hy hyz i hν hg hh' hn hZ hi
    Φ K hη hu hh {ω | F.tau (Real.log X ^ ((1:ℝ)/8)) (N ω) = ⊤ ∨
      F.hit (Real.log X ^ ((1:ℝ)/8)) (N ω) ≠ Z ω ∨
      ∃ t : unitInterval, Real.log X ^ ((1:ℝ)/2-c) <
        ‖F.Vk k X (N ω) (max (Real.log X ^ ((1:ℝ)/8)) (X ^ (1 - (t:ℝ)))) -
          Real.sqrt (Real.log X) • H t ω‖} ?_).trans_lt ?_
  · intro ω hω
    simp only [Set.mem_ofPred_eq,not_or,ne_eq,not_not,not_exists,not_lt] at hω
    exact hω.2
  refine lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hA.trans he.le) hs.le) (hprob hh')) (by positivity))) ?_
  have hid : η * (2 + 6 * ‖Φ‖) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
