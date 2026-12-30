/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.EntranceChain

/-!
# Construction of the entrance family from local comparisons
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- A single choice of exponent suffices for pointwise existence. -/
theorem entrance_pointwise (hF : F.Admissible) (h : F.LocalEntranceComparison) (y : ℝ) :
    ∃ ν : Measure Height, IsProbabilityMeasure ν ∧ ν (entranceSupport y)ᶜ = 0 ∧
      ∀ s : Set Height, Tendsto (fun X => ((shell X).map (F.hit y)).real s) atTop
        (𝓝 (ν.real s)) := by
  let S := (finite_entranceSupport y).toFinset
  have he : (S : Set Height) = entranceSupport y := Set.Finite.coe_toFinset _
  rw [← he]
  apply height_limit
  · filter_upwards [eventually_ge_atTop 1] with X hX
    rw [he]
    exact ⟨(Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      (isProbabilityMeasure_shell hX), F.shell_hit_support hF y hX⟩
  intro x
  obtain ⟨c,K,X₀,hc,_,_,hcomp⟩ := F.entrance_comparison h
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hl : Tendsto (fun X => K * Real.log X ^ (-c)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hc).comp Real.tendsto_log_atTop).const_mul K
  apply Metric.cauchySeq_iff'.mpr
  intro δ hδ
  obtain ⟨X,hX,hy,hb⟩ := ((eventually_ge_atTop X₀).and
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 1/2)).eventually
      (eventually_ge_atTop y)).and (hl.eventually (gt_mem_nhds hδ)))).exists
  refine ⟨X,fun Y hY => ?_⟩
  rw [dist_comm, Real.dist_eq]
  exact (hcomp X Y y hX hY hy {x}).trans_lt hb

/-- Lemma 17 from the comparison of nearby sources. The same constants work
for all events and all the indicated barriers, including at small source sizes. -/
theorem entrance_of_comparison (hF : F.Admissible) (h : F.LocalEntranceComparison) :
    ∃ ν : ℝ → Measure Height, F.IsEntranceLimit ν := by
  choose ν hν hsupport hl using F.entrance_pointwise hF h
  refine ⟨ν, fun y _ => ⟨hν y, hsupport y⟩, ?_⟩
  intro ε hε hε1
  obtain ⟨c,K,X₀,hc,hK,h₀,hcomp⟩ := F.entrance_comparison h hε hε1
  refine ⟨c, max K (Real.log X₀ ^ c), hc, lt_of_lt_of_le hK (le_max_left _ _), ?_⟩
  intro X hX y _ hy
  have hL := Real.log_pos (by linarith : 1 < X)
  by_cases hlarge : X₀ ≤ X
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left K _) (by positivity))
    apply ciSup_le
    intro s
    apply le_of_tendsto (tendsto_const_nhds.sub (hl y s.1)).abs
    filter_upwards [eventually_ge_atTop X] with Y hY
    exact hcomp X Y y hlarge hY hy s.1
  have hp : IsProbabilityMeasure ((shell X).map (F.hit y)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      (isProbabilityMeasure_shell (by linarith))
  have := hν y
  apply (tvSup_le_one _ _).trans
  rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, one_le_div (by positivity)]
  exact le_max_of_le_right (Real.rpow_le_rpow hL.le
    (Real.log_le_log (by linarith) (le_of_not_ge hlarge)) hc.le)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
