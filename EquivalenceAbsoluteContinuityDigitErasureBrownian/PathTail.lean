/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PathTimes

/-!
# A tail estimate under the moving entrance law
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Use a smaller shell to estimate the probability of a long remaining
journey under the limiting entrance law. -/
theorem slow_tendsto {ν : ℝ → Measure Height} (hν : F.IsEntranceLimit ν)
    (hd : F.Deadline ν) {y : ℝ} (hy : 1 ≤ y) :
    Tendsto (fun z : ℝ => (ν z).real (F.slowLanding y (z^2))) atTop (𝓝 0) := by
  obtain ⟨A,K,d,hA,_,hd,hD,_⟩ := hd
  obtain ⟨c,C,hc,_,h⟩ := hν.2 (1/2) (by norm_num) (by norm_num)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hl : Tendsto (fun R : ℝ => K * R ^ (-d)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hd).const_mul K
  obtain ⟨M,hM,hsmall⟩ := ((eventually_ge_atTop y).and
    (hl.eventually (gt_mem_nhds (half_pos hε)))).exists
  let D := ∑ j ∈ range (⌊M⌋₊+1), ((F.tau y j).toNat : ℝ)
  have ht : Tendsto (fun z : ℝ => C * (2*z) ^ (-c)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hc).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))).const_mul C
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (2*A+1),
    eventually_ge_atTop (A*Real.log 2 + D),ht.eventually (gt_mem_nhds (half_pos hε))]
    with z hz hz1 hz2 he
  have hz0 := (hy.trans hM).trans hz
  let X := Real.exp (2*z)
  have hx : 3 ≤ X := by unfold X; linarith [Real.add_one_le_exp (2*z)]
  have hMX : M ≤ X := by unfold X; linarith [Real.add_one_le_exp (2*z)]
  have hr : z ≤ X ^ (1 - 1/2 : ℝ) := by
    unfold X
    rw [← Real.exp_mul,show 2*z*(1-1/2) = z by ring]
    linarith [Real.add_one_le_exp z]
  have hL : 0 ≤ A*Real.log (2*X) := mul_nonneg hA.le (Real.log_nonneg (by linarith))
  have hL' : A*Real.log (2*X) + D ≤ z^2 := by
    unfold X
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_exp]
    nlinarith
  have hs : F.hit z ⁻¹' F.slowLanding y (z^2) ⊆
      {x | F.tau M x = ⊤ ∨ A*Real.log (2*X) < ((F.tau M x).toNat : ℝ)} := by
    apply Set.Subset.trans _ (F.slow_subset y hM hz hL)
    rintro x ⟨j,hj,hs⟩
    exact ⟨j,hj,hL'.trans_lt hs⟩
  have hn := (hν.1 z hz0).1
  have hP := isProbabilityMeasure_shell (show 1 ≤ X by linarith)
  have hm : Measurable (F.hit z) := measurable_of_countable _
  have hPm : IsProbabilityMeasure ((shell X).map (F.hit z)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hP
  have hb := (le_tvSup ((shell X).map (F.hit z)) (ν z)
    (show MeasurableSet (F.slowLanding y (z^2)) from MeasurableSpace.measurableSet_top)).trans
      (h X hx z hz0 hr)
  rw [Measure.real, Measure.map_apply hm MeasurableSpace.measurableSet_top,
    show Real.log X = 2*z from Real.log_exp _] at hb
  have hb' := (abs_le.mp hb).1
  have hprob := ((measureReal_mono (μ := shell X) hs).trans
    (hD X M hx (hy.trans hM) hMX)).trans_lt hsmall
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  change -(C*(2*z)^(-c)) ≤ (shell X).real (F.hit z ⁻¹' F.slowLanding y (z^2)) -
      (ν z).real (F.slowLanding y (z^2)) at hb'
  change C*(2*z)^(-c) < ε/2 at he
  linarith

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
