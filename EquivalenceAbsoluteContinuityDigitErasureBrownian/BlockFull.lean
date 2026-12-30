/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BlockIteration
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BlockRates
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BlockScales
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BlockCutoff
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BlockUniform
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MotionTail
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.GaussianPair
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.EntranceResults

/-!
# The full block comparison
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

set_option maxHeartbeats 1400000 in
/-- Assemble the independent landing comparison on the logarithmic time scale. -/
theorem full_law (hF : F.Admissible) (hv : 0 < F.v)
    {ν : ℝ → Measure Height} (hν : F.IsEntranceLimit ν)
    {k : ℕ} (hk : 1 ≤ k) {B : ℝ} (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
      F.BlockLaw k (ν (L^B)) (L^B) L L (L^((1:ℝ)/2-c)) (L^(-c)) := by
  obtain ⟨κ,a,hκ,ha,hm⟩ := F.pair_transport hF hv hk
  obtain ⟨η,K,hη,hK,hpass⟩ := F.simultaneous_local_passage hF hv hk
  obtain ⟨C,hC,hlo⟩ := hpass 1 one_pos
  obtain ⟨D₀,hloc⟩ := eventually_atTop.mp hlo
  obtain ⟨u,S,hu,hS,htv⟩ := hν.2 (1/2) (by norm_num) (by norm_num)
  obtain ⟨A,J,v,hA,hJ,hv',hp,_⟩ := (F.deadline hF hv).2 ν hν
  let M : ℝ := Fintype.card (Option (Fin k → Fin F.p))
  obtain ⟨β,c,hβ,hβ',hc,he⟩ := block_rates hB ha hu hv' A C J K M (M*(4*k)) S F.v
  have hd := tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)
  refine ⟨c,hc,?_⟩
  filter_upwards [he,block_scales (S := S) hβ hβ' hB hu (lt_min hκ hη),
    hd.eventually hm,hd.eventually_ge_atTop D₀,motion_tail (F.sigma_posSemidef hk)]
    with L he' hs hm' hd₀ hb
  let H := L^((2:ℝ)/5)
  let d := L^((1:ℝ)/3)
  let W := L^β
  let y := L^B
  obtain ⟨hh,h3,hl,hd1,hd3,hw,hw',hdw,hy,hy',hr⟩ := hs
  have hl1 : 1 ≤ L := hh.le.trans hl
  have hlog := Real.log_nonneg hl1
  have hdH : d ≤ H := hdw.trans (div_le_self (by linarith : 0 ≤ H) (by linarith))
  have hpos : 0 < d := zero_lt_one.trans_le hd1
  have hl0 : 0 < L := zero_lt_one.trans_le hl1
  have hM : 0 ≤ M := by unfold M; positivity
  let r := d^(-a)
  let f := C*d^(-(1:ℝ))
  let e := M*(4*k)+(Real.sqrt L*r+Real.sqrt d*Real.log L)+K*(Real.sqrt d*Real.log L)
  have hr0 : 0 < r := by unfold r; positivity
  have hf : 0 < f := by unfold f; positivity
  have he0 : 0 ≤ e := by unfold e; positivity
  have hq : 0 ≤ r+(f+(f+L⁻¹)) := by positivity
  have hbase := F.terminal_uniform hv hk (W := W) hu hS hA hK hν htv hp hl1 hh h3 hy hy' hr hb
  refine (F.block_iterate hh hl hw hpos.le he0 hq
    (fun R T hR hR' ht ht' => hbase R T hR hR' ht (by linarith)) ?_).mono he'.1 he'.2
  intro R T E b hR hRL ht ht' hE hg
  refine F.prepend_uniform hk hh hw hd1 hw' hdw hy hy' hr0 hC hK hb ?_ ?_
    R T E b hR hRL ht ht' (le_trans (le_add_of_nonneg_right ?_) hE) hg
  · intro D U hD hU
    have hU' : 0 ≤ U := by
      by_contra! hu'
      exact (not_lt_of_ge (hpos.le.trans (hD.trans hU))) (mul_neg_of_pos_of_neg (lt_min hκ hη) hu')
    exact hloc D (le_trans hd₀ hD) U (hU.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hU'))
  · intro D R' T' hD hD' hR' hT' heq
    have hR0 : 0 ≤ R' := by
      by_contra! h
      exact (not_lt_of_ge (hpos.le.trans hR')) (mul_neg_of_pos_of_neg (lt_min hκ hη) h)
    have hT0 : 0 ≤ T' := by
      by_contra! h
      exact (not_lt_of_ge (hpos.le.trans (hD.trans hT'))) (mul_neg_of_pos_of_neg (lt_min hκ hη) h)
    intro Ω m P hP M' Z
    exact hm' D R' T' hD (hD'.trans hd3.ge)
      (hR'.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hR0))
      (hT'.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hT0)) heq P (M := M') (Z := Z)
  · have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have : 0 < H := zero_lt_one.trans hh
    positivity

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
