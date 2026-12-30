/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BlockGrowth

/-!
# Compatibility of block and cutoff scales
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Deterministic restrictions on the auxiliary scales. -/
theorem block_scales {β B u κ S : ℝ} (hb : 0 < β) (hb' : β < 1/30)
    (hB : 0 < B) (hu : 0 < u) (hk : 0 < κ) :
    ∀ᶠ L : ℝ in atTop,
      let H := L^((2:ℝ)/5)
      let d := L^((1:ℝ)/3)
      let W := L^β
      let y := L^B
      1 < H ∧ 3 ≤ Real.exp H ∧ H ≤ L ∧ 1 ≤ d ∧ d^3 = L ∧
        2 ≤ W ∧ 2/W ≤ κ ∧ d ≤ H/W ∧ 1 ≤ y ∧ 2*Real.log y ≤ H ∧ S*H^(-u) ≤ 1 := by
  have ht := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/5)
  have hw := tendsto_rpow_atTop hb
  have hlog := ((GrowthBound.const 2).mul ((GrowthBound.const B).mul GrowthBound.log)).bound
    (show (0:ℝ)+(0+0) < 2/5 by norm_num)
  filter_upwards [eventually_ge_atTop 1,ht.eventually_gt_atTop 1,
    (Real.tendsto_exp_atTop.comp ht).eventually_ge_atTop 3,
    hw.eventually_ge_atTop 2,hw.eventually_ge_atTop (2/κ),hlog,
    ((tendsto_rpow_atTop hu).comp ht).eventually_ge_atTop S] with L hl hh he hw' hw'' hg hi
  have hl' : 0 < L := by linarith
  have hw0 : 0 < L^β := by positivity
  dsimp only [Function.comp_apply] at hi he ⊢
  refine ⟨hh,he,?_,Real.one_le_rpow hl (by norm_num),?_,hw',?_,?_,
    Real.one_le_rpow hl hB.le,?_,?_⟩
  · simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (2:ℝ)/5 ≤ 1)
  · rw [← Real.rpow_mul_natCast hl'.le]; norm_num
  · rw [div_le_iff₀ hw0,mul_comm]
    exact (div_le_iff₀ hk).mp hw''
  · rw [le_div_iff₀ hw0,← Real.rpow_add hl']
    exact Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  · rwa [Real.log_rpow hl']
  · rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact hi

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
