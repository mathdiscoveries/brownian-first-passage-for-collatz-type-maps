/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BlockGrowth

/-!
# Power savings for the full path comparison
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open GrowthBound

/-- Choose the number of blocks slowly enough that the accumulated
matching errors and the within-block fluctuations both save powers. -/
theorem block_rates {B a u v : ℝ} (hB : 0 < B) (ha : 0 < a) (hu : 0 < u) (hv : 0 < v)
    (A C J K M N S V : ℝ) :
    ∃ β c : ℝ, 0 < β ∧ β < 1/30 ∧ 0 < c ∧ ∀ᶠ L : ℝ in atTop,
      let H := L^((2:ℝ)/5)
      let d := L^((1:ℝ)/3)
      let W := L^β
      let y := L^B
      let U := K*(Real.sqrt (2*L/W)*Real.log L)+Real.sqrt (2*L/W)*Real.log L +
        (M*(A*(Real.log 2+3*H)+1+3*H/V)+Real.sqrt (2*H)*Real.log L)
      let r := d^(-a)
      let e := N+(Real.sqrt L*r+Real.sqrt d*Real.log L)+K*(Real.sqrt d*Real.log L)
      let p := J*y^(-v)
      let f := C*d^(-(1:ℝ))
      let q := r+(f+(f+L⁻¹))
      U+(W*Real.log L+1)*e ≤ L^((1:ℝ)/2-c) ∧
        p+(p+Real.sqrt (S*H^(-u)))+L⁻¹+(W*Real.log L+1)*q ≤ L^(-c) := by
  obtain ⟨β,hβ,h⟩ := exists_between (show (0:ℝ) < min (1/30) (a/6) by positivity)
  obtain ⟨hb,hba⟩ := lt_min_iff.mp h
  obtain ⟨c,hc,h'⟩ := exists_between
    (show (0:ℝ) < min (β/4) (min (u/10) (B*v/2)) by positivity)
  obtain ⟨hcβ,hcu,hcv⟩ := lt_min_iff.mp h' |>.imp_right lt_min_iff.mp
  refine ⟨β,c,hβ,hb,hc,?_⟩
  have hL : GrowthBound (fun L => L) 1 := by simpa using GrowthBound.pow 1
  have hi : GrowthBound (fun L => L⁻¹) (-1) := by simpa only [Real.rpow_neg_one] using GrowthBound.pow (-1)
  have ht : GrowthBound (fun L => 2*L/L^β) (0+(1-β)) := by
    intro z hz
    filter_upwards [((const 2).mul (GrowthBound.pow (1-β))) z hz,
      eventually_gt_atTop 0] with L he hl
    simpa only [Real.rpow_sub hl,Real.rpow_one,mul_div_assoc] using he
  have hH := GrowthBound.pow (2/5)
  have hd := GrowthBound.pow (1/3)
  have hW := GrowthBound.pow β
  have hn : GrowthBound (fun L => L^β*Real.log L+1) β := by
    simpa only [add_zero,max_eq_left hβ.le] using (hW.mul GrowthBound.log).add (const 1)
  have hT := (const 3).mul hH
  have h1 := ht.sqrt.mul GrowthBound.log
  have h2 := (((const A).mul ((const (Real.log 2)).add hT)).add (const 1)).add
    (hT.mul (const V⁻¹))
  have hU := (((const K).mul h1).add h1).add
    (((const M).mul h2).add (((const 2).mul hH).sqrt.mul GrowthBound.log))
  have hr := nested (1/3) (-a)
  have h3 := hd.sqrt.mul GrowthBound.log
  have he := ((const N).add ((hL.sqrt.mul hr).add h3)).add ((const K).mul h3)
  have hf := (const C).mul (nested (1/3) (-1))
  have hp := (const J).mul (nested B (-v))
  have hq := hr.add (hf.add (hf.add hi))
  have h4 := (hp.add (hp.add ((const S).mul (nested (2/5) (-u))).sqrt)).add hi
  have herr := (hU.add (hn.mul he)).bound (c := 1/2-c) (by
    simp only [max_lt_iff,add_max]; split_ands <;> linarith)
  have hpr := (h4.add (hn.mul hq)).bound (c := -c) (by
    simp only [max_lt_iff,add_max]; split_ands <;> linarith)
  filter_upwards [herr,hpr] with L he' hp'
  exact ⟨by simpa only [div_eq_mul_inv] using he',hp'⟩

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
