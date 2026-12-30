/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BlockLaw

/-!
# Iteration down to a terminal interval
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

theorem BlockLaw.mono {F : Table} {k : ℕ} {μ : Measure Height}
    {y R T E p E' p' : ℝ} (h : F.BlockLaw k μ y R T E p) (he : E ≤ E') (hp : p ≤ p') :
    F.BlockLaw k μ y R T E' p' := by
  obtain ⟨Ω,m,P,N,Z,G,hP,hn,hz,hg,hi,hb⟩ := h
  refine ⟨Ω,m,P,N,Z,G,hP,hn,hz,hg,hi,(measureReal_mono ?_).trans (hb.trans hp)⟩
  exact fun ω h' h'' => h' ⟨h''.1,h''.2.1,fun u hu hr => (h''.2.2 u hu hr).trans he⟩

/-- The logarithmic potential pays for one step per block, irrespective
of the offset of the current source above the remaining interval. -/
theorem block_iterate {k : ℕ} {μ : Measure Height} {y H L W d e q U p : ℝ}
    (hH : 1 < H) (hl : H ≤ L) (hw : 2 ≤ W) (hd : 0 ≤ d) (he : 0 ≤ e) (hq : 0 ≤ q)
    (base : ∀ R T : ℝ, H ≤ R → R ≤ 2*H → R ≤ T → T ≤ R+d →
      F.BlockLaw k μ y R T U p)
    (step : ∀ R T E b : ℝ, 2*H < R → R ≤ L → R ≤ T → T ≤ R+d → U ≤ E →
      F.BlockLaw k μ y (R-R/W) (R-R/W+d) E b → F.BlockLaw k μ y R T (E+e) (b+q)) :
    F.BlockLaw k μ y L L (U+(W*Real.log L+1)*e) (p+(W*Real.log L+1)*q) := by
  have hw' : 0 < W := by linarith
  have aux (n : ℕ) (R T : ℝ) (hr : H ≤ R) (hr' : R ≤ L) (ht : R ≤ T)
      (ht' : T ≤ R+d) (hn : W*Real.log R ≤ n) :
      F.BlockLaw k μ y R T (U+n*e) (p+n*q) := by
    induction n generalizing R T with
    | zero =>
      have := mul_pos hw' (Real.log_pos (hH.trans_le hr))
      norm_num at hn
      linarith
    | succ n ih =>
      by_cases h : R ≤ 2*H
      · exact (base R T hr h ht ht').mono (le_add_of_nonneg_right (by positivity))
          (le_add_of_nonneg_right (by positivity))
      push Not at h
      have hr0 : 0 < R := by linarith
      have hdv : R/W ≤ R/2 := by gcongr
      have ha : H ≤ R-R/W := by linarith
      have hb : R-R/W ≤ L := by linarith [div_pos hr0 hw']
      have hc : W*Real.log (R-R/W) ≤ n := by
        have hp : 0 < R-R/W := by linarith
        have hm := Real.log_le_sub_one_of_pos (div_pos hp hr0)
        rw [Real.log_div hp.ne' hr0.ne',show (R-R/W)/R = 1-1/W by field_simp] at hm
        have hh := mul_le_mul_of_nonneg_left hm hw'.le
        rw [mul_sub W (1-1/W),mul_sub W 1, mul_one,mul_one_div_cancel hw'.ne'] at hh
        push_cast at hn
        linarith
      have hh := step R T _ _ h hr' ht ht' (le_add_of_nonneg_right (by positivity))
        (ih _ _ ha hb (le_add_of_nonneg_right hd) le_rfl hc)
      apply hh.mono <;> push_cast <;> linarith
  have h0 := mul_nonneg hw'.le (Real.log_nonneg (hH.le.trans hl))
  exact (aux ⌈W*Real.log L⌉₊ L L hl le_rfl le_rfl (le_add_of_nonneg_right hd)
    (Nat.le_ceil _)).mono (by gcongr; exact (Nat.ceil_lt_add_one h0).le)
      (by gcongr; exact (Nat.ceil_lt_add_one h0).le)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
