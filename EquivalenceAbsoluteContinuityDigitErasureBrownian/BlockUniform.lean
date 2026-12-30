/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BlockStep

/-!
# Common error allowances for the long blocks
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Uniform budget for adding any one of the long blocks. -/
theorem prepend_uniform {k : ℕ} (hk : 1 ≤ k) {μ : Measure Height}
    {y H L W d κ K C r : ℝ}
    (hh : 1 < H) (hw : 2 ≤ W) (hd : 1 ≤ d) (hw' : 2/W ≤ κ) (hd' : d ≤ H/W)
    (hy : 1 ≤ y) (hy' : 2*Real.log y ≤ H) (hr : 0 < r) (hc : 0 < C) (hK : 0 < K)
    (hb : F.BlockTail k (Real.log L) L⁻¹)
    (hloc : ∀ D T : ℝ, d ≤ D → D ≤ κ*T →
      (shell (Real.exp T)).real {x | ¬ F.LocalPassage k K T D x} ≤ C*D^(-(1:ℝ)))
    (hm : ∀ D R T : ℝ, d ≤ D → D ≤ L → d ≤ κ*R → D ≤ κ*T → R-d = T-D →
      F.BlockMatch k D R T r)
    (R T E b : ℝ) (hR : 2*H < R) (hRL : R ≤ L) (ht : R ≤ T) (ht' : T ≤ R+d)
    (hE : K*(Real.sqrt (2*L/W)*Real.log L)+Real.sqrt (2*L/W)*Real.log L ≤ E)
    (hg : F.BlockLaw k μ y (R-R/W) (R-R/W+d) E b) :
    let f := C*d^(-(1:ℝ))
    let e := Fintype.card (Option (Fin k → Fin F.p))*(4*(k:ℝ))+
      (Real.sqrt L*r+Real.sqrt d*Real.log L)+K*(Real.sqrt d*Real.log L)
    F.BlockLaw k μ y R T (E+e) (b+(r+(f+(f+L⁻¹)))) := by
  let l := R/W
  let D := T-(R-l)
  let T' := R-l+d
  have hr0 : 0 < R := by linarith
  have hw0 : 0 < W := by linarith
  have hl : 0 < l := div_pos hr0 hw0
  have ha : l ≤ R/2 := by unfold l; gcongr
  have ha' : H ≤ R-l := by linarith
  have hd0 : 0 < d := by linarith
  have hdl : d ≤ l := hd'.trans (div_le_div_of_nonneg_right (by linarith) hw0.le)
  have hD : l ≤ D := by unfold D; linarith
  have hD' : D ≤ l+d := by unfold D; linarith
  have hD0 : 0 < D := hl.trans_le hD
  have hdD := hdl.trans hD
  have hD1 : D ≤ L := by linarith
  have hD2 : D ≤ 2*L/W := calc
    _ ≤ 2*l := by linarith
    _ = 2*R/W := by unfold l; ring
    _ ≤ _ := by gcongr
  have hT : 0 ≤ T := by linarith
  have hT' : H ≤ T' := by unfold T'; linarith
  have hT'0 : 0 ≤ T' := by linarith
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hw'
  have hκ : D ≤ κ*T := calc
    _ ≤ 2*l := by linarith
    _ = 2/W*R := by unfold l; ring
    _ ≤ _ := by gcongr
  have hκ' : d ≤ κ*T' := calc
    _ ≤ H/W := hd'
    _ ≤ 2/W*H := by rw [div_mul_eq_mul_div]; gcongr; linarith
    _ ≤ _ := by gcongr
  have hlL := Real.log_nonneg (by linarith : 1 ≤ L)
  have hY := (Real.log_le_iff_le_exp (by linarith : 0 < y)).mp
    (show Real.log y ≤ R-l by linarith)
  have hf := (hloc D T hdD hκ).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hd0 hdD (by norm_num : -(1:ℝ) ≤ 0)) hc.le)
  dsimp only
  rw [show b+(r+(C*d^(-(1:ℝ))+(C*d^(-(1:ℝ))+L⁻¹))) =
    r+(C*d^(-(1:ℝ))+(C*d^(-(1:ℝ))+(L⁻¹+b))) by ring]
  have hle : l ≤ 2*L/W := hD.trans hD2
  have hll := Real.log_nonneg (hd.trans hdD)
  have hld := Real.log_nonneg hd
  refine F.prepend_law hk (by linarith) hl hY hD hD' (by unfold D; ring)
    (by unfold T'; ring) hd0.le hlL ?_ (by positivity) ?_ hT hT'0 hf
    (hloc d T' le_rfl hκ') hb (hm D T' T hdD hD1 hκ' hκ (by unfold T' D; ring)) hg
  · apply le_trans _ hE
    gcongr
  · have := hdD.trans hD1
    gcongr

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
