/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BlockBase

/-!
# The residual interval at the cutoff
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- At the cutoff the whole remaining passage fits in the error allowance. -/
theorem terminal_uniform (hv : 0 < F.v) {k : ℕ} (hk : 1 ≤ k)
    {ν : ℝ → Measure Height} {u S A J v K H L W y : ℝ}
    (hu : 0 < u) (hs : 0 < S) (ha : 0 < A) (hK : 0 < K)
    (hν : F.IsEntranceLimit ν)
    (htv : ∀ X : ℝ, 3 ≤ X → ∀ z : ℝ, 1 ≤ z → z ≤ X^(1-(1:ℝ)/2) →
      tvSup ((shell X).map (F.hit z)) (ν z) ≤ S * Real.log X^(-u))
    (hp : ∀ X z : ℝ, 3 ≤ X → 1 ≤ z → z ≤ X →
      (shell X).real {x | F.tau z x = ⊤ ∨ A*Real.log (2*X) < ((F.tau z x).toNat : ℝ)}
        ≤ J*z^(-v))
    (hl : 1 ≤ L) (hh : 1 < H) (h3 : 3 ≤ Real.exp H)
    (hy : 1 ≤ y) (hy' : 2*Real.log y ≤ H) (hr : S*H^(-u) ≤ 1)
    (hb : F.BlockTail k (Real.log L) L⁻¹)
    (R T : ℝ) (hR : H ≤ R) (hR' : R ≤ 2*H) (ht : R ≤ T) (ht' : T ≤ 3*H) :
    let p := J*y^(-v)
    F.BlockLaw k (ν y) y R T (K*(Real.sqrt (2*L/W)*Real.log L)+Real.sqrt (2*L/W)*Real.log L +
      (Fintype.card (Option (Fin k → Fin F.p))*(A*(Real.log 2+3*H)+1+3*H/F.v)+
        Real.sqrt (2*H)*Real.log L)) (p+(p+Real.sqrt (S*H^(-u)))+L⁻¹) := by
  have : IsProbabilityMeasure (ν y) := (hν.1 y hy).1
  have hX := h3.trans (Real.exp_le_exp.mpr (hR.trans ht))
  have hY : y ≤ Real.exp R := (Real.log_le_iff_le_exp (by linarith : 0 < y)).mp (by linarith)
  have hY' : y ≤ (Real.exp T)^(1-(1:ℝ)/2) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
      ← Real.log_le_iff_le_exp (by linarith : 0 < y)]
    linarith
  have hh0 : 0 < H := by linarith
  have hm := Real.log_nonneg hl
  refine F.terminal_law hv hk (hh0.trans_le hR) ht hy hY (by positivity) ?_ (ν y) ?_
    (hp _ _ hX hy (hY.trans (Real.exp_le_exp.mpr ht))) hb ?_
  · exact Real.sqrt_le_one.mpr hr
  · rw [Real.sq_sqrt (by positivity)]
    have hx := htv _ hX _ hy hY'
    rw [Real.log_exp] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hh0 (hR.trans ht)
      (by linarith)) hs.le)
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [Real.log_mul (by norm_num) (Real.exp_pos T).ne',Real.log_exp]
    gcongr

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
