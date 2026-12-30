/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainBound

/-!
# Renewal in total variation on the middle word
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- The normalized renewal density with the middle word fixed.
The fixed short prefix is supplied separately. -/
noncomputable def middleDensity (Δ r : ℝ) (a l : ℕ)
    (J : ℕ → Fin F.p) (w : Fin l → Fin F.p) : ℝ :=
  ∑ n ∈ F.timeBand Δ, F.shellSlice Δ r (a+l) n (joinSeq a J (F.extendWord w))

/-- A total variation estimate on all retained letters, uniform in the
short initial segment and the logarithmic landing shift. -/
theorem middle_renewal (hF : F.Admissible) (hv : 0 < F.v) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ Δ : ℝ in atTop,
      ∀ m : ℕ, (m:ℝ) ≤ 2*Δ^((3:ℝ)/10) →
      let a := ⌈2*(m:ℝ)/F.mu⌉₊
      let l := F.middleLength Δ a
      ∀ r : ℝ, 0 ≤ r → r ≤ Real.log (2*F.p) → ∀ J,
      ((F.p:ℝ)^l)⁻¹ * (∑ w, |F.middleDensity Δ r a l J w - 1/F.v|) ≤ C * Δ^(-c) := by
  obtain ⟨c,C,hc,hC,h⟩ := F.retained_renewal hF hv
  let K := 2*(2/F.v+1) + 1/F.v
  have hk : 0 < K := by unfold K; positivity
  refine ⟨c,C+2*K,hc,by positivity,?_⟩
  filter_upwards [F.walk_center hF hv,F.retained_scale hv,h,
    F.window_tail (by norm_num : (0:ℝ)<4) hF hv (show 0 < c+1 by positivity),
    eventually_gt_atTop 1] with Δ ht hs hr htail hΔ
  intro m hm
  dsimp only
  intro r hr0 hr1 J
  let a := ⌈2*(m:ℝ)/F.mu⌉₊
  let l := F.middleLength Δ a
  let W := Real.sqrt Δ * Real.log Δ
  have hq := F.log_q_pos hF
  have h0 : 0 < Δ := by linarith
  have hl := Real.log_pos hΔ
  obtain ⟨ha,hx⟩ := ht m hm
  obtain ⟨he,hlo,hhi,_,_,hcard⟩ := hs a ha
  have hl0 : 0 < l := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hlo)
  have hle : (l:ℝ) ≤ 2/F.v * Δ := by
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact hhi.trans (by linarith [show 0 < Δ/F.v by positivity])
  let g := fun w : Fin l → Fin F.p => |F.middleDensity Δ r a l J w - 1/F.v|
  let t := F.v/(4*Real.log F.q)*W
  have ht0 : 0 ≤ t := by unfold t W; positivity
  have hg (w) : |g w| ≤ K*Δ := by
    unfold g middleDensity
    rw [abs_abs]
    refine (abs_sub _ _).trans ?_
    have h1 := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (s := F.timeBand Δ) fun n _ =>
        F.shellSlice_abs Δ r (a+l) n (joinSeq a J (F.extendWord w)))
    rw [sum_const,nsmul_eq_mul] at h1
    rw [abs_of_pos (by positivity : 0 < 1/F.v)]
    unfold K
    linarith [mul_le_mul_of_nonneg_left hΔ.le (by positivity : 0 ≤ 1/F.v)]
  have hgood (w) (hw : |(F.wordSum w:ℝ) - F.mu*l| < t) : |g w| ≤ C*Δ^(-c) := by
    unfold g middleDensity
    rw [abs_abs]
    exact hr _ he.le r _ (F.retain_displacement hF (hx r hr0 hr1 J) hw)
  apply le_trans (le_abs_self _)
  refine (F.exponent_average ht0 (by positivity) (by positivity) g hg hgood).trans ?_
  refine (add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (htail l hl0 hle) (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ K*Δ)) _).trans_eq ?_
  have he' : Δ^(-(c+1)) * Δ = Δ^(-c) := by
    conv_lhs => rhs; rw [← Real.rpow_one Δ]
    rw [← Real.rpow_add h0]
    ring_nf
  linear_combination 2*K*he'

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
