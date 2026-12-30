/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainTest

/-!
# Replacing full marks in the inverse sum
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Normalized passage statistics in the inverse sum after the short
terminal replacement. -/
noncomputable def markedBand {k : ℕ} (δ R Δ : ℝ) (m : ℕ) (A : Set Height)
    (φ : ℕ → EuclideanSpace ℝ (Option (Fin k → Fin F.p)) → ℝ) : ℝ :=
  let Y := Real.exp (R-Δ)
  ∑ n ∈ F.timeBand Δ, F.bandForm (F.heightBand Y A) n
    (F.frontTest (Real.exp R) Y n ⌊δ*m⌋₊ (F.fullTest δ Δ n m φ))
    (fun _ => m) (F.offset ⌈2*(m:ℝ)/F.mu⌉₊)

/-- Sum the exceptional probabilities over times, but charge the
Lipschitz error just against the height marginal. -/
theorem replace_marks (hF : F.Admissible) (hv : 0 < F.v) {k : ℕ} (hk : 1 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (hfrac : 2*δ*F.dstar ≤ 1) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ᶠ Δ : ℝ in atTop, ∀ R : ℝ, Δ ≤ κ*R →
    ∀ m : ℕ, Δ^((1:ℝ)/10)/2 ≤ (m:ℝ) → (m:ℝ) ≤ 2*Δ^((3:ℝ)/10) →
    let a := ⌈2*(m:ℝ)/F.mu⌉₊
    let l := F.middleLength Δ a
    ∀ A : Set Height, ∀ φ : ℕ → EuclideanSpace ℝ (Option (Fin k → Fin F.p)) → ℝ,
    (∀ y x, |φ y x| ≤ 1) → (∀ y x z, |φ y x - φ y z| ≤ dist x z) →
    |F.markedBand δ R Δ m A φ -
      F.middleBand R Δ m ⌊δ*m⌋₊ a l A (F.middleTest Δ φ)| ≤ K*Δ^(-(1:ℝ)/1000) := by
  obtain ⟨u,hu,hm⟩ := F.terminal_marginal_bound hF hv hδ hfrac
  obtain ⟨v,hv',hs⟩ := F.terminal_scale hF hv hδ
  obtain ⟨B,hB,hb⟩ := hm 1 one_pos
  obtain ⟨C,D,hC,hD,ht⟩ := F.test_slice hF hv hk
  refine ⟨min u v,(2/F.v+1)*C + D*(1+B),by positivity,by positivity,?_⟩
  filter_upwards [ht,hb,hs,F.retained_scale hv,F.walk_center hF hv,
    eventually_ge_atTop 1] with Δ htest hmass hscale hlen hcenter hΔ
  intro R hR m hlo hhi a l A φ hφ hLip
  have h0 := zero_lt_one.trans_le hΔ
  have hr : 0 < R := pos_of_mul_pos_right (h0.trans_le hR) (by positivity)
  have h₁ := hR.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
  have h₂ := hR.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)
  let Y := Real.exp (R-Δ)
  have hX := isProbabilityMeasure_shell (Real.one_le_exp_iff.mpr hr.le)
  have hμ : F.terminalMarginal δ R Δ m A ≤ 1+B := by
    have h := (abs_le.mp (hmass R h₁ m hlo hhi A)).1
    have hle : ((shell (Real.exp R)).map (F.hit Y)).real A ≤ 1 := by
      have := (Measure.isProbabilityMeasure_map_iff
        (measurable_of_countable (F.hit Y)).aemeasurable).mpr hX
      exact measureReal_le_one
    have he : Δ^(-(1:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hΔ (by norm_num)
    unfold Y at hle
    linarith [mul_le_mul_of_nonneg_left he hB.le]
  obtain ⟨_,_,_,_,hn,hcard⟩ := hlen a (hcenter m hhi).1
  let W := fun n => F.bandForm (F.heightBand Y A) n
    (F.frontTest (Real.exp R) Y n ⌊δ*m⌋₊ (fun _ _ => 1)) (fun _ => m) (F.offset a)
  unfold markedBand middleBand
  dsimp only
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (g := fun n => C*Δ^(-(2:ℝ)) + D*Δ^(-(1:ℝ)/1000)*W n) fun n hi => ?_).trans ?_)
  · obtain ⟨_,_,hle,hY,_⟩ := hscale R h₂ m hhi n (F.mem_timeBand.mp hi).2
    have hq : 1 ≤ F.q := by have := hF.two_le_q; omega
    exact htest R δ a l n m (hn n hi).1 (hn n hi).2
      ((pow_le_pow_right₀ (by exact_mod_cast hq : (1:ℝ) ≤ F.q) hle).trans hY) A φ hφ hLip
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,add_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_) ?_
  · calc
      _ = (2/F.v+1)*C*(Δ^((1:ℝ)+ -2)) := by rw [Real.rpow_add h0,Real.rpow_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hΔ (by norm_num)) (by positivity)
  · rw [mul_right_comm D (1+B)]
    exact mul_le_mul_of_nonneg_left hμ (by positivity)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
