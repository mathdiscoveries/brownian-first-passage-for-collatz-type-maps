/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainTruncate

/-!
# Reduction of joint statistics to the short terminal sum
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- The local passage test reduces to an inverse sum with short terminal
data to every polynomial order. -/
theorem marked_band_bound (hF : F.Admissible) (hv : 0 < F.v) {k : ℕ} (hk : 1 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (hfrac : 2 * δ * F.dstar ≤ 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ Δ : ℝ in atTop, ∀ R : ℝ, Δ ≤ κ * R →
    ∀ m : ℕ, Δ^((1:ℝ)/10)/2 ≤ (m:ℝ) → (m : ℝ) ≤ 2 * Δ^((3:ℝ)/10) →
    ∀ φ : Height → EuclideanSpace ℝ (Option (Fin k → Fin F.p)) → ℝ,
    (∀ y x, |φ y x| ≤ 1) →
    let Y := Real.exp (R-Δ)
    |(∫ x, φ (F.hit Y x) ((Real.sqrt Δ)⁻¹ • F.Vk k (Real.exp R) x Y) ∂shell (Real.exp R)) -
      F.markedBand δ R Δ m Set.univ (fun y => φ (.height y))| ≤ C * Δ^(-a) := by
  obtain ⟨u,K,hu,_,h1⟩ := F.simultaneous_local_passage hF hv (k := 1) le_rfl
  obtain ⟨v,hv',h2⟩ := F.inverse_passage_formula hF
  obtain ⟨w,hw,h3⟩ := F.short_terminal_data hF hv hk hδ hfrac
  let κ := min (min 1 u) (min (v * F.v / 2) w)
  have hκ : 0 < κ := by unfold κ; positivity
  refine ⟨κ,hκ,fun a ha => ?_⟩
  obtain ⟨B,hB,hb⟩ := h1 a ha
  obtain ⟨D,hD,hd⟩ := h3 a ha
  refine ⟨B + 7 * (a/(1/2))^a + D,by positivity,?_⟩
  filter_upwards [hb,hd,local_margin (2 * F.v) 0 (by positivity),
    eventually_ge_atTop 1] with Δ hB' hD' hW hΔ
  intro R hR m hlo hhi φ hφ
  have hd0 : 0 < Δ := by linarith
  have hr : 0 < R := pos_of_mul_pos_right (hd0.trans_le hR) hκ.le
  have hmin : Δ ≤ R ∧ Δ ≤ u * R ∧ Δ ≤ v * F.v / 2 * R ∧ Δ ≤ w * R := by
    have ht (t : ℝ) (h : κ ≤ t) := hR.trans (mul_le_mul_of_nonneg_right h hr.le)
    refine ⟨by simpa using ht 1 ((min_le_left _ _).trans (min_le_left _ _)),
      ht u ((min_le_left _ _).trans (min_le_right _ _)),
      ht _ ((min_le_right _ _).trans (min_le_left _ _)),
      ht _ ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hX : 2 ≤ Real.exp R := by linarith [Real.add_one_le_exp R,hmin.1]
  let Y := Real.exp (R-Δ)
  have hY : Y < Real.exp R := Real.exp_lt_exp.mpr (by linarith)
  have hp := F.p_pos_real
  have hS (y) (hy : y ∈ F.heightBand Y Set.univ) : Y / (2 * F.p) ≤ (y:ℝ) ∧ (y:ℝ) ≤ Y :=
    ⟨(F.mem_heightBand.mp hy).1,(F.mem_heightBand.mp hy).2.1⟩
  have hI (n) (hn : n ∈ F.timeBand Δ) : (n:ℝ) ≤ v * R := by
    have hn' := (abs_le.mp (F.mem_timeBand.mp hn).2).2
    have ht := (le_div_iff₀ hv).mpr
      (show Real.sqrt Δ * Real.log Δ * F.v ≤ Δ by linarith [hW.2])
    apply (mul_le_mul_iff_left₀ hv).mp
    nlinarith [mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 2*(Δ/F.v) by linarith) hv.le,
      div_mul_cancel₀ Δ hv.ne',hmin.2.2.1]
  have e1 := (F.marked_truncation (K := K) hv (by linarith : 1 ≤ Real.exp R) hd0 hW.2 δ m φ hφ).trans
    (hB' R hmin.2.1)
  have e2 := h2 hX hY (F.timeBand Δ) (F.heightBand Y Set.univ) hI (fun y hy => ⟨by
    exact_mod_cast (lt_of_lt_of_le (show (0:ℝ) < Y / (2 * F.p) by unfold Y; positivity) (hS y hy).1), (hS y hy).2⟩)
    (fun n w => F.fullTest δ Δ n m (fun y => φ (.height y)) (F.extendWord w))
    (fun _ _ _ => hφ ..)
  have e3 := hD' R hmin.2.2.2 m hlo hhi (F.timeBand Δ) (F.heightBand Y Set.univ) (fun _ hn => F.mem_timeBand.mp hn)
    hS (fun n y z => φ (.height y) ((Real.sqrt Δ)⁻¹ • F.fullMark Δ n z))
    (fun _ _ _ => hφ ..)
  have he := (Real.exp_le_exp.mpr (show -R/2 ≤ -(1/2*Δ) by linarith [hmin.1])).trans
    (exp_neg_mul_le_rpow_neg (by norm_num : (0:ℝ) < 1/2) ha hd0)
  rw [add_mul,add_mul,mul_assoc 7]
  exact (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans
    (add_le_add e1 (e2.trans (mul_le_mul_of_nonneg_left he (by norm_num))))) e3)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
