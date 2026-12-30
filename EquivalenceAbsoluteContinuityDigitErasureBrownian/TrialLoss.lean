/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TrialWindow
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.SplitMass

/-!
# Geometric savings after summing the exceptional sections
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- A logarithmic factor fits in any fixed positive power of the level. -/
theorem log_margin {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log n ≤ Real.exp (a * Real.log n) := by
  have he := ((isLittleO_log_rpow_atTop ha).const_mul_left C).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he, eventually_gt_atTop 0] with n hn hn0
  have hl : (0 : ℝ) < n := by exact_mod_cast hn0
  simp only [Real.norm_eq_abs, one_mul, Real.rpow_def_of_pos hl,
    abs_of_pos (Real.exp_pos _)] at hn
  rw [mul_comm a]
  exact (le_abs_self _).trans hn

/-- Normalize the concentration radius by the square root of the fresh length.
The geometric factor pays for the logarithmic radius lost in the local bound. -/
theorem inspection_loss {C L d a : ℝ} (hC : 0 ≤ C) (hd : 0 < d)
    (hL : 1 ≤ L) (ht : a ≤ L) (hlog : L ≤ Real.exp (a * L))
    {e m : ℝ} (he : 1 ≤ Real.sqrt e) (hm : m ≤ Real.sqrt e)
    {j : ℕ} (hj : 2 * a * L ≤ j * Real.log 2) :
    let r := Real.sqrt e * d * L
    2 * Real.exp (-2 * r ^ 2 / (e * d ^ 2)) +
      C / Real.sqrt e * ((2 * r + 3 + 2 * m) * (1 / 2) ^ j) ≤
        (2 + C * (2 * d + 5)) * Real.exp (-(a * L)) := by
  intro r
  have he0 : 0 < e := Real.sqrt_pos.mp (lt_of_lt_of_le one_pos he)
  have hx : 0 < Real.sqrt e := by positivity
  have hL0 : 0 < L := by linarith
  have hexp : -2 * r ^ 2 / (e * d ^ 2) ≤ -(a * L) := by
    have heq : r ^ 2 = e * d ^ 2 * L ^ 2 := by
      unfold r
      rw [mul_pow, mul_pow, Real.sq_sqrt he0.le]
    rw [heq, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show a * L ≤ 2 * L ^ 2 by nlinarith) (show 0 ≤ e * d ^ 2 by positivity)]
  have hhalf : ((1 / 2 : ℝ) ^ j) ≤ Real.exp (-(2 * a * L)) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp, Real.log_pow,
      Real.log_div one_ne_zero (by norm_num), Real.log_one]
    linarith
  have hr : 2 * r + 3 + 2 * m ≤ Real.sqrt e * ((2 * d + 5) * Real.exp (a * L)) := by
    unfold r
    nlinarith only [hm, he, mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ Real.sqrt e * (2 * d + 5) by positivity),
      mul_le_mul_of_nonneg_left hL hx.le]
  rw [add_mul (2 : ℝ) (C * _)]
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num : (0 : ℝ) ≤ 2)) ?_
  calc
    _ ≤ C / Real.sqrt e * (Real.sqrt e * ((2 * d + 5) * Real.exp (a * L)) *
        Real.exp (-(2 * a * L))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hr hhalf (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hx.ne', ← mul_assoc, mul_assoc (C * _),
        ← Real.exp_add, show a * L + -(2 * a * L) = -(a * L) by ring]

theorem log_large (B : ℝ) : ∀ᶠ n : ℕ in atTop, B ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop B)

/-- Choose the number of scales so their total length is at most the fourth root
of the level, leaving a power saving even after allowing logarithmically many good starts. -/
theorem inspection_scales {R : ℕ} (hR : 1 < R) (h L₀ : ℕ) :
    ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop, ∃ j : ℕ,
      2 * a * Real.log n ≤ j * Real.log 2 ∧
      2 * ((L₀ + 1 : ℝ) * (κ * Real.log n) + L₀) ≤ j ∧
      ((h * R ^ j : ℕ) : ℝ) ≤ Real.exp (1/4 * Real.log n) := by
  have hR' : (1 : ℝ) < R := by exact_mod_cast hR
  have hr := Real.log_pos hR'
  let β := (1/8) / Real.log R
  have hβ : 0 < β := by unfold β; positivity
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨β * Real.log 2 / 4, β / (4 * (L₀ + 1 : ℝ)), by positivity, by positivity, ?_⟩
  filter_upwards [log_large 1, log_large ((4 * L₀ + 2 : ℝ) / β),
    log_margin (by norm_num : (0 : ℝ) < 1/8) h] with n hn hL hh
  rw [div_le_iff₀ hβ] at hL
  let j := ⌊β * Real.log n⌋₊
  have hl : β * Real.log n < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hu : (j : ℝ) ≤ β * Real.log n := Nat.floor_le (mul_nonneg hβ.le (by linarith))
  refine ⟨j, ?_, ?_, ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right
      (show β * Real.log n / 2 ≤ (j : ℝ) by linarith [(Nat.cast_nonneg (α := ℝ) L₀)]) h2.le]
  · rw [← mul_assoc (L₀ + 1 : ℝ), show (L₀ + 1 : ℝ) * (β / (4 * (L₀ + 1 : ℝ))) = β / 4 by
      field_simp]
    linarith
  · have hp : (R : ℝ) ^ j ≤ Real.exp (1/8 * Real.log n) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_exp]
      calc
        _ ≤ β * Real.log n * Real.log R := mul_le_mul_of_nonneg_right hu hr.le
        _ = _ := by unfold β; field_simp
    push_cast
    rw [show 1/4 * Real.log n = 1/8 * Real.log n + 1/8 * Real.log n by ring, Real.exp_add]
    exact mul_le_mul (by nlinarith : (h : ℝ) ≤ _) hp (by positivity) (by positivity)

/-- The strict drift inequality leaves room on both sides of the typical section. -/
theorem inspection_margin {μ δ t d L D h e m C : ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hh : 0 ≤ h) (hL : 1 ≤ L) (ht : 1 ≤ t) (hh' : h ≤ t)
    (hD : t ^ 2 ≤ D) (he : D ≤ e) (he' : e ≤ D + h)
    (hm : m ≤ t)
    (hslack : (2 * (μ * h + d + C) / min μ δ) * L ≤ t) :
    t ≤ Real.sqrt e ∧
    C * m ≤ μ * e - Real.sqrt e * d * L ∧
    μ * e + Real.sqrt e * d * L + C * m ≤ D * (μ + δ) := by
  have hs := lt_min hμ hδ
  have hroot : t ≤ Real.sqrt e := Real.le_sqrt_of_sq_le (hD.trans he)
  have h1 : 1 ≤ Real.sqrt e := ht.trans hroot
  have he0 : 0 ≤ e := le_trans (sq_nonneg t) (hD.trans he)
  have hD0 : 0 ≤ D := (sq_nonneg t).trans hD
  have hr := Real.sq_sqrt he0
  rw [div_mul_eq_mul_div, div_le_iff₀ hs] at hslack
  have htotal : μ * h + Real.sqrt e * d * L + C * m ≤ D * min μ δ := by
    have ha : μ * h + d * L + C ≤ Real.sqrt e * min μ δ / 2 := by
      have := mul_le_mul_of_nonneg_right hroot hs.le
      nlinarith [mul_nonneg (show 0 ≤ μ * h + C by positivity) (sub_nonneg.mpr hL)]
    calc
      _ ≤ Real.sqrt e * (μ * h + d * L + C) := by
        nlinarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg hμ.le hh),
          mul_le_mul_of_nonneg_left (hm.trans hroot) hC]
      _ ≤ Real.sqrt e * (Real.sqrt e * min μ δ / 2) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      _ ≤ _ := by
        have hx : e ≤ 2 * D := by nlinarith
        nlinarith only [mul_le_mul_of_nonneg_right (show Real.sqrt e ^ 2 ≤ 2 * D by linarith) hs.le]
  refine ⟨hroot, ?_, ?_⟩
  · nlinarith only [htotal, mul_le_mul_of_nonneg_left (min_le_left μ δ) hD0,
      mul_le_mul_of_nonneg_left he hμ.le, mul_nonneg hμ.le hh]
  · nlinarith only [htotal, mul_le_mul_of_nonneg_left (min_le_right μ δ) hD0,
      mul_le_mul_of_nonneg_left he' hμ.le]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
