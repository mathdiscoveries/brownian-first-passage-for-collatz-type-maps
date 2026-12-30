/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PhaseGap
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Reduced rational approximations for the renewal phase
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Approximation step in Lemma 11. Using a reduced rational retains
coprimality, so a full block permutes the equally spaced grid. -/
theorem phase_approximation (hF : F.Admissible) (d h : ℕ) (hh : 0 < h) :
    ∃ e c : ℝ, 0 < e ∧ 0 < c ∧ ∀ H : ℕ, 0 < H → ∃ r : ℚ,
      c * (H : ℝ)^e ≤ r.den ∧ r.den ≤ H ∧
      |(Real.log F.p - d * Real.log F.q) / (h * Real.log F.q) - (r:ℝ)| ≤
        1 / ((H : ℝ) * r.den) := by
  obtain ⟨K,c,hK,hc,hs⟩ := F.phase_separation hF d h hh
  let ω := (Real.log F.p - d * Real.log F.q) / (h * Real.log F.q)
  refine ⟨K⁻¹,c ^ K⁻¹, by positivity, by positivity, ?_⟩
  intro H hH
  obtain ⟨r,hr,hden⟩ := Real.exists_rat_abs_sub_le_and_den_le ω hH
  have h₁ : (0:ℝ) < r.den := by exact_mod_cast r.pos
  have h₂ : (0:ℝ) < H := by exact_mod_cast hH
  have h₃ : |ω - (r : ℝ)| ≤ 1 / ((H : ℝ) * r.den) :=
    hr.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) h₁.le))
  refine ⟨r, ?_, hden, h₃⟩
  have he : |(r.den : ℝ) * ω - r.num| ≤ 1 / (H : ℝ) := by
    rw [← div_div, le_div_iff₀ h₁] at h₃
    rw [← abs_of_pos h₁, ← abs_mul, sub_mul, Rat.cast_def, div_mul_cancel₀ _ h₁.ne',
      mul_comm] at h₃
    exact h₃
  have hx := (hs r.den r.num r.pos).trans he
  rw [Real.rpow_neg h₁.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) h₂, one_mul] at hx
  rw [← Real.mul_rpow hc.le h₂.le, Real.rpow_inv_le_iff_of_pos (by positivity) h₁.le hK]
  exact hx

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
