/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PhaseBlock
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ShellPhase
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RotationBlocks

/-!
# Uniform error in terms of the rational denominator
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Error for a complete run, including its partial last block. -/
theorem shell_phase_run {A ω : ℝ} (hA : Real.log 2 ≤ A) (r : ℚ)
    (h : |ω - (r:ℝ)| ≤ 1 / ((r.den:ℝ) * r.den)) (M : ℕ) (x : ℝ) :
    |(∑ i ∈ range M, shellPhase A (i * ω + x)) - M / A| ≤
      3 * ((1 + 2 * (Real.exp A * A / (Real.exp A - 1))) * (M / (r.den:ℝ)) + r.den) := by
  have h₀ := (Real.log_pos (show (1:ℝ) < 2 by norm_num)).trans_le hA
  have hp : 0 < Real.exp A - 1 := by linarith [Real.add_one_le_exp A]
  let C := 1 + 2 * (Real.exp A * A / (Real.exp A - 1))
  have he (y : ℝ) : |(∑ i ∈ range M, sawExp A (i * ω + y)) - M / A| ≤
      C * (M / (r.den:ℝ)) + r.den := by
    have H := rotation_blocks (f := fun z => sawExp A z - 1/A) (ω := ω) (C := C)
      r.pos (by unfold C; positivity) zero_le_one (sawExp_bound h₀)
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one_div, one_mul] at H
    exact H (sawExp_block h₀ r h) M y
  simp_rw [shellPhase_split hA, add_sub_assoc]
  rw [sum_sub_distrib, ← Finset.mul_sum]
  change _ ≤ 3 * (C * (M / (r.den:ℝ)) + r.den)
  obtain ⟨hl,hu⟩ := abs_le.mp (he x)
  obtain ⟨hl',hu'⟩ := abs_le.mp (he (x - Real.log 2 / A))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
