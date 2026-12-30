/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TerminalTails
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TerminalReplacement
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Erasure

/-!
# Uniform decay of the terminal replacement error
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Uniform polynomial substitution estimate for one time in the inverse formula.
The union over the possible late violations costs one factor of n. -/
theorem terminal_rate (hF : F.Admissible) (hv : 0 < F.v) {k : ℕ} (hk : 1 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (hfrac : 2 * δ * F.dstar ≤ 1) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 1 ≤ n →
      ∀ b : ℕ, 0 < b → 2 * (m : ℝ) ≤ F.mu * b →
      16 * F.p * (F.letters.real (F.lateViolation ⌊δ * m⌋₊ n) + F.markedTV k δ n m +
        F.letters.real {J | F.expSum b J < m}) ≤ C * n * (m : ℝ)^(-A) := by
  obtain ⟨c,hc,h1⟩ := F.late_violation_bound hF hv hδ
  obtain ⟨d,hd,h3⟩ := F.scarce_digits hF
  have hOD := F.oneDigitBound_of_middleRangeBound hF k
    (F.middleRangeBound_of_markedCharacterBound hF hv hk
      (F.markedCharacterBound_of_manyGoodStarts hF k (F.manyGoodStarts hF hv k)))
  obtain ⟨B,hB,h2⟩ := F.erasure_at_fraction hF k hOD hδ hfrac A hA
  have hp := F.p_pos_real
  refine ⟨16 * F.p * ((A/c)^A + B + (A/d)^A), by positivity, ?_⟩
  filter_upwards [h1, eventually_ge_atTop 1] with m hm hm1
  intro n hn b hb hb'
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := add_le_add (add_le_add ((hm n).trans (mul_le_mul_of_nonneg_left
    (exp_neg_mul_le_rpow_neg hc hA hm0) (Nat.cast_nonneg n)))
    ((h2 n m hn hm1).trans (le_mul_of_one_le_left (by positivity) hn1)))
    (((h3 m b hb hb').trans (exp_neg_mul_le_rpow_neg hd hA hm0)).trans
      (le_mul_of_one_le_left (by positivity) hn1))
  exact (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 16 * F.p)).trans
    (le_of_eq (by ring))

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
