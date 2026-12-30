/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkSlice

/-!
# Uniform bounds on narrow interval tests
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- A test supported on `[0, log q)`, a half-open interval of length equal to the spacing
of consecutive exponents, sees at most one exponent sum. -/
theorem walkSlice_bound (hF : F.Admissible) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ → ℝ, (∀ t, |g t| ≤ 1) →
    (∀ t, g t ≠ 0 → 0 ≤ t ∧ t < Real.log F.q) →
    ∀ n : ℕ, 1 ≤ n → ∀ x, |F.walkSlice g n x| ≤ C / Real.sqrt n := by
  have hq := F.log_q_pos hF
  have hp := F.p_pos_real
  obtain ⟨C,hC,h⟩ := F.card_wordSum_eq_le hF
  refine ⟨C,hC,fun g hg hs n hn x => ?_⟩
  let y (s : ℕ) := x + ((n:ℝ)*Real.log F.p - s * Real.log F.q)
  have uniq (s t : ℕ) (h1 : g (y s) ≠ 0) (h2 : g (y t) ≠ 0) : s ≤ t := by
    by_contra! he
    have ht : (t:ℝ)+1 ≤ s := by exact_mod_cast he
    have h3 := (hs _ h1).1
    have h4 := (hs _ h2).2
    unfold y at h3 h4
    linarith [mul_le_mul_of_nonneg_right ht hq.le]
  by_cases hu : ∃ t, g (y t) ≠ 0
  · obtain ⟨s,hs⟩ := hu
    unfold walkSlice
    rw [← sum_filter_of_ne (fun w _ hw => le_antisymm
      (uniq (F.wordSum w) s (right_ne_zero_of_mul hw) hs)
      (uniq s (F.wordSum w) hs (right_ne_zero_of_mul hw)))]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun _ => ((F.p:ℝ)^n)⁻¹) fun w _ => ?_).trans ?_
    · rw [abs_mul,abs_of_pos (by positivity : 0 < ((F.p:ℝ)^n)⁻¹)]
      exact mul_le_of_le_one_right (by positivity) (hg _)
    · rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      exact (h n s hn).trans_eq (by ring)
  · push Not at hu
    change |∑ w : Fin n → Fin F.p, ((F.p:ℝ)^n)⁻¹ * g (y (F.wordSum w))| ≤ _
    simp only [hu,mul_zero,sum_const_zero,abs_zero]
    positivity

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
