/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PhaseExpand

/-!
# Accumulation of the one-window errors
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Reintroduce the two discarded tails in the quadratic term and
exponentiate its mean. -/
theorem phase_decay {a b c : ℂ} {r d : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ r^2)
    (h : ‖a - b + (d:ℂ)*c‖ ≤ (2*Real.exp 1+2)*r^3)
    (he : ‖b-c‖ ≤ r) (hb : ‖b‖ ≤ 1) :
    ‖a - (Real.exp (-d):ℂ)*b‖ ≤ (2*Real.exp 1+4)*r^3 := by
  have hr2 : r^2 ≤ 1 := by nlinarith
  have hs : |Real.exp (-d)-1-(-d)| ≤ d^2 := by
    simpa [Real.norm_eq_abs,abs_of_nonneg hd] using
      Real.norm_exp_sub_one_sub_id_le (x := -d) (by
        rw [Real.norm_eq_abs,abs_neg,abs_of_nonneg hd]
        exact hd'.trans hr2)
  have h₁ : ‖(d:ℂ)*(b-c)‖ ≤ r^3 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd,pow_succ]
    exact mul_le_mul hd' he (norm_nonneg _) (sq_nonneg _)
  have h₂ : ‖((Real.exp (-d)-1-(-d):ℝ):ℂ)*b‖ ≤ r^3 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul hs hb (norm_nonneg _) (sq_nonneg _)).trans ?_
    rw [mul_one]
    exact (pow_le_pow_left₀ hd hd' 2).trans (by
      rw [← pow_mul]; exact pow_le_pow_of_le_one hr hr' (by decide))
  rw [show a - (Real.exp (-d):ℂ)*b =
    (a-b+(d:ℂ)*c) + (d:ℂ)*(b-c) - ((Real.exp (-d)-1-(-d):ℝ):ℂ)*b by push_cast; ring]
  exact (norm_sub_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add h h₁)) h₂).trans (le_of_eq (by ring)))

/-- Accumulation of the cubic errors over all windows, allowing a short
initial segment controlled separately. -/
theorem phase_recurrence (f : ℕ → ℂ) (m : ℕ) {d A B : ℝ} (hd : 0 ≤ d) (hA : 0 ≤ A)
    (hsmall : ∀ n ≤ m, ‖f n - (Real.exp (-(n:ℝ)*d):ℂ)‖ ≤ B)
    (N : ℕ) (hstep : ∀ n ≥ m, n < N → ‖f (n+1) - (Real.exp (-d):ℂ)*f n‖ ≤ A) (n : ℕ) (hnN : n ≤ N) :
    ‖f n - (Real.exp (-(n:ℝ)*d):ℂ)‖ ≤ B + n*A := by
  induction n with
  | zero => simpa using hsmall 0 (Nat.zero_le _)
  | succ n ih =>
    by_cases hn : n < m
    · exact (hsmall _ hn).trans (le_add_of_nonneg_right (by positivity))
    have he : ‖(Real.exp (-d):ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith)
    rw [Nat.cast_succ,show -((n:ℝ)+1)*d = -d + -(n:ℝ)*d by ring,Real.exp_add,
      Complex.ofReal_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((Real.exp (-d):ℂ)*f n) _).trans ?_
    rw [← mul_sub,norm_mul]
    exact (add_le_add (hstep n (le_of_not_gt hn) hnN)
      (mul_le_mul he (ih (by omega)) (norm_nonneg _) zero_le_one)).trans (le_of_eq (by ring))

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
