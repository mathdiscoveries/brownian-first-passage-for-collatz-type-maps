/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WordConcentration
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Second-order characteristic function comparison for overlapping windows
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- The unit complex exponential used to test a real projection. -/
noncomputable def unitPhase (x : ℝ) : ℂ := Complex.exp (Complex.I * x)

@[simp] theorem norm_unitPhase (x : ℝ) : ‖unitPhase x‖ = 1 := by
  simp [unitPhase,Complex.norm_exp]

theorem unitPhase_add (x y : ℝ) :
    unitPhase (x+y) = unitPhase x * unitPhase y := by
  simp [unitPhase,mul_add,Complex.exp_add]

theorem unitPhase_diff (x y : ℝ) : ‖unitPhase (x+y) - unitPhase y‖ ≤ |x| := by
  rw [unitPhase_add,← sub_one_mul,norm_mul,norm_unitPhase,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem phase_taylor {x r : ℝ} (hx : |x| ≤ r) (hr : r ≤ 1) :
    ‖unitPhase x - (1 + Complex.I * x - (x:ℂ)^2/2)‖ ≤ r^3 * Real.exp 1 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (Complex.I * x) 3
  have e : (∑ m ∈ range 3, (Complex.I * x)^m / m.factorial) =
      1 + Complex.I * x - (x:ℂ)^2/2 := by
    norm_num [sum_range_succ,Nat.factorial,mul_pow,Complex.I_sq]
    ring
  rw [e,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _)
    (Real.exp_le_exp.mpr (hx.trans hr)) (Real.exp_pos _).le
    (pow_nonneg ((abs_nonneg _).trans hx) _))

/-- The first-order term will vanish by independence of the first window
from the far tail. The quadratic term uses the more distant tail. -/
theorem phase_remove {x y z r : ℝ} (w : ℝ) (hb : |x| + |y| + |z| ≤ r) (hr : r ≤ 1) :
    ‖unitPhase ((x+y)+(z+w)) - unitPhase (y+(z+w)) -
       Complex.I * x * unitPhase (z+w) + ((x^2/2+x*y:ℝ):ℂ) * unitPhase w‖ ≤
      (2 * Real.exp 1 + 2) * r^3 := by
  have hx : |x| ≤ r := by linarith [abs_nonneg y,abs_nonneg z]
  have hy : |y| ≤ r := by linarith [abs_nonneg x,abs_nonneg z]
  have hz : |z| ≤ r := by linarith [abs_nonneg x,abs_nonneg y]
  have h0 := (abs_nonneg _).trans hx
  have he : |x^2/2+x*y| ≤ 2*r^2 := by
    refine (abs_add_le ..).trans ?_
    rw [abs_div,abs_of_nonneg (sq_nonneg x),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hu := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hu
    nlinarith [mul_le_mul hx hy (abs_nonneg _) h0]
  let T := fun t : ℝ => unitPhase t - (1 + Complex.I * t - (t:ℂ)^2/2)
  rw [unitPhase_add (x+y),unitPhase_add y]
  have hxy := phase_taylor ((abs_add_le x y).trans (show |x|+|y| ≤ r by
    linarith [abs_nonneg z])) hr
  refine le_trans (b := ‖(T (x+y) - T y) * unitPhase (z+w) -
    ((x^2/2+x*y:ℝ):ℂ) * (unitPhase (z+w) - unitPhase w)‖) (le_of_eq ?_) ?_
  · unfold T
    congr 1
    push_cast
    ring
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_unitPhase,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add ((norm_sub_le ..).trans (add_le_add hxy (phase_taylor hy hr)))
    (mul_le_mul he ((unitPhase_diff _ _).trans hz) (norm_nonneg _) (by positivity))).trans ?_
  exact le_of_eq (by ring)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
