/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PhaseTail

/-!
# Finite characteristic function bound for a scalar projection
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]

theorem runPhase_short {X : ℕ → Ω → ℝ} {n i : ℕ} {t d : ℝ}
    (ht : 0 ≤ t) (hd : 0 ≤ d) (hb : ∀ j < n, ∀ u, |X j u| ≤ t) :
    ‖runPhase P X (n-i) n - (Real.exp (-(i:ℝ)*d):ℂ)‖ ≤ i*(t+d) := by
  have h₁ : ‖runPhase P X (n-i) n - 1‖ ≤ i*t := by
    have hs (u : Ω) : |∑ j ∈ Ico (n-i) n, X j u| ≤ i*t := by
      refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => t)
        fun j hj => hb j (mem_Ico.mp hj).2 u).trans ?_)
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n-(n-i) ≤ i by omega)) ht
    have h := phase_short_diff P (fun u => ∑ j ∈ Ico (n-i) n, X j u)
      (fun _ => 0) (fun _ => 0) (r := i*t) (fun u => by simpa using hs u)
    simpa [runPhase,show unitPhase 0 = 1 by simp [unitPhase]] using h
  have h₂ : ‖(1:ℂ) - (Real.exp (-(i:ℝ)*d):ℂ)‖ ≤ i*d := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have h := Real.exp_le_one_iff.mpr (show -(i:ℝ)*d ≤ 0 by
      rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [Real.add_one_le_exp (-(i:ℝ)*d)]
  rw [mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans (add_le_add h₁ h₂)

/-- Finite sequence estimate. Only the two stated independence conditions
and the common mean of the quadratic corrections are needed for the
dependence structure. -/
theorem runPhase_estimate {X : ℕ → Ω → ℝ} {k n : ℕ} {t r d : ℝ}
    (ht : 0 ≤ t) (htr : (1+2*(k:ℝ))*t ≤ r) (hr : r ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ r^2)
    (hb : ∀ j < n, ∀ u, |X j u| ≤ t)
    (hi : ∀ i, i+1+2*k ≤ n → IndepFun (X i) (fun u => ∑ j ∈ Ico (i+1+k) n, X j u) P)
    (hj : ∀ i, i+1+2*k ≤ n →
      IndepFun (fun u => X i u ^ 2/2 + X i u * ∑ j ∈ Ico (i+1) (i+1+k), X j u)
        (fun u => ∑ j ∈ Ico (i+1+2*k) n, X j u) P)
    (hx : ∀ i < n, (∫ u, X i u ∂P) = 0)
    (he : ∀ i, i+1+2*k ≤ n →
      (∫ u, (X i u ^ 2/2 + X i u * ∑ j ∈ Ico (i+1) (i+1+k), X j u) ∂P) = d) :
    ‖runPhase P X 0 n - (Real.exp (-(n:ℝ)*d):ℂ)‖ ≤
      2*k*(t+d) + n*((2*Real.exp 1+4)*r^3) := by
  have hr0 : 0 ≤ r := (by positivity : 0 ≤ (1+2*(k:ℝ))*t).trans htr
  let f := fun l : ℕ => runPhase P X (n-l) n
  have hs (l : ℕ) (hl : l ≤ 2*k) :
      ‖f l - (Real.exp (-(l:ℝ)*d):ℂ)‖ ≤ 2*k*(t+d) :=
    (runPhase_short P ht hd hb).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hl) (by positivity))
  have hf (l : ℕ) (hl : l ≥ 2*k) (hn : l < n) :
      ‖f (l+1) - (Real.exp (-d):ℂ)*f l‖ ≤ (2*Real.exp 1+4)*r^3 := by
    let i := n-(l+1)
    have hi' : i+1+2*k ≤ n := by unfold i; omega
    unfold f
    rw [show n-l = i+1 by unfold i; omega]
    exact runPhase_step P hi' ht htr hr hd hd' hb (hi i hi') (hj i hi')
      (hx i (by omega)) (he i hi')
  simpa only [f,Nat.sub_self] using phase_recurrence f _ hd (by positivity :
    0 ≤ (2*Real.exp 1+4)*r^3) hs n hf n le_rfl

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
