/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainScale

/-!
# Concentration for a uniformly sampled middle word
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Uniform bound before applying concentration to the retained letters. -/
theorem shellSlice_abs (Δ r : ℝ) (b n : ℕ) (J : ℕ → Fin F.p) :
    |F.shellSlice Δ r b n J| ≤ 2 := by
  have hp := F.p_pos_real
  have h (t : ℝ) : |shellWeight t| ≤ 2 := by
    unfold shellWeight
    split
    · rename_i ht
      rw [abs_of_pos (Real.exp_pos t)]
      exact (Real.exp_le_exp.mpr ht.2.le).trans_eq (Real.exp_log (by norm_num))
    · norm_num
  unfold shellSlice
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => ((F.p:ℝ)^(n-b))⁻¹ * 2) fun w _ => ?_).trans ?_
  · rw [abs_mul,abs_of_pos (by positivity : 0 < ((F.p:ℝ)^(n-b))⁻¹)]
    exact mul_le_mul_of_nonneg_left (h _) (by positivity)
  · simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,
      Nat.cast_pow,← mul_assoc,mul_inv_cancel₀ (by positivity : (F.p:ℝ)^(n-b) ≠ 0),one_mul]
    exact le_rfl

/-- A uniform average over a fixed number of letters, with an exceptional
set defined by the total exponent. -/
theorem exponent_average {n : ℕ} {r E K : ℝ} (hr : 0 ≤ r) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (g : (Fin n → Fin F.p) → ℝ)
    (hg : ∀ w, |g w| ≤ K) (ht : ∀ w, |(F.wordSum w:ℝ) - F.mu*n| < r → |g w| ≤ E) :
    |((F.p:ℝ)^n)⁻¹ * ∑ w, g w| ≤ E + 2 * Real.exp (-2*r^2 / (n*(F.dstar:ℝ)^2)) * K := by
  classical
  have hp := F.p_pos_real
  let P := fun w : Fin n → Fin F.p => r ≤ |(F.wordSum w:ℝ) - F.mu*n|
  have hb : ((univ.filter P).card:ℝ)/(F.p:ℝ)^n ≤
      2 * Real.exp (-2*r^2 / (n*(F.dstar:ℝ)^2)) := by
    rw [← F.letters_real_eq_card_words n P]
    have he (J : ℕ → Fin F.p) :
        F.wordSum (fun i : Fin n => J i) = F.expSum n J :=
      Fin.sum_univ_eq_sum_range (fun i => F.d (J i)) n
    simpa only [P,he] using F.letters_expSum_dev_le n hr
  have h (w) : |g w| ≤ E + (if P w then (1:ℝ) else 0) * K := by
    split
    · linarith [hg w]
    · rename_i hw
      simpa using ht w (lt_of_not_ge hw)
  rw [abs_mul,abs_of_pos (by positivity : 0 < ((F.p:ℝ)^n)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun w _ => h w)) (by positivity : 0 ≤ ((F.p:ℝ)^n)⁻¹)).trans ?_
  rw [sum_add_distrib,← sum_mul,sum_boole,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,mul_add,← mul_assoc,inv_mul_cancel₀
    (by positivity : (F.p:ℝ)^n ≠ 0),one_mul,← mul_assoc,inv_mul_eq_div]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hb hK) E

/-- Add the displacement of the middle word to the initial shift. -/
theorem retain_displacement (hF : F.Admissible) {a l : ℕ} {W r : ℝ}
    {J : ℕ → Fin F.p} (ha : |F.idealDecrease a J - a*F.v - r| + F.v ≤ W*F.v/4)
    {w : Fin l → Fin F.p}
    (hw : |(F.wordSum w:ℝ) - F.mu*l| < F.v/(4*Real.log F.q)*W) :
    |F.idealDecrease (a+l) (joinSeq a J (F.extendWord w)) - (a+l:ℕ)*F.v - r| + F.v ≤ W*F.v/2 := by
  have hq := F.log_q_pos hF
  have h := mul_lt_mul_of_pos_right hw hq
  rw [show F.v/(4*Real.log F.q)*W * Real.log F.q = W*F.v/4 by field_simp] at h
  rw [show F.idealDecrease (a+l) (joinSeq a J (F.extendWord w)) - (a+l:ℕ)*F.v - r =
      (F.idealDecrease a J - a*F.v - r) - ((F.wordSum w:ℝ) - F.mu*l)*Real.log F.q by
    simp only [idealDecrease,F.expSum_joinSeq,F.expSum_extend_eq,Nat.cast_add,v]
    ring]
  have ht := abs_sub (F.idealDecrease a J - a*F.v - r) (((F.wordSum w:ℝ) - F.mu*l)*Real.log F.q)
  rw [abs_mul,abs_of_pos hq] at ht
  linarith

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
