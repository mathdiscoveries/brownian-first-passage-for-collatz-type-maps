/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.InverseSum

/-!
# Exponential accuracy for inverse first-passage sums
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped Classical

/-- Absorb the number of words, possible times and boundary tests into one exponential. -/
theorem inverse_error_sum {p A : ℝ} (hp : 1 ≤ p) (ha : 1 ≤ A)
    (I : Finset ℕ) (N : ℕ) (hi : ∀ n ∈ I, n ≤ N) :
    ∑ n ∈ I, p^n * (1 + (n+2 : ℝ)*(2*A^n+1)) ≤ 7 * (4*p*A)^N := by
  have hN : (N : ℝ) + 1 ≤ 2^N := by
    exact_mod_cast (show N+1 ≤ 2^N from Nat.lt_two_pow_self)
  have hc : (I.card : ℝ) ≤ 2^N := by
    have hh : I ⊆ range (N+1) := fun n hn => mem_range.mpr (Nat.lt_succ_of_le (hi n hn))
    have := card_le_card hh
    rw [card_range] at this
    exact le_trans (by exact_mod_cast this : (I.card : ℝ) ≤ N+1) hN
  have ht : 1 ≤ A^N := one_le_pow₀ ha
  have ht' : (1:ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
  have hb : 1 + (N+2 : ℝ)*(2*A^N+1) ≤ 7*(2:ℝ)^N*A^N := by
    calc
      _ ≤ 2^N*A^N + (2*2^N)*(3*A^N) := by
        exact add_le_add (one_le_mul_of_one_le_of_one_le ht' ht)
          (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
      _ = _ := by ring
  calc
    _ ≤ ∑ _n ∈ I, p^N * (1 + (N+2 : ℝ)*(2*A^N+1)) := by
      refine sum_le_sum fun n hn => ?_
      have := hi n hn
      gcongr
    _ ≤ (2:ℝ)^N * (p^N * (7*2^N*A^N)) := by
      rw [sum_const,nsmul_eq_mul]
      gcongr
    _ = 7 * (4*p*A)^N := by
      rw [show (4:ℝ) = 2*2 by norm_num, mul_pow,mul_pow,mul_pow]
      ring

/-- The finite inverse estimate with a logarithmic horizon. -/
theorem inverse_exponential (hF : F.Admissible) :
    ∃ c : ℝ, 0 < c ∧ ∀ {R Y : ℝ}, 2 ≤ Real.exp R → Y < Real.exp R →
      ∀ (I S : Finset ℕ), (∀ n ∈ I, (n:ℝ) ≤ c * R) →
      ∀ f : (n : ℕ) → (Fin n → Fin F.p) → ℕ → ℝ, (∀ n w y, |f n w y| ≤ 1) →
      |∑ n ∈ I, ∑ w : Fin n → Fin F.p, ∑ y ∈ S,
        f n w y * (F.passageMass (Real.exp R) Y n w y -
          (if F.idealCell (Real.exp R) Y n y (F.extendWord w) then 1 else 0) /
            Real.exp R)| ≤ 7 * Real.exp (-R/2) := by
  obtain ⟨A,ha,he⟩ := F.inverse_sum_error hF
  let B := 4 * (F.p:ℝ) * A
  have hp : (1:ℝ) ≤ F.p := by exact_mod_cast (by have := F.hp; omega : 1 ≤ F.p)
  have hb : 1 < B := by
    unfold B
    nlinarith
  have hl := Real.log_pos hb
  let c := (2 * Real.log B)⁻¹
  refine ⟨c,by unfold c; positivity,?_⟩
  intro R Y hX hY I S hi f hf
  have hr : 0 ≤ R := Real.exp_le_exp.mp (by rw [Real.exp_zero]; linarith)
  have hc : 0 < c := by unfold c; positivity
  let N := ⌊c * R⌋₊
  have hn : ∀ n ∈ I, n ≤ N := fun n h => Nat.le_floor (hi n h)
  have hpow : B^N ≤ Real.exp (R/2) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_exp]
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hc.le hr)) hl.le).trans ?_
    unfold c
    field_simp
    exact le_rfl
  have hd := (he hX hY I S f hf).trans (inverse_error_sum hp ha I N hn)
  have hd' := hd.trans (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 7))
  apply le_of_mul_le_mul_left _ (Real.exp_pos R)
  rw [← abs_of_pos (Real.exp_pos R),← abs_mul,abs_of_pos (Real.exp_pos R),
    mul_left_comm (Real.exp R) 7,← Real.exp_add,show R + -R/2 = R/2 by ring]
  refine le_trans (le_of_eq (congrArg abs ?_)) hd'
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_left_comm, mul_sub, mul_div_cancel₀ _ (Real.exp_pos R).ne']

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
