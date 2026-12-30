/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkBound

/-!
# Shift estimates on the local time scale
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Bookkeeping for the two terms of the maximum principle. -/
theorem shift_scale {p : ℕ} (t : Fin p → ℝ) (f : ℝ → ℝ) (i : Fin p)
    {P : ℝ} (hP : 4 ≤ P) (hp : (p : ℝ) ≤ P)
    (hf : ∀ x, |f x| ≤ P^2) (he : ∀ x, |walkDefect t f x| ≤ (P^40)⁻¹)
    (x : ℝ) : |f (x+t i) - f x| ≤ (P^10)⁻¹ := by
  have h : 1 ≤ P := by linarith
  have h0 : 0 < P := by linarith
  refine (walk_shift t f i (L := P^16) (by positivity) (by positivity) hf he x).trans ?_
  have h1 : ((P^2)^2 + (P^40)⁻¹) / P^16 ≤ 2 / P^12 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ha := inv_le_one_of_one_le₀ (one_le_pow₀ (n := 40) h)
    nlinarith [mul_le_mul_of_nonneg_right (ha.trans (one_le_pow₀ (n := 4) h))
      (by positivity : 0 ≤ P^12)]
  have h2 : Real.sqrt (((p:ℝ) + 2 * (P^2 + P^16)) * (P^40)⁻¹) ≤ 3 / P^12 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [div_pow,← div_eq_mul_inv,← pow_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    have ha : (p:ℝ) + 2 * (P^2 + P^16) ≤ 9 * P^16 := by
      linarith [pow_le_pow_right₀ h (show 2 ≤ 16 by decide),
        pow_le_pow_right₀ h (show 1 ≤ 16 by decide),pow_one P,show 0 ≤ P^16 by positivity]
    exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq (by ring)
  refine (add_le_add h1 h2).trans ?_
  rw [← add_div,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (show 5 ≤ P^2 by nlinarith)
    (by positivity : 0 ≤ P^10)]

/-- A power saving for shifts of the time window by one branch. -/
theorem window_shift (hF : F.Admissible) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 4 ≤ P → C ≤ P →
    ∀ l u : ℕ, l ≤ u → C * P^50 ≤ Real.sqrt l →
    (u:ℝ) - l ≤ P^51 →
    ∀ g : ℝ → ℝ, (∀ t, |g t| ≤ 1) →
    (∀ t, g t ≠ 0 → 0 ≤ t ∧ t < Real.log F.q) →
    ∀ i x, |F.walkWindow g l u (x + F.branchStep i) - F.walkWindow g l u x| ≤
      (P^10)⁻¹ := by
  obtain ⟨C,hC,h⟩ := F.walkSlice_bound hF
  have hp := F.p_pos_real
  refine ⟨C + F.p,by positivity,fun P hP hCP l u hlu hl hu g hg hs i x => ?_⟩
  have h0 : 0 < P := by linarith
  have h1 : 1 ≤ P := by linarith
  have ha : 0 < Real.sqrt l := lt_of_lt_of_le (by positivity) hl
  have hn : 0 < l := by exact_mod_cast Real.sqrt_pos.mp ha
  have hb (n : ℕ) (hn' : l ≤ n) (y : ℝ) : |F.walkSlice g n y| ≤ (P^50)⁻¹ := by
    refine (h g hg hs n (by omega) y).trans ?_
    rw [← one_div,div_le_div_iff₀ (ha.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hn')))
      (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + F.p)
      (by positivity)).trans (hl.trans (Real.sqrt_le_sqrt (by exact_mod_cast hn')))
  apply shift_scale F.branchStep _ i hP (by linarith) _ _ x
  · intro y
    unfold walkWindow
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n hn =>
      hb n (mem_Ico.mp hn).1 y).trans ?_)
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hlu,← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    exact hu.trans (by nlinarith [pow_le_pow_right₀ h1 (show 51 ≤ 52 by decide)])
  · intro y
    rw [F.walkWindow_defect g hlu,abs_mul,abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (hb u hlu y) (hb l le_rfl y))) hp.le).trans ?_
    rw [← two_mul,← mul_assoc,← div_eq_mul_inv,← one_div,div_le_div_iff₀
      (by positivity) (by positivity),one_mul]
    have he : (F.p:ℝ)*2 ≤ P^10 := by
      have h2 := pow_le_pow_right₀ h1 (show 2 ≤ 10 by decide)
      nlinarith
    exact (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (by ring)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
