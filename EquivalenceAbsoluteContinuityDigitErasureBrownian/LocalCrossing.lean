/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.LocalCounts

/-!
# Logarithmic control through the first crossing
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Large inputs cannot lose more than the factor 2p in one step. -/
theorem large_step_lower (hF : F.Admissible) {x : ℕ} (hx : 0 < x)
    (hR : 2 * (∑ j, (F.r j).natAbs : ℕ) ≤ x) :
    (x : ℝ) / (2 * F.p) ≤ F.T x := by
  have hp : 0 < (F.p : ℝ) := by exact_mod_cast (by have := F.hp; omega : 0 < F.p)
  rw [div_le_iff₀ (by positivity)]
  have he := F.p_mul_T hF hx
  have hr := single_le_sum (f := fun j => (F.r j).natAbs)
    (fun j _ => Nat.zero_le _) (mem_univ (F.res x))
  have hq : (1 : ℤ) ≤ (F.q : ℤ) ^ F.d (F.res x) :=
    one_le_pow₀ (by have := hF.two_le_q; omega)
  have h1 := mul_le_mul_of_nonneg_right hq (Int.natCast_nonneg x)
  have h2 : (x : ℤ) ≤ F.T x * (2 * (F.p : ℤ)) := by
    rw [show (F.T x : ℤ) * (2 * F.p) = 2 * (F.p * (F.T x : ℤ)) by ring, he]
    omega
  exact_mod_cast h2

/-- The comparison is used only up to the first crossing or the coding horizon. -/
theorem local_log_band (hF : F.Admissible) {k n x : ℕ} {C Y r : ℝ}
    (hC : 0 ≤ C) (hCb : ∀ a : ℕ, 0 < a → |F.logIncrementError a| ≤ C / a)
    (hY : 0 < Y) (hCY : n * C ≤ Y) (hx : 0 < x)
    (hdev : ∀ j ≤ n, ‖F.prefixVec k j (F.orbitZ x)‖ ≤ r)
    (j : ℕ) (hj : j ≤ n) (hh : ∀ i < j, Y ≤ ((F.T^[i] x : ℕ) : ℝ)) :
    |Real.log (F.T^[j] x) - Real.log x + j * F.v| ≤ 1 + r * Real.log F.q := by
  have h1 := F.log_band hF hC hY hCb hx j hh
  have h2 := (F.prefixVec_exponent k x j).trans (hdev _ hj)
  have h3 : j * (C / Y) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hY, one_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hC).trans hCY
  have hq := Real.log_nonneg (show (1 : ℝ) ≤ F.q by
    exact_mod_cast (by have := hF.two_le_q; omega : 1 ≤ F.q))
  rw [abs_le] at h1 h2 ⊢
  unfold v
  constructor <;> linarith [mul_le_mul_of_nonneg_right h2.1 hq, mul_le_mul_of_nonneg_right h2.2 hq]

/-- Bracket the crossing using the deviation bounds at the hitting time
and at its predecessor. The second bound is unnecessary for a time-zero hit. -/
theorem local_crossing (hF : F.Admissible) (hv : 0 < F.v)
    {x n : ℕ} {X Y z W D : ℝ} (hY : 0 < Y) (hz : Y ≤ z) (hz' : z ≤ X)
    (hx : X ≤ x) (hx' : (x : ℝ) < 2 * X)
    (hR : 2 * ((∑ j, (F.r j).natAbs : ℕ) : ℝ) ≤ Y)
    (hw : D + Real.log 2 + F.v ≤ W * F.v)
    (hn : Real.log X - Real.log Y + D + Real.log 2 ≤ n * F.v)
    (hb : ∀ j ≤ n, (∀ i < j, Y ≤ ((F.T^[i] x : ℕ) : ℝ)) →
        |Real.log (F.T^[j] x) - Real.log x + j * F.v| ≤ D) :
    ∃ s : ℕ, F.tau z x = s ∧ s ≤ n ∧
      z / (2 * F.p) ≤ ((F.T^[s] x : ℕ) : ℝ) ∧ ((F.T^[s] x : ℕ) : ℝ) ≤ z ∧
      |(s : ℝ) - Real.log (X/z) / F.v| ≤ W := by
  have hz0 := hY.trans_le hz
  have hX := hz0.trans_le hz'
  have hx0 := hX.trans_le hx
  have hxN : 0 < x := by exact_mod_cast hx0
  have hl := Real.log_le_log hX hx
  have hu := Real.log_le_log hx0 hx'.le
  rw [Real.log_mul (by norm_num) hX.ne'] at hu
  have hex : ∃ j : ℕ, ((F.T^[j] x : ℕ) : ℝ) ≤ z ∧ j ≤ n := by
    by_contra! h
    have hlt (j : ℕ) (hj : j ≤ n) : z < ((F.T^[j] x : ℕ) : ℝ) :=
      lt_of_not_ge fun he => hj.not_gt (h j he)
    have he := hb n le_rfl fun i hi => hz.trans (hlt i hi.le).le
    linarith [(abs_le.mp he).2, Real.log_lt_log hY (hz.trans_lt (hlt n le_rfl))]
  let s := Nat.find hex
  obtain ⟨hs, hsn⟩ := Nat.find_spec hex
  have hpre (i : ℕ) (hi : i < s) : z < ((F.T^[i] x : ℕ) : ℝ) :=
    lt_of_not_ge fun h => Nat.find_min hex hi ⟨h, hi.le.trans hsn⟩
  refine ⟨s, F.tau_eq_coe hs hpre, hsn, ?_, hs, ?_⟩
  · have hp : 1 ≤ (F.p : ℝ) := by
      exact_mod_cast (by have := F.hp; omega : 1 ≤ F.p)
    cases hss : s with
    | zero =>
      simpa using (div_le_self hz0.le (by linarith : (1 : ℝ) ≤ 2 * F.p)).trans (hz'.trans hx)
    | succ i =>
      have hi := hpre i (by omega)
      have hR' : 2 * (∑ j, (F.r j).natAbs : ℕ) ≤ F.T^[i] x := by
        exact_mod_cast hR.trans (hz.trans hi.le)
      rw [Function.iterate_succ_apply']
      exact (div_le_div_of_nonneg_right hi.le (by positivity)).trans
        (F.large_step_lower hF (F.iterate_T_pos hF hxN i) hR')
  · have hlog := Real.log_le_log (show (0 : ℝ) < F.T^[s] x by
      exact_mod_cast F.iterate_T_pos hF hxN s) hs
    have he := hb s hsn fun i hi => hz.trans (hpre i hi).le
    have hd := (abs_nonneg _).trans he
    have hl2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    rw [Real.log_div hX.ne' hz0.ne', abs_le]
    constructor
    · field_simp
      linarith [(abs_le.mp he).1]
    · field_simp
      by_cases hs0 : s = 0
      · rw [hs0, Nat.cast_zero]
        linarith [Real.log_le_log hz0 hz']
      have hi := hpre (s-1) (by omega)
      have hi' := hb (s-1) (by change s ≤ n at hsn; omega)
        (fun i hii => hz.trans (hpre i (by omega)).le)
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at hi'
      linarith [(abs_le.mp hi').2, Real.log_lt_log hz0 hi]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
