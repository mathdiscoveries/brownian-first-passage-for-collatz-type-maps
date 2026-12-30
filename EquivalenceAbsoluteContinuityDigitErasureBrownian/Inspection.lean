/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TrialLoss
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TrialSearch

/-!
# The uniform estimate after a deep start
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped Classical in
/-- A deep start forces logarithmically many good starts in the window except on
a set of fresh letters of polynomially small measure. -/
theorem deep_estimate (hF : F.Admissible) (hv : 0 < F.v) {ε : ℝ} {K : ℕ}
    (hε : 2 * ε * (F.p : ℝ) ^ K * (F.q : ℝ) ^ K < 1) (hε0 : 0 < ε)
    {h : ℕ} (hh : 0 < h) (hKh : h ≤ K) (hKd : h * F.dstar ≤ K) :
    ∃ a κ B : ℝ, 0 < a ∧ 0 < κ ∧ 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (c : ℤ), ¬ (F.q : ℤ) ∣ c → ∀ (u i b : ℕ), u ≤ i → ∀ w : ℕ → Fin F.p,
      F.expSum (h * i) w < n →
      F.badPair ε n c (F.expSum (h * i) w) (h * i + h) →
      let D := F.topH (F.triAt ε n c h w i) - (h * i + h)
      let t := Real.exp (1/4 * Real.log n)
      t ^ 2 ≤ D → ((h * i : ℕ) : ℝ) + D + 2 * h + t ≤ ((h * b : ℕ) : ℝ) →
      F.letters.real {J | (((Ico u b).filter (F.GoodAt ε n c h
        (catTrial (h * i) w J))).card : ℝ) < κ * Real.log n} ≤ B * (n : ℝ) ^ (-a) := by
  have hq : (1 : ℝ) < F.q := by exact_mod_cast hF.two_le_q
  have hp : (1 : ℝ) < F.p := by exact_mod_cast F.hp
  obtain ⟨C', hC'⟩ := pow_unbounded_of_one_lt ((F.p : ℝ) ^ 2) hq
  let C₁ := max C' F.dstar
  have hC₁ := hC'.le.trans (pow_le_pow_right₀ hq.le (le_max_left C' F.dstar))
  let R := 16 * (2 * C₁ + 1)
  have hR : 1 < R := by unfold R; omega
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ((F.q : ℝ) ^ (R + 2 * C₁)) hp
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (M + 2) hR
  have hL₀ := hL.le.trans (pow_le_pow_right₀ hR.le (Nat.le_succ L))
  obtain ⟨a, κ, ha, hκ, hj⟩ := inspection_scales hR h (L + 1)
  obtain ⟨C, hC0, hC⟩ := F.letters_expSum_eq_le hF
  obtain ⟨l, hl⟩ := F.exists_d_pos hF
  have hd : (0 : ℝ) < F.dstar := by
    exact_mod_cast lt_of_lt_of_le hl (le_sup (f := F.d) (mem_univ l))
  have hμ := F.mu_pos hF
  have hq' := F.log_q_pos hF
  let δ := F.v / Real.log F.q
  have hδ : 0 < δ := div_pos hv hq'
  have heq : (F.mu + δ) * Real.log F.q = Real.log F.p := by
    unfold δ
    rw [add_mul, div_mul_cancel₀ _ hq'.ne']
    unfold v
    ring
  refine ⟨a, κ, 2 + C * (2 * F.dstar + 5), ha, hκ, by positivity, ?_⟩
  filter_upwards [hj, eventually_gt_atTop 0, log_large 1, log_large a, log_margin ha 1,
    log_margin (by norm_num : (0 : ℝ) < 1/4) h,
    log_margin (by norm_num : (0 : ℝ) < 1/4)
      (2 * (F.mu * h + F.dstar + C₁) / min F.mu δ)] with n hn hn0 hn1 hna hlog hht hslack
  obtain ⟨j, hja, hjκ, hm⟩ := hn
  intro c hc u i b hui w hlt hb D t hD hfit
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have ht : 1 ≤ t := Real.one_le_exp_iff.mpr (by linarith)
  have hht' : (h : ℝ) ≤ t := le_trans (le_mul_of_one_le_right (by positivity) hn1) hht
  let e := h * (D / h + 1)
  have he : D < e := by unfold e; have := Nat.lt_div_mul_add (a := D) hh; nlinarith
  have he' : e ≤ D + h := by unfold e; have := Nat.div_mul_le_self D h; nlinarith
  have he0 : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have heR : (e : ℝ) ≤ D + (h : ℝ) := by exact_mod_cast he'
  have hfit' : i + (D / h + 1) + 1 + R ^ j ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ hh
    rw [mul_add, mul_add, mul_add, mul_one]
    change h * i + e + h + h * R ^ j ≤ h * b
    have H : ((h * i : ℕ) : ℝ) + e + h + ((h * R ^ j : ℕ) : ℝ) ≤ ((h * b : ℕ) : ℝ) := by
      change ((h * R ^ j : ℕ) : ℝ) ≤ t at hm
      linarith
    exact_mod_cast H
  obtain ⟨hs, hlo, hhi⟩ := inspection_margin hμ hδ (Nat.cast_nonneg C₁) (Nat.cast_nonneg h)
    hn1 ht hht' hD (Nat.cast_le.mpr he.le) heR hm hslack
  let r := Real.sqrt e * F.dstar * Real.log n
  have hr : 0 < r := by
    have hn2 : 0 < Real.log n := by linarith
    unfold r
    positivity
  have hhi' := mul_le_mul_of_nonneg_right hhi hq'.le
  rw [mul_assoc (D : ℝ), heq, ← Nat.cast_mul] at hhi'
  rw [← Nat.cast_mul] at hlo
  refine le_trans (F.trial_window_le hF hε hε0 hc hh hKh hKd (R := R) (C₁ := C₁) le_rfl
    hC₁ (le_max_right _ _) hM.le hL₀ (Nat.succ_pos L) hC0.le hC w (F.triAt_spec hb)
    hlt (D := D) rfl hui hfit' (e := e) rfl hr hlo hhi' hjκ) ?_
  rw [Real.rpow_def_of_pos hn', mul_neg, mul_comm (Real.log _) a]
  rw [one_mul] at hlog
  exact inspection_loss hC0.le hd hn1 hna hlog (ht.trans hs) (hm.trans hs) hja

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
