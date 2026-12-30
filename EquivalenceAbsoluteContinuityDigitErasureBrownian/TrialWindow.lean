/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.GoodStarts

/-!
# A uniform estimate for an inspection after a fixed prefix
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped Classical in
/-- Use the local estimate for fresh letters to test a full window following a given start.
The two margin inequalities place the new sum inside the old triangle's top section. -/
theorem trial_window_le (hF : F.Admissible) {ε : ℝ} {K lam : ℕ} {c : ℤ}
    (hε : 2 * ε * (F.p : ℝ) ^ K * (F.q : ℝ) ^ K < 1) (hε0 : 0 < ε)
    (hc : ¬ (F.q : ℤ) ∣ c)
    {h : ℕ} (hh : 0 < h) (hKh : h ≤ K) (hKd : h * F.dstar ≤ K)
    {R C₁ M L₀ Jn : ℕ} (hR : 16 * (2 * C₁ + 1) ≤ R)
    (hC₁ : (F.p : ℝ) ^ 2 ≤ (F.q : ℝ) ^ C₁) (hC₁d : F.dstar ≤ C₁)
    (hM : (F.q : ℝ) ^ (R + 2 * C₁) ≤ (F.p : ℝ) ^ M)
    (hL₀ : M + 2 ≤ R ^ L₀) (hL₀1 : 1 ≤ L₀)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ n s : ℕ, 1 ≤ n → F.letters.real {J | F.expSum n J = s} ≤ C / Real.sqrt n)
    {a i b D : ℕ} (w : ℕ → Fin F.p) {N : ℤ}
    (hbad : F.BadN ε lam c (F.expSum (h * i) w) (h * i + h) N)
    (hlt : F.expSum (h * i) w < lam)
    (hD : D = F.topH N - (h * i + h))
    (hai : a ≤ i) (hb : i + (D / h + 1) + 1 + R ^ Jn ≤ b)
    {e : ℕ} (he : e = h * (D / h + 1))
    {r : ℝ} (hr : 0 < r)
    (hlo : (C₁ * (h * R ^ Jn) : ℕ) ≤ F.mu * e - r)
    (hhi : (F.mu * e + r + (C₁ * (h * R ^ Jn) : ℕ)) * Real.log F.q ≤ D * Real.log F.p)
    {g : ℝ} (hg : 2 * ((L₀ + 1 : ℝ) * g + L₀) ≤ Jn) :
    F.letters.real {J | (((Ico a b).filter (F.GoodAt ε lam c h
      (catTrial (h * i) w J))).card : ℝ) < g} ≤
      2 * Real.exp (-2 * r ^ 2 / (e * (F.dstar : ℝ) ^ 2)) +
        C / Real.sqrt e * ((2 * r + 3 + 2 * (h * R ^ Jn : ℕ)) * (1 / 2) ^ Jn) := by
  have he' : 1 ≤ e := by rw [he]; exact Nat.mul_pos hh (Nat.succ_pos _)
  refine le_trans (measureReal_mono ?_) (F.trial_fail_le (lam := lam) hF (c := c) (Jn := Jn)
    hε hε0 hh hR hM (F.topH N) (F.expSum (h * i) w) e he' hr hC0 hC)
  intro J hJ
  rintro ⟨hl, hu, hout⟩
  let X := catTrial (h * i) w J
  let m := i + (D / h + 1)
  have hm : h * m = h * i + e := by rw [he, ← mul_add]
  have hx : F.expSum (h * i) X = F.expSum (h * i) w :=
    F.expSum_congr (n := h * i) (fun _ hj => catWord_eq_of_lt w J hj) _ le_rfl
  have hx' : F.expSum (h * i) w + F.expSum e J = F.expSum (h * m) X := by
    rw [hm]; exact (F.expSum_catWord _ _ w J).symm
  have hlow : C₁ * (h * R ^ Jn) ≤ F.expSum e J := by exact_mod_cast (hlo.trans hl.le)
  have hhigh : (F.q : ℝ) ^ (F.expSum e J + C₁ * (h * R ^ Jn)) ≤ (F.p : ℝ) ^ D := by
    have hq := F.log_q_pos hF
    have hp := F.p_pos_real
    have hq' : (0 : ℝ) < F.q := by have := hF.two_le_q; positivity
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow, Nat.cast_add]
    exact le_trans (mul_le_mul_of_nonneg_right (add_le_add_left hu.le _) hq.le) hhi
  have ht := F.trial_count (lam := lam) (Jn := Jn) hF hε hc hh hKh hKd (by omega : 2 ≤ R)
    hC₁ hC₁d hL₀ hL₀1 X (m₀ := i) (N := N) (by rw [hx]; exact hbad)
    (by rw [hx]; exact hlt) rfl hD (m₁ := m) rfl hx'
    (by rw [hx]; omega) (by rw [hx, add_assoc, Nat.add_sub_cancel_left]; exact hhigh) hout
  have hsub : ((Ico (m + 1) (m + 1 + R ^ Jn)).filter (F.GoodAt ε lam c h X)).card ≤
      ((Ico a b).filter (F.GoodAt ε lam c h X)).card := by
    apply card_le_card
    exact filter_subset_filter _ (Ico_subset_Ico (show a ≤ m + 1 from hai.trans ((Nat.le_add_right _ _).trans (Nat.le_succ _))) hb)
  change (((Ico a b).filter (F.GoodAt ε lam c h X)).card : ℝ) < g at hJ
  have hlt' := lt_of_le_of_lt (Nat.cast_le (α := ℝ) |>.mpr hsub) hJ
  have ht' := Nat.cast_le (α := ℝ) |>.mpr ht
  push_cast at ht'
  exact (not_lt.mpr (hg.trans ht')) (by gcongr)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
