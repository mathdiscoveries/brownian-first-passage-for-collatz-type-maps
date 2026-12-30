/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TrialLoss

/-!
# Amplification of the inspection estimate
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Iterate the window inequality. For each increase of the requested number of
starts, the inner induction raises the order of decay one window at a time. -/
theorem repeat_windows (P : ℝ → ℝ → ℕ → ℤ → ℝ) (Q : ℤ → Prop)
    {μ h a κ B : ℝ} (hμ : 0 < μ) (hh : 0 < h) (ha : 0 < a) (hB : 0 ≤ B)
    (hzero : ∀ x n c, P x 0 n c ≤ 0)
    (hone : ∀ x T n c, P x T n c ≤ 1)
    (hmono : ∀ x y T n c, x ≤ y → P y T n c ≤ P x T n c)
    (hstep : ∀ x : ℝ, 0 < x → μ * (h * x) < 1 → ∃ y : ℝ, x < y ∧ μ * (h * y) < 1 ∧
      ∀ A : ℝ, 0 < A → ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ n : ℕ in atTop, ∀ c : ℤ, Q c →
        ∀ T : ℝ, P y (T + κ) n c ≤ P x T n c + B * (n : ℝ) ^ (-a) * P x (T + κ) n c +
          W * (n : ℝ) ^ (-A)) (j l : ℕ) :
    ∃ x C : ℝ, 0 < x ∧ μ * (h * x) < 1 ∧ 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ c : ℤ, Q c → P x (j * κ) n c ≤ C * (n : ℝ) ^ (-(l * a)) := by
  obtain ⟨z, hz, hz'⟩ : ∃ z : ℝ, 0 < z ∧ μ * (h * z) < 1 := by
    refine ⟨1 / (2 * μ * h), by positivity, ?_⟩
    field_simp
    linarith
  induction j generalizing l with
  | zero =>
    refine ⟨z, 0, hz, hz', le_rfl, Eventually.of_forall fun n c _ => ?_⟩
    simpa using hzero z n c
  | succ j ih =>
    induction l with
    | zero =>
      refine ⟨z, 1, hz, hz', zero_le_one, Eventually.of_forall fun n c _ => ?_⟩
      simpa using hone z ((↑(j + 1 : ℕ) : ℝ) * κ) n c
    | succ l il =>
      obtain ⟨u, C, hu, hu', hC, h₁⟩ := ih (l + 1)
      obtain ⟨v, D, hv, hv', hD, h₂⟩ := il
      let x := max u v
      have hx : 0 < x := hu.trans_le (le_max_left _ _)
      have hx' : μ * (h * x) < 1 := by
        rcases max_choice u v with h|h <;> unfold x <;> rw [h] <;> assumption
      obtain ⟨y, hy, hy', hs⟩ := hstep x hx hx'
      obtain ⟨W, hW, h₃⟩ := hs ((↑(l + 1 : ℕ) : ℝ) * a) (by positivity)
      refine ⟨y, C + B * D + W, hx.trans hy, hy', by positivity, ?_⟩
      filter_upwards [h₁, h₂, h₃, eventually_gt_atTop 0] with n hn₁ hn₂ hn₃ hn
      intro c hc
      have hn' : (0 : ℝ) < n := by positivity
      have H := hn₂ c hc
      rw [Nat.cast_succ, add_mul, one_mul] at H ⊢
      refine (hn₃ c hc (j * κ)).trans ?_
      refine le_trans (add_le_add (add_le_add
        ((hmono u x _ _ _ (le_max_left _ _)).trans (hn₁ c hc))
        (mul_le_mul_of_nonneg_left ((hmono v x _ _ _ (le_max_right _ _)).trans H)
          (by positivity : 0 ≤ B * (n : ℝ) ^ (-a)))) le_rfl) ?_
      have he : (n : ℝ) ^ (-(↑(l + 1 : ℕ) * a)) =
          (n : ℝ) ^ (-a) * (n : ℝ) ^ (-(l * a)) := by
        rw [← Real.rpow_add hn', Nat.cast_succ]
        congr 1
        ring
      rw [he]
      exact le_of_eq (by ring)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
