/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Numerator

/-!
# Polynomial losses in the middle range of Lemma 7
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Round the block length down. One spare factor of p pays for the rounding. -/
theorem split_scale (hF : F.Admissible) (ℓ : ℕ) :
    ∃ b : ℕ, (b : ℝ) ≤ Real.log F.q / Real.log F.p * ℓ ∧
      (F.q : ℝ) ^ ℓ ≤ (F.p : ℝ) ^ b * F.p := by
  have hp := F.p_pos_real
  have hq : (0 : ℝ) < F.q := by have := hF.two_le_q; positivity
  have hp' : 0 < Real.log F.p := Real.log_pos (by exact_mod_cast F.hp)
  have hq' := F.log_q_pos hF
  let a := Real.log F.q / Real.log F.p * ℓ
  refine ⟨⌊a⌋₊, Nat.floor_le (by positivity), ?_⟩
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) hp.ne', Real.log_pow, Real.log_pow]
  have h := Nat.lt_floor_add_one a
  change Real.log F.q / Real.log F.p * ℓ < (⌊a⌋₊ : ℝ) + 1 at h
  rw [div_mul_eq_mul_div, div_lt_iff₀ hp'] at h
  linarith

open scoped Classical in
theorem marks_growth {D : ℝ} (hD : 0 < D) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ℓ n : ℕ, 1 ≤ ℓ → (n : ℝ) ≤ D * ℓ →
      ((univ.image fun w : Fin n → Fin F.p => F.marks k 0 n 1 (F.extendWord w)).card : ℝ) ≤
        M * (ℓ : ℝ) ^ ((1 : ℝ) + (F.p ^ k : ℕ)) := by
  refine ⟨(D * F.dstar + 1) * (D + 2) ^ (F.p ^ k) * (F.p : ℝ) ^ k * F.p ^ k,
    by positivity, fun ℓ n hℓ hn => ?_⟩
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hcast := Nat.cast_le (α := ℝ) |>.mpr (F.marks_card_bound k n)
  push_cast at hcast
  refine hcast.trans ?_
  rw [Real.rpow_add (by linarith : (0 : ℝ) < ℓ), Real.rpow_one, Real.rpow_natCast]
  calc
    _ ≤ ((D * F.dstar + 1) * ℓ) * ((D + 2) * ℓ) ^ (F.p ^ k) *
        (F.p : ℝ) ^ k * F.p ^ k := by
      gcongr
      · nlinarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) F.dstar)]
      · linarith
    _ = _ := by rw [mul_pow]; ring

/-- A polynomial majorant suffices for the square root in the Parseval estimate. -/
theorem fibre_growth {D R u : ℝ} (hD : 0 < D) (hR : 0 ≤ R) (hu : 0 ≤ u)
    (hF : F.Admissible) {ℓ b : ℕ} (hℓ : 1 ≤ ℓ) (hb : (b : ℝ) ≤ D * ℓ)
    (hq : (F.q : ℝ) ^ ℓ ≤ (F.p : ℝ) ^ b * F.p) :
    Real.sqrt ((F.q : ℝ) ^ ℓ *
      (2 * (⌊(b : ℝ) * ((F.p : ℝ) ^ b * (ℓ : ℝ) ^ u * R)⌋₊ : ℝ) / (F.q : ℝ) ^ ℓ + 1) /
      (F.p : ℝ) ^ b) ≤ (2 * D * R + F.p) * (ℓ : ℝ) ^ (1 + u) := by
  have hp := F.p_pos_real
  have hp1 : (1 : ℝ) ≤ F.p := by exact_mod_cast (show 1 ≤ F.p from le_trans (by decide : 1 ≤ 2) F.hp)
  have hq0 : (0 : ℝ) < F.q := by have := hF.two_le_q; positivity
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have ht := Real.one_le_rpow hl (show 0 ≤ 1 + u by linarith)
  have hx : (1 : ℝ) ≤ (2 * D * R + F.p) * (ℓ : ℝ) ^ (1 + u) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith) ht
  apply Real.sqrt_le_iff.mpr
  refine ⟨by linarith, le_trans ?_ (le_self_pow₀ hx (by decide : 2 ≠ 0))⟩
  rw [div_le_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ (by positivity), mul_one]
  refine (add_le_add (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
    hq).trans ?_
  have hb' := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ 2 * ((F.p : ℝ) ^ b * (ℓ : ℝ) ^ u * R) by positivity)
  have hq' := mul_le_mul_of_nonneg_left ht (show 0 ≤ (F.p : ℝ) ^ b * F.p by positivity)
  rw [Real.rpow_add (by linarith : (0 : ℝ) < ℓ), Real.rpow_one] at hq' ⊢
  linarith only [hb', hq']


/-- Reserve enough exponent for the second block after choosing the Fourier decay order. -/
theorem cut_margin {μ τ γ L b c : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (ht : τ * μ < 1)
    (hg : 0 < γ) (hl : 0 < L) (hb : μ * b ≤ (1 - 2 * γ) * L)
    (hn : (1 - (1 - τ * μ) * γ) * L / μ ≤ c) :
    b ≤ c ∧ ∀ s : ℝ, |s - μ * b| ≤ (1 - τ * μ) * γ * L →
      γ * L ≤ L - s ∧ τ * (L - s) ≤ c - b := by
  rw [div_le_iff₀ hμ] at hn
  have h1 := mul_pos (mul_pos (mul_pos hτ hμ) hg) hl
  have h2 := mul_pos hg hl
  constructor
  · apply le_of_mul_le_mul_left _ hμ
    linarith
  intro s hs
  obtain ⟨hlo, hhi⟩ := abs_le.mp hs
  constructor
  · linarith
  apply le_of_mul_le_mul_left _ hμ
  have h3 := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.le)
  have h4 := mul_le_mul_of_nonneg_left hlo (mul_pos hτ hμ).le
  have h5 := mul_le_mul_of_nonneg_right ht.le
    (show 0 ≤ (1 - τ * μ) * γ * L from mul_nonneg
      (mul_nonneg (sub_nonneg.mpr ht.le) hg.le) hl.le)
  linarith only [hn, h3, h4, h5]

/-- Collect the two mark factors and the cost of decoding the first block. -/
theorem split_growth {L A d u M B R : ℝ} (hl : 0 < L) :
    M * L ^ d * (M * L ^ d) *
      (B * L ^ (-(A + d + d + (1 + u))) * (R * L ^ (1 + u))) =
        M * M * B * R * L ^ (-A) := by
  calc
    _ = M * M * B * R *
      (L ^ d * L ^ d * L ^ (-(A + d + d + (1 + u))) * L ^ (1 + u)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hl, ← Real.rpow_add hl, ← Real.rpow_add hl]
      ring_nf

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
