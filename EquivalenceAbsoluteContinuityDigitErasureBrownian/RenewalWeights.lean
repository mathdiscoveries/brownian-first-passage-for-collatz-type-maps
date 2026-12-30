/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PrefixTotal
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.CommonComparison

/-!
# Common entrance weights from the scalar renewal estimate
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Unmarked version of (5.4). This is a finite sum over independent
letters, for each fixed prefix and each shift in the landing band. -/
def ShellRenewal : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ Δ : ℝ in atTop,
    ∀ m : ℕ, Δ^((1:ℝ)/10)/2 ≤ (m:ℝ) → (m : ℝ) ≤ 2 * Δ^((3:ℝ)/10) →
    ∀ r : ℝ, 0 ≤ r → r ≤ Real.log (2 * F.p) →
    ∀ J : ℕ → Fin F.p,
    |(∑ n ∈ F.timeBand Δ, F.shellSlice Δ r ⌈2 * (m:ℝ)/F.mu⌉₊ n J) - 1/F.v| ≤ C * Δ^(-c)

/-- The mass assigned by the common entrance weights of Lemma 15 to
an event of heights. The cemetery contributes zero. -/
noncomputable def entranceWeight (δ Y : ℝ) (m : ℕ) (A : Set Height) : ℝ :=
  let b := ⌈2 * (m:ℝ)/F.mu⌉₊
  ∑ w : Fin b → Fin F.p, ∑ y ∈ F.heightBand Y A,
    F.prefixWeight Y m ⌊δ * m⌋₊ b y (F.extendWord w) * (1/F.v)

theorem height_shift {Y : ℝ} (hY : 0 < Y) {A : Set Height} {y : ℕ}
    (hy : y ∈ F.heightBand Y A) :
    0 ≤ Real.log (Y/y) ∧ Real.log (Y/y) ≤ Real.log (2 * F.p) := by
  have hp := F.p_pos_real
  obtain ⟨h₁,h₂,_⟩ := F.mem_heightBand.mp hy
  have h : (0:ℝ) < y := lt_of_lt_of_le (by positivity) h₁
  refine ⟨Real.log_nonneg ((one_le_div h).mpr h₂),Real.log_le_log (by positivity) ?_⟩
  rw [div_le_iff₀ h,mul_comm]
  exact (div_le_iff₀ (by positivity)).mp h₁

/-- Sum the uniform slice error using the periodic majorant. -/
theorem marginal_weight_error (hq : 0 < F.q) (δ R Δ : ℝ) (m : ℕ)
    (ha : ⌊δ*m⌋₊ ≤ ⌈2 * (m:ℝ)/F.mu⌉₊)
    (hb : ∀ n ∈ F.timeBand Δ, ⌈2 * (m:ℝ)/F.mu⌉₊ ≤ n)
    (hm : (F.q : ℝ)^m ≤ Real.exp (R-Δ)) {E : ℝ} (he : 0 ≤ E)
    (hs : ∀ r : ℝ, 0 ≤ r → r ≤ Real.log (2 * F.p) → ∀ J : ℕ → Fin F.p,
      |(∑ n ∈ F.timeBand Δ, F.shellSlice Δ r ⌈2 * (m:ℝ)/F.mu⌉₊ n J) - 1/F.v| ≤ E)
    (A : Set Height) :
    |F.terminalMarginal δ R Δ m A - F.entranceWeight δ (Real.exp (R-Δ)) m A| ≤
      4 * F.p * E := by
  let Y := Real.exp (R-Δ)
  let b := ⌈2 * (m:ℝ)/F.mu⌉₊
  let a := ⌊δ*m⌋₊
  let W := fun (w : Fin b → Fin F.p) y => F.prefixWeight Y m a b y (F.extendWord w)
  let T := fun (w : Fin b → Fin F.p) y n =>
    F.shellSlice Δ (Real.log (Y/(y:ℕ))) b n (F.extendWord w)
  have hsum : F.terminalMarginal δ R Δ m A =
      ∑ w : Fin b → Fin F.p, ∑ y ∈ F.heightBand Y A, W w y * ∑ n ∈ F.timeBand Δ, T w y n := by
    have hl : Real.log (Real.exp R / Y) = Δ := by
      unfold Y
      rw [← Real.exp_sub,Real.log_exp]
      ring
    calc
      _ = ∑ n ∈ F.timeBand Δ, ∑ w : Fin b → Fin F.p, ∑ y ∈ F.heightBand Y A,
          W w y * T w y n := by
        unfold terminalMarginal
        dsimp only
        refine sum_congr rfl fun n hn => ?_
        rw [F.bandForm_split _ _ _ _ ha (hb n hn),show Real.log (Real.exp R / Real.exp (R-Δ)) = Δ from hl]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun w _ => ?_
        rw [sum_comm]
        simp only [mul_sum]
  rw [hsum]
  change |(∑ w, ∑ y ∈ F.heightBand Y A, W w y * ∑ n ∈ F.timeBand Δ, T w y n) -
      ∑ w, ∑ y ∈ F.heightBand Y A, W w y * (1/F.v)| ≤ _
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (F.prefix_total hq (Real.exp_pos _) hm a b A) he))
  rw [sum_mul]
  refine sum_le_sum fun w _ => ?_
  rw [← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y hy => ?_)
  have hW : 0 ≤ W w y := F.prefixWeight_nonneg ..
  rw [← mul_sub,abs_mul,abs_of_nonneg hW]
  have h := F.height_shift (Real.exp_pos _) hy
  exact mul_le_mul_of_nonneg_left (hs _ h.1 h.2 _) hW
end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
