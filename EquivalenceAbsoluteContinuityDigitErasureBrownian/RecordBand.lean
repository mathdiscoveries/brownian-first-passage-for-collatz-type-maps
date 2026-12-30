/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RecordChain

/-!
# Counting the starts of a fixed record type in a real shell
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Shell size bounds for real source parameters. -/
theorem shell_card_bounds {X : ℝ} (hX : 2 ≤ X) :
    X / 2 ≤ ((Ico ⌈X⌉₊ ⌈2*X⌉₊).card : ℝ) ∧ ((Ico ⌈X⌉₊ ⌈2*X⌉₊).card : ℝ) ≤ 2 * X := by
  have h1 := Nat.le_ceil X
  have h2 := Nat.le_ceil (2*X)
  have h3 := Nat.ceil_lt_add_one (by linarith : 0 ≤ X)
  have h4 := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*X)
  have h5 : ⌈X⌉₊ ≤ ⌈2*X⌉₊ := Nat.ceil_mono (by linarith)
  rw [Nat.card_Ico, Nat.cast_sub h5]
  constructor <;> linarith

/-- Bound the number of integer inputs by comparing the extreme logarithms. -/
theorem log_interval_card {X R : ℝ} (hX : 0 < X) (hR : 0 ≤ R) (S : Finset ℕ)
    (hs : ∀ i ∈ S, X ≤ i ∧ (i : ℝ) < 2 * X)
    (hlog : ∀ i ∈ S, ∀ j ∈ S, Real.log j - Real.log i ≤ R) :
    (S.card : ℝ) ≤ 1 + 2 * X * R := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp only [card_empty, Nat.cast_zero]; positivity
  let i := S.min' h
  let j := S.max' h
  have hi : i ∈ S := min'_mem _ _
  have hj : j ∈ S := max'_mem _ _
  have hi0 := hX.trans_le (hs _ hi).1
  have hj0 := hX.trans_le (hs _ hj).1
  have hij : i ≤ j := min'_le _ _ hj
  have hsub : S ⊆ Icc i j := fun x hx => mem_Icc.mpr ⟨min'_le _ _ hx, le_max' _ _ hx⟩
  have hc : (S.card : ℝ) ≤ (j : ℝ) + 1 - i := by
    have hb := card_le_card hsub
    rw [Nat.card_Icc] at hb
    have he : (S.card : ℝ) ≤ ↑(j + 1 - i : ℕ) := by exact_mod_cast hb
    rw [Nat.cast_sub (by omega : i ≤ j+1)] at he
    push_cast at he
    exact he
  have hl := Real.log_le_sub_one_of_pos (div_pos hi0 hj0)
  rw [Real.log_div hi0.ne' hj0.ne'] at hl
  have he : (1 - R) ≤ i / (j : ℝ) := by linarith [hlog i hi j hj]
  linarith [(le_div_iff₀ hj0).mp he, mul_le_mul_of_nonneg_right (hs j hj).2.le hR]

/-- The record time and cumulative exponent specify the center of a short log interval. -/
theorem record_band_prob (hF : F.Admissible) {C X : ℝ} (hC : 0 ≤ C)
    (hCb : ∀ x : ℕ, 0 < x → |F.logIncrementError x| ≤ C / x)
    (hX : 2 ≤ X) {z : ℕ} (hz : 0 < (z : ℝ)) (hzX : (z : ℝ) ≤ 2 * X) (t s : ℕ) :
    (shell X).real {x | F.T^[t] x = z ∧ (∀ i < t, z ≤ F.T^[i] x) ∧
      F.wordSum (F.itinerary t x) = s} ≤ (4 + 8 * t * C) / z := by
  classical
  let E := {x | F.T^[t] x = z ∧ (∀ i < t, z ≤ F.T^[i] x) ∧ F.wordSum (F.itinerary t x) = s}
  change (shell X).real E ≤ _
  rw [shell_real_eq]
  let S := (Ico ⌈X⌉₊ ⌈2*X⌉₊).filter (· ∈ E)
  have hs (i : ℕ) (hi : i ∈ S) : X ≤ i ∧ (i : ℝ) < 2 * X :=
    (show i ∈ {x : ℕ | X ≤ x ∧ (x : ℝ) < 2*X} by
      rw [shellSet_eq_Ico]; exact (mem_filter.mp hi).1)
  have he (i : ℕ) (hi : i ∈ S) :
      |Real.log z - Real.log i + t * Real.log F.p - s * Real.log F.q| ≤ t * (C / z) := by
    obtain ⟨hit,hm,hw⟩ := (mem_filter.mp hi).2
    have hi0 : 0 < (i : ℝ) := lt_of_lt_of_le (by linarith) (hs i hi).1
    have hb := F.log_band hF hC hz hCb (by exact_mod_cast hi0 : 0 < i) t
      (fun l hl => by exact_mod_cast hm l hl)
    rw [hit,hw] at hb
    exact hb
  have hc := log_interval_card (by linarith : 0 < X)
    (by positivity : 0 ≤ 2 * t * (C / z)) S hs (fun i hi j hj => by
      linarith [(abs_le.mp (he i hi)).2, (abs_le.mp (he j hj)).1])
  have hl := (shell_card_bounds hX).1
  rw [div_le_iff₀ (lt_of_lt_of_le (by linarith) hl)]
  refine hc.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity)))
  field_simp
  linarith

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
