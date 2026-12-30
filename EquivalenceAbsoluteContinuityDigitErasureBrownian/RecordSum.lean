/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RecordBand
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RecordChain

/-!
# Summing the costs of record minima
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- The orbit has a record of height z by time T, with ties allowed. -/
def recordEvent (T z : ℕ) : Set ℕ :=
  {x | ∃ t ≤ T, F.T^[t] x = z ∧ ∀ i < t, z ≤ F.T^[i] x}

/-- Union bound for record times and their cumulative exponents. -/
theorem record_event_prob (hF : F.Admissible) {C X : ℝ} (hC : 0 ≤ C)
    (hCb : ∀ x : ℕ, 0 < x → |F.logIncrementError x| ≤ C / x)
    (hX : 2 ≤ X) {z : ℕ} (hz : 0 < (z : ℝ)) (hzX : (z : ℝ) ≤ 2 * X) (T : ℕ) :
    (shell X).real (F.recordEvent T z) ≤
      (1 + F.dstar : ℝ) * (4 + 8*C) * (1 + T : ℝ)^3 / z := by
  let E (t s : ℕ) := {x | F.T^[t] x = z ∧ (∀ i < t, z ≤ F.T^[i] x) ∧
    F.wordSum (F.itinerary t x) = s}
  let I := range (T * F.dstar + 1)
  have hsub : F.recordEvent T z ⊆ ⋃ t ∈ range (T+1), ⋃ s ∈ I, E t s := by
    rintro x ⟨t,ht,he,hm⟩
    refine Set.mem_iUnion₂.mpr ⟨t,mem_range.mpr (by omega),
      Set.mem_iUnion₂.mpr ⟨F.wordSum (F.itinerary t x),?_,he,hm,rfl⟩⟩
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    refine le_trans (b := ∑ _ : Fin t, F.dstar) (sum_le_sum fun i _ =>
      le_sup (f := F.d) (mem_univ (F.itinerary t x i))) ?_
    simpa using Nat.mul_le_mul_right F.dstar ht
  have := isProbabilityMeasure_shell (by linarith : 1 ≤ X)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have h1 : ∀ t ∈ range (T+1), (shell X).real (⋃ s ∈ I, E t s) ≤
      ∑ _s ∈ I, (4 + 8 * T * C) / z := by
    intro t ht
    have hle : (t : ℝ) ≤ T := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp ht)
    refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun s _ =>
      (F.record_band_prob hF hC hCb hX hz hzX t s).trans ?_)
    gcongr
  refine (sum_le_sum h1).trans ?_
  simp only [I, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hz]
  calc
    _ ≤ (↑T + 1 : ℝ) * (((1 + F.dstar : ℝ)*(1 + T : ℝ)) *
        ((4+8*C)*(1 + T : ℝ))) := by gcongr <;> nlinarith
    _ = _ := by ring

/-- Records in a specified interval, with the upper cutoff from the source shell. -/
def badRecordIn (a b X : ℝ) (T : ℕ) (y w : ℝ) : Set ℕ :=
  {x | ∃ z : ℕ, y ≤ z ∧ (z : ℝ) < w ∧ (z : ℝ) ≤ 2*X ∧
    z ∈ F.badRecords a b ∧ x ∈ F.recordEvent T z}

/-- Sum the source probabilities over bad integers in a single dyadic shell. -/
theorem record_shell_prob (hF : F.Admissible) {C X Z a b d : ℝ} (hC : 0 ≤ C)
    (hCb : ∀ x : ℕ, 0 < x → |F.logIncrementError x| ≤ C / x)
    (hX : 2 ≤ X) (hZ : 2 ≤ Z) (T : ℕ)
    (hr : (shell Z).real (F.badRecords a b) ≤ 3 * Z ^ (-d)) :
    (shell X).real (F.badRecordIn a b X T Z (2*Z)) ≤
      6 * (1 + F.dstar : ℝ) * (4 + 8*C) * (1 + T : ℝ)^3 * Z ^ (-d) := by
  classical
  let S := (Ico ⌈Z⌉₊ ⌈2*Z⌉₊).filter (· ∈ F.badRecords a b)
  let K := (1 + F.dstar : ℝ) * (4 + 8*C) * (1 + T : ℝ)^3
  have hZ0 : 0 < Z := by linarith
  have hc : (S.card : ℝ) ≤ 3 * Z ^ (-d) * (2*Z) := by
    rw [shell_real_eq] at hr
    exact ((div_le_iff₀ (lt_of_lt_of_le (by linarith) (shell_card_bounds hZ).1)).mp hr).trans
      (mul_le_mul_of_nonneg_left (shell_card_bounds hZ).2 (by positivity))
  let W := S.filter fun z : ℕ => (z : ℝ) ≤ 2*X
  have hsub : F.badRecordIn a b X T Z (2*Z) ⊆ ⋃ z ∈ W, F.recordEvent T z := by
    rintro x ⟨z,hz,h2,hx,hrz,he⟩
    refine Set.mem_iUnion₂.mpr ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hrz⟩,hx⟩,he⟩
    exact mem_Ico.mpr ⟨Nat.ceil_le.mpr hz,Nat.lt_ceil.mpr h2⟩
  have h1 : ∀ z ∈ W, (shell X).real (F.recordEvent T z) ≤ K / Z := by
    intro z hz
    have hz' := (mem_filter.mp hz).1
    have hz0 : Z ≤ z := (Nat.le_ceil Z).trans
      (Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp hz').1).1)
    exact (F.record_event_prob hF hC hCb hX (hZ0.trans_le hz0) (mem_filter.mp hz).2 T).trans
      (div_le_div_of_nonneg_left (by positivity) hZ0 hz0)
  have := isProbabilityMeasure_shell (by linarith : 1 ≤ X)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum h1).trans ?_))
  rw [sum_const, nsmul_eq_mul]
  have hw : (W.card : ℝ) ≤ S.card := Nat.cast_le.mpr (card_filter_le _ _)
  refine (mul_le_mul_of_nonneg_right (hw.trans hc) (by unfold K; positivity : 0 ≤ K / Z)).trans ?_
  unfold K
  field_simp
  exact le_of_eq (by ring)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
