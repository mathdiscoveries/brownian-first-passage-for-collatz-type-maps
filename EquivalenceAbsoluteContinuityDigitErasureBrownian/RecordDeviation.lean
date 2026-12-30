/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ClockConverse
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.LocalBound

/-!
# Exceptional descent records and the itinerary exponent
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Track the two integer parameters in the approximation used for record counting. -/
theorem log_band (hF : F.Admissible) {C y : ℝ} (hC : 0 ≤ C) (hy : 0 < y)
    (hCb : ∀ x : ℕ, 0 < x → |F.logIncrementError x| ≤ C / x) {x : ℕ} (hx : 0 < x)
    (n : ℕ) (h : ∀ i < n, y ≤ ((F.T^[i] x : ℕ) : ℝ)) :
    |Real.log (F.T^[n] x) - Real.log x + n * Real.log F.p -
        (F.wordSum (F.itinerary n x) : ℝ) * Real.log F.q| ≤ n * (C / y) := by
  unfold wordSum itinerary
  rw [Fin.sum_univ_eq_sum_range (fun i => F.d (F.res (F.T^[i] x))) n]
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih fun i hi => h i (by omega)
    have hn := h n (by omega)
    have he := (hCb _ (F.iterate_T_pos hF hx n)).trans (div_le_div_of_nonneg_left hC hy hn)
    unfold logIncrementError at he
    rw [Function.iterate_succ_apply', Finset.sum_range_succ]
    push_cast at hi ⊢
    rw [abs_le] at hi he ⊢
    constructor <;> linarith

/-- A record is exceptional when the next required descent takes too long. -/
def badRecords (a b : ℝ) : Set ℕ :=
  {x | ∀ i : ℕ, (i : ℝ) ≤ a * Real.log x → (x : ℝ) ^ (1 - b) < ((F.T^[i] x : ℕ) : ℝ)}

/-- Compare the exponent sum at a common deterministic horizon to its i.i.d. counterpart. -/
theorem shell_sum_upper (hF : F.Admissible) {X : ℝ} (hX : 2 ≤ X) (n : ℕ)
    {r : ℝ} (hr : 0 ≤ r) :
    (shell X).real {x | F.mu * n + r ≤ (F.wordSum (F.itinerary n x) : ℝ)} ≤
      Real.exp (-2 * r ^ 2 / (n * (F.dstar : ℝ) ^ 2)) + 2 * (F.p : ℝ) ^ n / X := by
  let s := {w : Fin n → Fin F.p | F.mu * n + r ≤ (F.wordSum w : ℝ)}
  have hp := isProbabilityMeasure_shell (by linarith : 1 ≤ X)
  have hm : Measurable (F.itinerary n) := measurable_from_nat
  have hp' : IsProbabilityMeasure ((shell X).map (F.itinerary n)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hp
  have hu : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n → Fin F.p))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have ht := (le_tvSup ((shell X).map (F.itinerary n)) (uniformOn Set.univ)
    (MeasurableSet.of_discrete (s := s))).trans (F.tvSup_shell_itinerary hF n hX)
  rw [map_measureReal_apply hm MeasurableSet.of_discrete, ← F.letters_map_restrict n,
    map_measureReal_apply (F.measurable_restrict n) MeasurableSet.of_discrete] at ht
  have he : (fun (J : ℕ → Fin F.p) (i : Fin n) => J i) ⁻¹' s =
      {J | F.mu * n + r ≤ (F.expSum n J : ℝ)} := by
    ext J
    simp only [s, Set.mem_preimage, Set.mem_ofPred_eq, wordSum, expSum,
      Fin.sum_univ_eq_sum_range (fun i => F.d (J i)) n]
  rw [he] at ht
  exact (sub_le_iff_le_add'.mp (abs_le.mp ht).2).trans
    (add_le_add_left (F.letters_expSum_gt_le n hr) _)

/-- The absence of descent forces an upper deviation of the exponent sum. -/
theorem bad_record_deviation (hF : F.Admissible)
    {C a b X : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 < b) (hb' : b < 1)
    (hCb : ∀ x : ℕ, 0 < x → |F.logIncrementError x| ≤ C / x)
    (hX : 1 < X) {x n : ℕ} (hx : x ∈ F.badRecords a b)
    (hxX : X ≤ x) (hxX' : (x : ℝ) < 2 * X) (hn : (n : ℝ) ≤ a * Real.log X)
    (hcost : C / X ^ (1-b) ≤ F.v / 4) (hdrop : b * Real.log (2 * X) ≤ n * F.v / 2) :
    F.mu * n + (F.v / (4 * Real.log F.q)) * n ≤ (F.wordSum (F.itinerary n x) : ℝ) := by
  have hx0 := (zero_lt_one.trans hX).trans_le hxX
  have hx1 : 0 < x := by exact_mod_cast hx0
  have hX0 := zero_lt_one.trans hX
  have hall (i : ℕ) (hi : i ≤ n) := hx i ((Nat.cast_le.mpr hi).trans
    (hn.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hX0 hxX) ha.le)))
  have hl := Real.log_lt_log (Real.rpow_pos_of_pos hx0 _) (hall n le_rfl)
  rw [Real.log_rpow hx0] at hl
  have hband := F.log_band hF hC (Real.rpow_pos_of_pos hX0 (1-b)) hCb hx1 n
    (fun i hi => (Real.rpow_le_rpow hX0.le hxX (sub_nonneg.mpr hb'.le)).trans
      (hall i hi.le).le)
  have hcost' := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) n)
  have hdrop' := (mul_le_mul_of_nonneg_left (Real.log_le_log hx0 hxX'.le) hb.le).trans hdrop
  have hq := F.log_q_pos hF
  rw [← le_sub_iff_add_le', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  unfold Table.v at *
  linarith [(abs_le.mp hband).2]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
