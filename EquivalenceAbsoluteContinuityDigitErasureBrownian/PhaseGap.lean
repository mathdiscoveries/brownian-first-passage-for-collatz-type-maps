/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TwoLogs

/-!
# Separation from integers for the lattice phase of Lemma 11
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Uniformity in the second coefficient avoids a separate rounding convention
when applying Dirichlet approximation. -/
theorem log_form_uniform (hF : F.Admissible) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (a : ℕ) (b : ℤ), 0 < a →
      c * (a : ℝ) ^ (-K) ≤ |(a : ℝ) * Real.log F.p - b * Real.log F.q| := by
  obtain ⟨K,hK,h⟩ := F.log_form_bound hF
  have hq := F.log_q_pos hF
  obtain ⟨M,hM⟩ := exists_nat_ge (max 2 ((|Real.log F.p| + 1) / Real.log F.q))
  have h2 : 2 ≤ M := by exact_mod_cast (le_max_left _ _).trans hM
  have hM' : |Real.log F.p| + 1 ≤ M * Real.log F.q :=
    (div_le_iff₀ hq).mp ((le_max_right _ _).trans hM)
  have hm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  refine ⟨K,(M : ℝ) ^ (-K), hK, by positivity, ?_⟩
  intro a b ha
  have ha₁ : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hB : 2 ≤ M*a := h2.trans (Nat.le_mul_of_pos_right _ ha)
  rw [← Real.mul_rpow hm.le (by positivity), ← Nat.cast_mul]
  by_cases hb : b.natAbs ≤ M*a
  · exact h a b _ ha hB (Nat.le_mul_of_pos_left _ (by omega)) hb
  have hb' : (M : ℝ)*a < |(b:ℝ)| := by
    rw [← Nat.cast_mul, ← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast lt_of_not_ge hb
  refine (Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (show 1 ≤ M*a by omega)) (neg_nonpos.mpr hK.le)).trans ?_
  have hh := abs_sub_abs_le_abs_sub ((b:ℝ)*Real.log F.q) ((a:ℝ)*Real.log F.p)
  rw [abs_mul (b:ℝ), abs_mul (a:ℝ), abs_of_pos hq, abs_of_nonneg (Nat.cast_nonneg a : (0:ℝ) ≤ a), abs_sub_comm] at hh
  nlinarith [mul_lt_mul_of_pos_right hb' hq, mul_le_mul_of_nonneg_left hM' (Nat.cast_nonneg a : (0:ℝ) ≤ a)]

/-- The Diophantine estimate in Lemma 11, for any positive lattice spacing h. -/
theorem phase_separation (hF : F.Admissible) (d h : ℕ) (hh : 0 < h) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (t : ℕ) (j : ℤ), 0 < t →
      c * (t : ℝ) ^ (-K) ≤
        |(t : ℝ) * ((Real.log F.p - d * Real.log F.q) / (h * Real.log F.q)) - j| := by
  obtain ⟨K,c,hK,hc,H⟩ := F.log_form_uniform hF
  have hq := F.log_q_pos hF
  have hpos : 0 < (h:ℝ) * Real.log F.q := by positivity
  refine ⟨K,c / (h * Real.log F.q),hK, by positivity, ?_⟩
  intro t j ht
  have E := H t (t * (d:ℤ) + j * h) ht
  push_cast at E
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_sub' hpos.ne', abs_div, abs_of_pos hpos]
  apply div_le_div_of_nonneg_right _ hpos.le
  convert E using 2
  ring

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
