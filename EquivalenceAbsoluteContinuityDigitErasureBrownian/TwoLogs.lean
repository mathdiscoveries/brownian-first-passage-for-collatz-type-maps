/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.LogForm
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Matveev.BakerWustholz

/-!
# Baker–Wüstholz for the two integer bases in Lemma 11
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- The input from linear forms in logarithms in Lemma 11.
The exponent can depend on the table, independently of the positive natural number `a` and integer `b`. -/
theorem log_form_bound (hF : F.Admissible) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : ℕ) (b : ℤ) (B : ℕ), 0 < a → 2 ≤ B → a ≤ B →
      b.natAbs ≤ B → (B : ℝ) ^ (-K) ≤ |(a : ℝ) * Real.log F.p - b * Real.log F.q| := by
  let φ : ℚ →+* ℂ := algebraMap ℚ ℂ
  let α : Fin 2 → ℚ := ![F.p, F.q]
  let L := BakerWustholz.C 2 (Module.finrank ℚ ℚ) *
    ∏ i, BakerWustholz.modifiedHeight φ (α i)
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨(|L|+1) * (1+1 / Real.log 2), by positivity, ?_⟩
  intro a b B ha hB haB hbB
  have hq := hF.two_le_q
  have hp := F.hp
  have hn : ∀ i, α i ≠ 0 := by
    intro i
    fin_cases i
    · simpa [α] using (show F.p ≠ 0 by omega)
    · simpa [α] using (show F.q ≠ 0 by omega)
  let w : Fin 2 → ℤ := ![a, -b]
  have hw : ∀ i, (w i).natAbs ≤ B := by
    intro i
    fin_cases i
    · simpa [w] using haB
    · simpa [w] using hbB
  let z := (a : ℝ) * Real.log F.p - b * Real.log F.q
  have hz : z ≠ 0 := F.log_form_ne hF ha b
  have eq : ∑ i, (w i : ℂ) * Complex.log (φ (α i)) = (z : ℂ) := by
    simp [Fin.sum_univ_two, w, α, φ, z, sub_eq_add_neg]
  have nz : ∑ i, (w i : ℂ) * Complex.log (φ (α i)) ≠ 0 := by
    rw [eq]; exact_mod_cast hz
  have h := Matveev.bakerWustholz (by decide : 0 < 2) φ α hn w hB hw nz
  rw [eq, Complex.norm_real, Real.norm_eq_abs, mul_right_comm] at h
  have h' : -(L * max (Real.log B) 1) ≤ Real.log |z| := by
    simpa [L] using h
  have ht : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have ht' := Real.log_le_log (by norm_num : (0:ℝ) < 2) ht
  have hb : 0 < Real.log B := h2.trans_le ht'
  have hm : max (Real.log B) 1 ≤ (1 + 1 / Real.log 2) * Real.log B := by
    have := (one_le_div h2).mpr ht'
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    exact max_le (by linarith) (by linarith)
  rw [Real.rpow_def_of_pos (by linarith : (0:ℝ) < B)]
  apply (Real.le_log_iff_exp_le (abs_pos.mpr hz)).mp
  refine le_trans ?_ h'
  rw [mul_neg, neg_le_neg_iff]
  rw [mul_comm (Real.log B), mul_assoc (|L| + 1)]
  exact mul_le_mul (by linarith [le_abs_self L]) hm (le_max_of_le_right zero_le_one)
    (by positivity)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
