/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WordSeparated

/-!
# Concentration for the vector of overlapping word counts and exponents
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

theorem euclidean_le_oneNorm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ ∑ o, |x o| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _),
    EuclideanSpace.real_norm_sq_eq, sq (∑ o, |x o|), sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => |x j|)
    (fun _ _ => abs_nonneg _) hi) (abs_nonneg _)

/-- Euclidean deviation estimate of Lemma 2(a), uniform over the starting index. -/
theorem Yvec_sum_tail {k : ℕ} (hk : 1 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (z : ℤ) (n : ℕ) (r : ℝ), 0 ≤ r →
      F.lettersZ.real {I | r ≤ ‖WithLp.toLp 2
        (fun o => ∑ i ∈ range n, F.Yvec k (z + i) I o)‖} ≤
      C * Real.exp (-c * r ^ 2 / n) := by
  let A := (univ : Finset (Option (Fin k → Fin F.p)))
  let m := (A.card : ℝ)
  have hm : 0 < m := by unfold m; exact_mod_cast card_pos.mpr (show A.Nonempty from univ_nonempty)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨2 / (m * k * ((F.dstar : ℝ) + 1))^2, m * k * 2, by positivity,
    by positivity, ?_⟩
  intro z n r hr
  let E (o : Option (Fin k → Fin F.p)) :=
    {I | r / m ≤ |∑ i ∈ range n, F.Yvec k (z + i) I o|}
  have hs : {I | r ≤ ‖WithLp.toLp 2
        (fun o => ∑ i ∈ range n, F.Yvec k (z + i) I o)‖} ⊆ ⋃ o ∈ A, E o := by
    intro I hI
    have h : r ≤ ∑ o ∈ A, |∑ i ∈ range n, F.Yvec k (z + i) I o| :=
      le_trans hI (euclidean_le_oneNorm _)
    obtain ⟨i, hi, he⟩ := exists_large_term A univ_nonempty _ _ h
    exact Set.mem_iUnion₂.mpr ⟨i, hi, he⟩
  refine (measureReal_mono (μ := F.lettersZ) hs (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum
      (fun o (_ : o ∈ A) => F.Yvec_sum_coordinate_tail hk z n o (r := r / m)
        (by positivity))).trans ?_))
  rw [sum_const, nsmul_eq_mul]
  change m * _ ≤ _
  apply le_of_eq
  rw [← mul_assoc, ← mul_assoc]
  congr 2
  simp only [div_eq_mul_inv, mul_inv_rev, mul_pow, inv_pow]
  ring

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
