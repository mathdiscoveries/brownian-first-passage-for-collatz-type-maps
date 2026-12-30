/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ProjectedLaw
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ProjectedRate

/-!
# A quantitative characteristic function estimate with singular covariance allowed
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped Matrix

/-- Quantitative comparison with the Gaussian characteristic function.
The diagonal may vanish on any set of coordinates. -/
theorem projected_charFun {k : ℕ} (hk : 1 ≤ k) (D : Option (Fin k → Fin F.p) → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∀ x : EuclideanSpace ℝ (Option (Fin k → Fin F.p)),
      ‖charFun (F.lettersZ.map (F.scaledPrefix D n)) x -
        charFun (multivariateGaussian 0
          (Matrix.diagonal D * F.Gamma k * (Matrix.diagonal D).transpose)) x‖ ≤
        C * (1+‖x‖)^3 / Real.sqrt n := by
  let M := ∑ o, |D o| * ((F.dstar:ℝ)+1)
  let K := 1+(1+2*(k:ℝ))*M
  have hM : 0 ≤ M := sum_nonneg fun _ _ => by positivity
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hK0 : 0 < K := by linarith
  refine ⟨(4*(k:ℝ)+2*Real.exp 1+4)*K^3,by positivity,?_⟩
  intro n hn x
  let θ := fun o => x o * D o / Real.sqrt n
  let a := K*(1+‖x‖)
  let t := ‖x‖*M/Real.sqrt n
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le hK (by simp)
  have hu : 0 < Real.sqrt n := by positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have htr : (1+2*(k:ℝ))*t ≤ a/Real.sqrt n := by
    unfold t
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hu.le
    unfold a K
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hM,norm_nonneg x]
  have hb (i : ℤ) (I : ℤ → Fin F.p) : |F.score θ i I| ≤ t := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    unfold t M
    rw [mul_sum,sum_div]
    refine sum_le_sum fun o _ => ?_
    simp only [θ,abs_mul,abs_div,abs_of_pos hu]
    rw [div_mul_eq_mul_div,← mul_assoc ‖x‖]
    refine div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (F.Yvec_size hk i I o)
        (abs_nonneg _) (by positivity)) hu.le
    exact PiLp.norm_apply_le x o
  have : IsProbabilityMeasure (F.lettersZ.map (F.scaledPrefix D n)) :=
    (Measure.isProbabilityMeasure_map_iff (F.scaledPrefix_meas hk D n).aemeasurable).mpr inferInstance
  have hd := F.score_variance_le θ hk ht htr hb
  rw [mul_assoc _ (K^3),← mul_pow]
  refine projected_rate ?_ ht ha hu htr hd ?_
  · exact (norm_sub_le ..).trans ((add_le_add (norm_charFun_le_one _)
      (norm_charFun_le_one _)).trans (by norm_num))
  · intro hr
    rw [F.scaledPrefix_phase hk,F.projected_gaussian hk D hn,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    exact F.score_phase hk θ n ht htr hr hb

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
