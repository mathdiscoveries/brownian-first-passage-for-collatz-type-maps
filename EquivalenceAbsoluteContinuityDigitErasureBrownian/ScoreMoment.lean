/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Score

/-!
# Projected long-run variance by stationarity
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped Matrix

variable {k : ℕ} (θ : Option (Fin k → Fin F.p) → ℝ)

/-- Two-point moment of the projected scores at lag a. -/
noncomputable def lagMoment (a : ℤ) := ∫ I, F.score θ 0 I * F.score θ a I ∂F.lettersZ

theorem lagMoment_origin (hk : 1 ≤ k) (i j : ℤ) :
    (∫ I, F.score θ i I * F.score θ j I ∂F.lettersZ) = F.lagMoment θ (j-i) := by
  unfold lagMoment
  conv_rhs => rw [← (F.score_shift i).map_eq,integral_map (f := fun I => F.score θ 0 I * F.score θ (j-i) I) (F.score_shift i).measurable.aemeasurable
    ((F.score_meas hk θ 0).mul (F.score_meas hk θ (j-i))).aestronglyMeasurable]
  simp only [F.score_shift_eval,add_zero,add_sub_cancel]

theorem lagMoment_neg (hk : 1 ≤ k) (a : ℤ) : F.lagMoment θ (-a) = F.lagMoment θ a := by
  rw [← zero_sub,← F.lagMoment_origin θ hk a 0]
  exact integral_congr_ae (ae_of_all _ fun I => mul_comm ..)

theorem lagMoment_sum (hk : 1 ≤ k) :
    θ ⬝ᵥ (F.Gamma k *ᵥ θ) = ∑ a ∈ Icc (-(k:ℤ)) k, F.lagMoment θ a := by
  have h (a : ℤ) (o o' : Option (Fin k → Fin F.p)) :
      Integrable (fun I => F.Yvec k 0 I o * F.Yvec k a I o') F.lettersZ := by
    refine Integrable.of_bound
      ((F.Yvec_meas hk 0 o).mul (F.Yvec_meas hk a o')).aestronglyMeasurable
      (((F.dstar:ℝ)+1)*((F.dstar:ℝ)+1)) (ae_of_all _ fun I => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (F.Yvec_size hk 0 I o) (F.Yvec_size hk a I o') (abs_nonneg _) (by positivity)
  simp only [dotProduct,Matrix.mulVec,Gamma,sum_mul,mul_sum]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  unfold lagMoment score
  simp only [sum_mul]
  simp only [mul_sum]
  have hi (o o' : Option (Fin k → Fin F.p)) :
      Integrable (fun I => θ o * F.Yvec k 0 I o * (θ o' * F.Yvec k a I o')) F.lettersZ := by
    simp_rw [mul_mul_mul_comm (θ o)]
    exact (h a o o').const_mul _
  rw [integral_finsetSum _ (fun o _ => integrable_finsetSum _ fun o' _ => hi o o')]
  refine sum_congr rfl fun o _ => ?_
  rw [integral_finsetSum _ (fun o' _ => hi o o')]
  refine sum_congr rfl fun o' _ => ?_
  simp_rw [mul_mul_mul_comm (θ o)]
  rw [integral_const_mul]
  ring

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
