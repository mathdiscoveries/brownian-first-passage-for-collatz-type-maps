/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ScoreWord
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ScoreLags

/-!
# The projected variance in the one-step expansion
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped Matrix

variable {k : ℕ} (θ : Option (Fin k → Fin F.p) → ℝ)

theorem wordScore_correction (hk : 1 ≤ k) {n i : ℕ} (hi : i+k < n) :
    (∫ u, (F.wordScore θ n i u ^ 2/2 +
      F.wordScore θ n i u * ∑ j ∈ Ico (i+1) (i+1+k), F.wordScore θ n j u)
      ∂F.circleLaw (n+k)) = (θ ⬝ᵥ (F.Gamma k *ᵥ θ))/2 := by
  rw [F.lagMoment_sum θ hk,paired_lags k i _ (F.lagMoment_neg θ hk)]
  conv_lhs => simp only [sq,mul_sum]
  rw [integral_add (.of_finite) (.of_finite),integral_div,
    integral_finsetSum _ (fun _ _ => .of_finite),F.wordScore_pair hk θ
      (by omega : i < n) (by omega : i < n),sub_self]
  have he : (∑ j ∈ Ico (i+1) (i+1+k),
      ∫ u, F.wordScore θ n i u * F.wordScore θ n j u ∂F.circleLaw (n+k)) =
      ∑ j ∈ Ico (i+1) (i+1+k), F.lagMoment θ ((j:ℤ)-i) :=
    sum_congr rfl fun j hj => F.wordScore_pair hk θ (by omega) (by
      have := mem_Ico.mp hj; omega)
  rw [he]
  ring

theorem score_variance_le (hk : 1 ≤ k) {t r : ℝ} (ht : 0 ≤ t)
    (htr : (1+2*(k:ℝ))*t ≤ r) (hb : ∀ i I, |F.score θ i I| ≤ t) :
    (θ ⬝ᵥ (F.Gamma k *ᵥ θ))/2 ≤ r^2 := by
  let n := k+1
  let X := F.wordScore θ n
  let P := F.circleLaw (n+k)
  rw [← F.wordScore_correction θ hk (show 0+k < n by unfold n; omega)]
  have hh (i : ℕ) (u : Fin (2*(n+k)+1) → Fin F.p) : |X i u| ≤ t := hb _ _
  refine le_trans (integral_mono (μ := P) (.of_finite) (integrable_const (r^2)) ?_)
    (by simp)
  intro u
  let y := ∑ j ∈ Ico (0+1) (0+1+k), X j u
  have hy : |y| ≤ k*t := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => t)
      fun j _ => hh j u).trans ?_)
    simp
  have ht' : 0 ≤ k*t := by positivity
  have hx := hh 0 u
  change X 0 u ^ 2 / 2 + X 0 u * y ≤ r^2
  have hs : (|X 0 u|+|y|)^2 ≤ r^2 := pow_le_pow_left₀ (by positivity)
    (by linarith) 2
  rw [add_sq,sq_abs,sq_abs] at hs
  nlinarith [le_abs_self (X 0 u * y),abs_mul (X 0 u) y,sq_nonneg y,
    mul_nonneg (abs_nonneg (X 0 u)) (abs_nonneg y)]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
