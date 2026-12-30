/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.CirclePair
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# A finite sum of positive semidefinite matrices for the long-run covariance
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Sum of all the local scores on a circular word. -/
noncomputable def circleScore (k : ℕ) (u : Fin (2*k+1) → Fin F.p)
    (o : Option (Fin k → Fin F.p)) : ℝ :=
  ∑ i : Fin (2*k+1), F.Yvec k 0 (F.circleRead k i.val u) o

theorem circle_origin {k : ℕ} (hk : 1 ≤ k) (i : ℤ) (o o' : Option (Fin k → Fin F.p)) :
    F.Gamma k o o' =
      ∫ u, F.Yvec k 0 (F.circleRead k i u) o * F.circleScore k u o' ∂F.circleLaw k := by
  unfold Gamma
  simp only [circleScore,mul_sum]
  rw [integral_finsetSum _ (fun _ _ => .of_finite), ← circle_lags k i]
  refine sum_congr rfl fun a ha => ?_
  rw [F.circle_pair hk i ha]
  simp only [F.circle_translate k i a]

/-- Average over the choice of origin to recover a second moment matrix. -/
theorem gamma_circle {k : ℕ} (hk : 1 ≤ k) :
    F.Gamma k = ((2*(k:ℝ)+1)⁻¹) •
      ∑ u : Fin (2*k+1) → Fin F.p, (F.circleLaw k).real {u} •
        Matrix.vecMulVec (F.circleScore k u) (star (F.circleScore k u)) := by
  ext o o'
  have he : (2*(k:ℝ)+1) * F.Gamma k o o' =
      ∫ u, F.circleScore k u o * F.circleScore k u o' ∂F.circleLaw k := by
    calc
      _ = ∑ _i : Fin (2*k+1), F.Gamma k o o' := by simp
      _ = _ := by
        simp only [show ∀ u, F.circleScore k u o = ∑ i : Fin (2*k+1),
          F.Yvec k 0 (F.circleRead k i.val u) o from fun _ => rfl, sum_mul]
        rw [integral_finsetSum _ (fun _ _ => .of_finite)]
        exact sum_congr rfl fun i _ => F.circle_origin hk i.val o o'
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    star_trivial,smul_eq_mul]
  rw [integral_fintype (.of_finite)] at he
  simp only [smul_eq_mul] at he
  rw [← he,inv_mul_cancel_left₀ (by positivity)]

theorem gamma_posSemidef {k : ℕ} (hk : 1 ≤ k) : (F.Gamma k).PosSemidef := by
  rw [F.gamma_circle hk]
  refine Matrix.PosSemidef.smul (Matrix.posSemidef_sum _ fun u _ => ?_) (by positivity)
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul measureReal_nonneg

theorem sigma_posSemidef {k : ℕ} (hk : 1 ≤ k) : (F.SigmaCov k).PosSemidef := by
  simpa [SigmaCov] using
    (F.gamma_posSemidef hk).mul_mul_conjTranspose_same (Matrix.diagonal (F.scaleD k))

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
