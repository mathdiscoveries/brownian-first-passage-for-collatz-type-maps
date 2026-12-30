/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PathVector
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PathTail

/-!
# Uniform rescaling at the moving floor
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Use the joint estimate at floor exponent 1/8. Its squared
height still fits strictly below the square root scale. -/
theorem path_scale {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (D v : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      D * ((L ^ ((1:ℝ)/8))^2 + L ^ ((1:ℝ)/8) / v) + L ^ ((1:ℝ)/2-c) <
        Real.sqrt L * δ := by
  have ht : Tendsto (fun L : ℝ => D * (L ^ (-((1:ℝ)/4)) +
      L ^ (-((3:ℝ)/8)) / v) + L ^ (-c)) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/8)).div_const v)).const_mul D).add
        (tendsto_rpow_neg_atTop hc)
  filter_upwards [ht.eventually (gt_mem_nhds hδ),eventually_gt_atTop (0:ℝ)] with L hl hL
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hl (Real.sqrt_pos.mpr hL))
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hL.le]
  have h1 := Real.rpow_add hL ((1:ℝ)/2) (-(1/4))
  have h2 := Real.rpow_add hL ((1:ℝ)/2) (-(3/8))
  have h3 := Real.rpow_add hL ((1:ℝ)/2) (-c)
  rw [show (1:ℝ)/8 * (↑(2:ℕ) : ℝ) = 1/2 + -(1/4) by norm_num,h1,
      show (1:ℝ)/8 = 1/2 + -(3/8) by norm_num,h2,sub_eq_add_neg,h3]
  ring

theorem path_distance {X y z c δ : ℝ} (hv : 0 < F.v) (hX : 1 < X)
    (hy : 1 ≤ y) (hyz : y ≤ z) (k x : ℕ)
    (hd : Fintype.card (Option (Fin k → Fin F.p)) * (z^2 + z / F.v) +
      Real.log X ^ ((1:ℝ)/2-c) < Real.sqrt (Real.log X) * δ)
    (ht : F.tau y x ≠ ⊤) (hs : F.hit z x ∉ F.slowLanding y (z^2))
    (w : ℝ) (g : EuclideanSpace ℝ (Option (Fin k → Fin F.p)))
    (he : ‖F.Vk k X x (max z w) - Real.sqrt (Real.log X) • g‖ ≤
      Real.log X ^ ((1:ℝ)/2-c)) :
    ‖(Real.sqrt (Real.log X))⁻¹ • F.Vk k X x (max y w) - g‖ < δ := by
  have hl := Real.sqrt_pos.mpr (Real.log_pos hX)
  rw [← mul_lt_mul_iff_right₀ hl, ← Real.norm_of_nonneg hl.le, ← norm_smul,
    smul_sub,Real.norm_of_nonneg hl.le,smul_inv_smul₀ hl.ne']
  have h := dist_triangle (F.Vk k X x (max y w)) (F.Vk k X x (max z w)) (Real.sqrt (Real.log X) • g)
  simp only [dist_eq_norm] at h
  exact lt_of_le_of_lt (h.trans
    (add_le_add (F.path_floor x k hv (by linarith) hy hyz ht hs w) he)) hd

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
