/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.SmoothKernel

/-!
# Volume integrals of the Gaussian smoothing kernel
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem smooth_exp_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E => Real.exp (-a * ‖x‖^2)) := by
  have hi := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (a:ℂ)) (by simpa using ha) 0 (0:E)).norm
  simpa [Complex.norm_exp, ← Complex.ofReal_pow] using hi

theorem smoothKernel_integrable : Integrable (smoothKernel (E := E)) := by
  unfold smoothKernel
  simpa [div_eq_mul_inv,mul_comm,neg_mul] using
    (smooth_exp_integrable (E := E) (show 0 < (2:ℝ)⁻¹ by norm_num))

theorem smoothKernel_pos : 0 < ∫ x : E, smoothKernel x :=
  integral_exp_pos smoothKernel_integrable

theorem smoothKernel_norm : Integrable (fun x : E => ‖x‖ * smoothKernel x) := by
  refine ((smooth_exp_integrable (E := E) (show 0 < (4:ℝ)⁻¹ by norm_num)).const_mul 2).mono'
    (by unfold smoothKernel; fun_prop) (ae_of_all _ fun x => ?_)
  simp only [smoothKernel,Real.norm_of_nonneg (show 0 ≤ ‖x‖ * Real.exp (-‖x‖^2 / 2)
    by positivity)]
  rw [show -‖x‖^2 / 2 = - (4:ℝ)⁻¹ * ‖x‖^2 + -(4:ℝ)⁻¹ * ‖x‖^2 by ring,
    Real.exp_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  nlinarith [Real.add_one_le_exp ((4:ℝ)⁻¹ * ‖x‖^2),sq_nonneg (‖x‖-1)]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
