/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Elementary
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WordConcentration
public import Mathlib.Probability.Independence.Integration

/-!
# Clock entry of the long-run covariance matrix
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
theorem integral_lettersZ (g : Fin F.p → ℝ) :
    ∫ I, g (I 0) ∂F.lettersZ = (∑ j, g j) / F.p := by
  have hmap : F.lettersZ.map (fun I : ℤ → Fin F.p => I 0) =
      uniformOn (Set.univ : Set (Fin F.p)) := by
    unfold lettersZ; exact (measurePreserving_eval_infinitePi _ 0).map_eq
  rw [← integral_map (μ := F.lettersZ) (φ := fun I : ℤ → Fin F.p => I 0)
    (f := g) (measurable_pi_apply 0).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable, hmap, integral_fintype]
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Measure.real, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, smul_eq_mul]
    ring
  · exact .of_finite

/-- Off-origin lags drop out in the clock entry, including when the
word coordinates overlap. -/
theorem gamma_clock (k : ℕ) :
    F.Gamma k none none = (∑ j, ((F.d j : ℝ) - F.mu)^2) / F.p := by
  let g (i : Fin F.p) := (F.d i : ℝ) - F.mu
  have h0 : ∫ I, g (I 0) ∂F.lettersZ = 0 := by
    rw [F.integral_lettersZ]
    unfold g
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp : (F.p : ℝ) ≠ 0 := by exact_mod_cast (show F.p ≠ 0 by have := F.hp; omega)
    rw [mu,mul_div_cancel₀ _ hp,sub_self,zero_div]
  unfold Gamma
  rw [sum_eq_single_of_mem (0:ℤ) (by simp)]
  · simp only [Yvec, ← sq]
    exact F.integral_lettersZ (fun j => ((F.d j : ℝ) - F.mu)^2)
  intro a _ ha
  have hi := (F.iIndepFun_lettersZ.indepFun ha.symm).comp
    (measurable_of_finite g) (measurable_of_finite g)
  have hm (i : ℤ) : Measurable (fun J : ℤ → Fin F.p => g (J i)) :=
    (measurable_of_finite g).comp (measurable_pi_apply i)
  have he := hi.integral_mul_eq_mul_integral (hm 0).aestronglyMeasurable
    (hm a).aestronglyMeasurable
  simp only [Function.comp_def,Pi.mul_apply,h0,zero_mul] at he
  exact he

/-- Identify the square of the canonical fluctuation coefficient. -/
theorem sigma_clock (k : ℕ) :
    F.SigmaCov k none none = (F.sigma / F.v ^ ((3:ℝ)/2))^2 := by
  simp only [SigmaCov, Matrix.diagonal_transpose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, scaleD, F.gamma_clock, sigma, div_pow, mul_pow]
  rw [Real.sq_sqrt (by positivity)]
  ring

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
