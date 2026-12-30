/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MotionRotation
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MotionScale

/-!
# Exponential integrability of the Brownian path norm
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
open scoped NNReal ProbabilityTheory
variable {ι Ω Ξ : Type} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {X : ℝ → Ω → EuclideanSpace ℝ ι} {Y : ℝ → Ξ → EuclideanSpace ℝ ι}
  {C D : ℝ → ℝ → ι → ι → ℝ} {S : Matrix ι ι ℝ}

theorem motion_fernique (h : MotionData X (motionCov S) P) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun g => Real.exp (c * ‖g‖^2))
      (P.map (fun ω => decodePath (fun t => unitMotion X 1 t ω))) := by
  let G := unitMotion X 1
  let Z := fun ω => decodePath (fun t => G t ω)
  have hm : Measurable Z := measurable_decodePath.comp
    (Measurable.of_eval fun t => by
      change Measurable (unitMotion X 1 t)
      have he : unitMotion X 1 t = X t := by ext; simp [unitMotion]
      rw [he]; exact h.meas _)
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply exists_integrable_exp_sq_of_map_rotation_eq_self
  apply motion_rotation
  intro I θ ν
  have hg := h.unit zero_lt_one
  have hx := gaussian_pathSample hg
  let W := fun ω => I.restrict (pathSample (fun t => G t ω))
  have he : ν = P.map W := by
    have hf : Measurable (fun g : C(unitInterval, EuclideanSpace ℝ ι) =>
        I.restrict (pathSample g)) := I.measurable_restrict.comp path_embedding.measurable
    unfold ν
    rw [Measure.map_map hf hm]
    congr 1
    funext ω
    change I.restrict (pathSample (Z ω)) = _
    have hc : Continuous (fun t => G t ω) := by
      simp only [G,unitMotion,Real.sqrt_one,inv_one,one_smul,one_mul]
      exact (h.cont ω).comp continuous_subtype_val
    unfold Z
    rw [decodePath_eq hc]
  rw [he]
  have : IsGaussian (P.map W) := (hx.hasGaussianLaw I).isGaussian_map
  apply IsGaussian.map_rotation_eq_self
  rw [integral_map (hx.hasGaussianLaw I).aemeasurable (by fun_prop)]
  simp only [id_eq]
  ext i
  rw [eval_integral]
  · exact hg.mean _ _
  · exact fun _ => (hx.hasGaussianLaw_eval _).integrable

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
