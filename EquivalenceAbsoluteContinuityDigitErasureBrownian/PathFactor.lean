/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PathCompact
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Entrance
public import Mathlib.Probability.Independence.Integration

/-!
# Factorization of the limiting test at an integer endpoint
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
open TopologicalSpace
variable {Ω Ω' ι : Type} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {G : unitInterval → Ω → EuclideanSpace ℝ ι}
  {H : unitInterval → Ω' → EuclideanSpace ℝ ι}
  {S : Matrix ι ι ℝ}


/-- Transfer a test on the limiting Brownian path to a different
coupling, keeping the endpoint indicator separate. -/
theorem path_factor (hg : IsBrownianCov G S P) (hh : IsBrownianCov H S Q)
    (Φ : BoundedContinuousFunction (UniformFun unitInterval (EuclideanSpace ℝ ι)) ℝ)
    {Z : Ω' → Height} {μ : Measure Height} (hz : HasLaw Z μ Q)
    (hi : IndepFun Z (fun ω t => H t ω) Q) (A : Set Height) :
    let f := fun ω => A.indicator (fun _ => (1:ℝ)) (Z ω) *
      Φ (UniformFun.ofFun (decodePath fun t => H t ω))
    AEStronglyMeasurable f Q ∧
    (∫ ω, f ω ∂Q) = μ.real A * ∫ ω, Φ (UniformFun.ofFun fun t => G t ω) ∂P := by
  let a := A.indicator (fun _ => (1:ℝ))
  let b := fun g : C(unitInterval, EuclideanSpace ℝ ι) => Φ (UniformFun.ofFun g)
  have hA : MeasurableSet A := MeasurableSpace.measurableSet_top
  have ha : Measurable a := measurable_const.indicator hA
  have hb : Measurable b := (Φ.continuous.comp continuous_path_inclusion).measurable
  have hid := (decoded_law hg hh).comp hb
  have h1 := (ha.comp_aemeasurable hz.aemeasurable).aestronglyMeasurable
  have h2 := hid.aemeasurable_snd.aestronglyMeasurable
  have he := (hi.comp ha (hb.comp measurable_decodePath)).integral_mul_eq_mul_integral h1 h2
  have e1 : (∫ ω, a (Z ω) ∂Q) = μ.real A :=
    (hz.integral_comp ha.aestronglyMeasurable).trans (integral_indicator_one hA)
  have e2 : (∫ ω, b (decodePath fun t => H t ω) ∂Q) =
      ∫ ω, Φ (UniformFun.ofFun fun t => G t ω) ∂P := by
    refine hid.integral_eq.symm.trans (integral_congr_ae ?_)
    filter_upwards [hg.cont] with ω h
    simp only [Function.comp_apply,b,decodePath_eq h]
  exact ⟨h1.mul h2,he.trans (congrArg₂ (· * ·) e1 e2)⟩

/-- Pull the endpoint event back to the higher entrance. -/
def endpointPreimage (y : ℝ) (i : ℕ) : Set Height :=
  {o | (match o with
    | .cemetery => Height.cemetery
    | .height j => F.hit y j) = .height i}

theorem endpoint_mass {ν : ℝ → Measure Height} (hν : F.IsEntranceLimit ν)
    {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) (i : ℕ) :
    (ν z).real (F.endpointPreimage y i) = (ν y).real {Height.height i} := by
  rw [← F.entrance_projective hν y z hy hyz,Measure.real,Measure.real,
    Measure.map_apply (fun _ _ => MeasurableSpace.measurableSet_top)
      MeasurableSpace.measurableSet_top]
  rfl

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
