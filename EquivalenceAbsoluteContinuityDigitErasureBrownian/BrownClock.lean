/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BrownExtension
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ClockVariance

/-!
# A standard Brownian motion from the clock projection
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Project onto the clock coordinate and divide by the fluctuation coefficient. -/
noncomputable def unitClock {ι : Type} [Fintype ι]
    (G : unitInterval → Ω → EuclideanSpace ℝ ι) (i : ι) (b : ℝ)
    (t : unitInterval) (ω : Ω) : ℝ := b⁻¹ * G t ω i

/-- The extended clock and the original process can be realized
with exact agreement in the first coordinate after rescaling. -/
theorem brownian_unitClock {ι : Type} [Fintype ι]
    {G : unitInterval → Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hG : IsBrownianCov G S P) {i : ι} {b : ℝ} (hb : 0 < b) (hs : S i i = b^2) :
    IsBrownianReal (longPath (unitClock G i b)) (P.prod P) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
  have hg := hG.gaussian.comp_left (fun _ => L)
  apply brownian_longPath
  · exact hg.smul (fun _ => b⁻¹)
  · intro t
    unfold unitClock
    rw [integral_const_mul,hG.mean,mul_zero]
  · intro s t
    simp only [unitClock, mul_mul_mul_comm b⁻¹ _ b⁻¹ _,integral_const_mul,hG.cov,hs]
    field_simp
  · filter_upwards [hG.cont] with ω h
    exact continuous_const.mul (L.continuous.comp h)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
