/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TransportDual

/-!
# Convexity of marginal and cost constraints on couplings
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
variable (I : Type) [MeasurableSpace I] {Ω : Type} [MeasurableSpace Ω]

/-- Vectors of singleton masses and a final coordinate for the probability
of the bad set, ranging over plans with fixed second marginal. -/
def planSet (Q : Measure Ω) (D : Set (I × Ω)) : Set ((I → ℝ) × ℝ) :=
  {z | ∃ μ : Measure (I × Ω), IsProbabilityMeasure μ ∧ μ.map Prod.snd = Q ∧
    (∀ i, μ.real (Prod.fst ⁻¹' {i}) = z.1 i) ∧ μ.real D = z.2}

theorem convex_planSet (Q : Measure Ω) (D : Set (I × Ω)) :
    Convex ℝ (planSet I Q D) := by
  rintro x ⟨μ,hμ,hm,h1,h2⟩ y ⟨ν,hν,hn,g1,g2⟩ a b ha hb hab
  let ρ := ENNReal.ofReal a • μ + ENNReal.ofReal b • ν
  have hmix (A : Set (I × Ω)) : ρ.real A = a * μ.real A + b * ν.real A := by
    simp only [ρ,Measure.real,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν A)),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]
  refine ⟨ρ,⟨?_⟩,?_,fun i => ?_,?_⟩
  · simp [ρ,← ENNReal.ofReal_add ha hb,hab]
  · unfold ρ
    rw [Measure.map_add _ _ measurable_snd,Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_smul _ measurable_snd.aemeasurable,hm,hn,
      ← add_smul,← ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one,one_smul]
  · rw [hmix,h1,g1]; rfl
  · rw [hmix,h2,g2]; rfl

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
