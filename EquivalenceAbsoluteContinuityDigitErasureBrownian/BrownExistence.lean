/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BrownianMotion.Gaussian.BrownianMotion
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Basic

/-!
# Existence of real Brownian motion
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
open scoped NNReal

/-- The real process needed in the construction of Gaussian paths. -/
theorem standard_brownian_exists :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ),
      IsBrownianReal W P :=
  ⟨ℝ≥0 → ℝ, inferInstance, gaussianLimit, brownian, isBrownianReal_brownian⟩

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
