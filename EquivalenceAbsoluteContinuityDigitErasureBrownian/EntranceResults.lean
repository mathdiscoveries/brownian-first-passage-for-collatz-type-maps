/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkRenewal
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Deadline

/-!
# Entrance laws, projectivity and deadlines for contracting tables
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- For positive drift, the limiting family exists, is unique on the
barrier domain y ≥ 1 and is projective. -/
theorem entrance_limit (F : Table) (hF : F.Admissible) (hv : 0 < F.v) :
    (∃ ν : ℝ → Measure Height, F.IsEntranceLimit ν ∧
      ∀ ν' : ℝ → Measure Height, F.IsEntranceLimit ν' → ∀ y : ℝ, 1 ≤ y → ν' y = ν y) ∧
    ∀ ν : ℝ → Measure Height, F.IsEntranceLimit ν → F.Projective ν := by
  obtain ⟨ν,hν⟩ := F.entrance_of_renewal hF hv (F.shell_renewal hF hv)
  exact ⟨⟨ν,hν,fun _ h _ hy => F.entrance_unique h hν hy⟩,
    fun _ h => F.entrance_projective h⟩

/-- For positive drift, there is a limiting family, and every such family
satisfies the logarithmic deadline and cemetery estimates in part (c). -/
theorem deadline (F : Table) (hF : F.Admissible) (hv : 0 < F.v) :
    (∃ ν : ℝ → Measure Height, F.IsEntranceLimit ν) ∧
    ∀ ν : ℝ → Measure Height, F.IsEntranceLimit ν → F.Deadline ν := by
  obtain ⟨ν,hν,_⟩ := (F.entrance_limit hF hv).1
  exact ⟨⟨ν,hν⟩,fun _ h => F.deadline_of_entrance hF hv h⟩

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
