/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MotionData

/-!
# Concatenating independent motion segments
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

/-- Join a fresh first segment Y to the subsequent motion X. -/
noncomputable def motionJoin (l : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ ι)
    (Y : ℝ → Ξ → EuclideanSpace ℝ ι) (t : ℝ) (ω : Ω × Ξ) :=
  X (max 0 (t-l)) ω.1 + Y (min t l) ω.2

theorem MotionData.join (h : MotionData X (motionCov S) P)
    (g : MotionData Y (motionCov S) Q) {l : ℝ} (hl : 0 ≤ l) :
    MotionData (motionJoin l X Y) (motionCov S) (P.prod Q) := by
  have a := h.time (f := fun t => max 0 (t-l)) (by fun_prop) (by simp [hl])
  have b := g.time (f := fun t => min t l) (by fun_prop) (min_eq_left hl)
  have he : (fun s t i j => motionCov S (max 0 (s-l)) (max 0 (t-l)) i j +
      motionCov S (min s l) (min t l) i j) = motionCov S := by
    funext s t i j
    unfold motionCov
    rw [← add_mul]
    congr 1
    grind
  exact he ▸ (a.add b)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
