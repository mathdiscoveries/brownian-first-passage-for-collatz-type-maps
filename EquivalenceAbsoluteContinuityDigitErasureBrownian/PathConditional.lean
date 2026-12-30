/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PathLimit
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Deadline

/-!
# Conditioning at a positive-mass integer endpoint
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Lemma 21(b) uses the joint estimate only at B = 1/8. Positive
limiting mass suffices to normalize the endpoint-weighted limit. -/
theorem conditional_of_joint (hF : F.Admissible) (hv : 0 < F.v)
    {ν : ℝ → Measure Height} (hν : F.IsEntranceLimit ν)
    {k : ℕ} (hj : F.JointCoupling k (1/8) ν)
    {y : ℝ} (hy : 1 ≤ y) {i : ℕ} (hi : 0 < ν y {Height.height i}) :
    F.ConditionalPathLimit y i k := by
  intro Ω m P G hP hg Φ
  have := (hν.1 y hy).1
  have hp : (ν y).real {Height.height i} ≠ 0 :=
    (ENNReal.toReal_pos hi.ne' (measure_ne_top _ _)).ne'
  have h := ((F.entrance_event_tendsto hν hy {Height.height i}).inv₀ hp).mul
    (F.path_weighted_limit hv hν (F.deadline_of_entrance hF hv hν) hj hy i hg Φ)
  rw [inv_mul_cancel_left₀ hp] at h
  simp only [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  exact h

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
