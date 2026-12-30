/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.CommonWeights

/-!
# Intermediate barriers for nearby sources
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Use the same exponent to choose the intermediate barrier and the
allowed growth of the source. This supplies the premise of Lemma 17. -/
theorem local_comparison_of_common_weights (h : F.CommonWeights) :
    F.LocalEntranceComparison := by
  obtain ⟨κ,c,C,hκ,hc,hC,hcomp⟩ := F.compare_common_weights h
  intro ε he he'
  let η := min ε (κ/2)
  have hη : 0 < η := lt_min he (by positivity)
  have h1 : η ≤ ε := min_le_left _ _
  have h2 : 2*η ≤ κ := by linarith [show η ≤ κ/2 from min_le_right _ _]
  have ht : Tendsto (fun X => η * Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hη
  obtain ⟨X₀,h₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 3).and ((ht.eventually (eventually_ge_atTop 2)).and
      (ht.eventually hcomp)))
  refine ⟨c,C * η^(-c),1+η,X₀,hc,by positivity,by linarith,(h₀ X₀ le_rfl).1,?_⟩
  intro X W hX hW hw
  obtain ⟨hx,hd,hu⟩ := h₀ X hX
  have hx0 : 0 < X := by linarith
  have hw0 := hx0.trans_le hW
  let R := Real.log X
  let T := Real.log W
  let d := η * R
  let D := T - (R-d)
  have hr : 0 < R := Real.log_pos (by linarith)
  have hrt : R ≤ T := Real.log_le_log hx0 hW
  have ht' : T ≤ (1+η)*R := by simpa [Real.log_rpow hx0] using Real.log_le_log hw0 hw
  have hd' : 2 ≤ d := hd
  have hD : d ≤ D := by unfold D; linarith
  have hD' : D ≤ 2*d := by unfold D d; linarith
  have hcube : D ≤ d^3 := hD'.trans (by nlinarith [mul_nonneg (show 0 ≤ d from by linarith) (show 0 ≤ d^2 - 2 from by nlinarith)])
  have hk : 2*d ≤ κ*R := by unfold d; rw [← mul_assoc]; gcongr
  have hb := hu D R T hD hcube (by linarith)
    (hD'.trans (hk.trans (mul_le_mul_of_nonneg_left hrt hκ.le))) (by unfold D; ring)
  refine ⟨Real.exp (R-d),?_,?_⟩
  · rw [Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.mpr
    unfold d
    change R * (1 - ε) ≤ _
    nlinarith
  rw [show Real.exp R = X from Real.exp_log hx0, show Real.exp T = W from Real.exp_log hw0,
    Real.mul_rpow hη.le hr.le, ← mul_assoc] at hb
  exact hb
end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
