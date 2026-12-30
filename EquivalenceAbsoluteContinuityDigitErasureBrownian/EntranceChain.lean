/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.EntranceFinite

/-!
# Geometric summation and passage to lower barriers
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Sum the errors along power scales, allowing the last step to be shorter. -/
theorem log_chain {c C r : ℝ} (hc : 0 < c) (hC : 0 < C) (hr : 1 < r)
    {X Y : ℝ} (hX : 1 < X) (hXY : X ≤ Y) (f : ℝ → ℝ)
    (h : ∀ Z W : ℝ, X ≤ Z → Z ≤ W → W ≤ Z ^ r →
      |f Z - f W| ≤ C * Real.log Z ^ (-c)) :
    |f X - f Y| ≤ C / (1 - r ^ (-c)) * Real.log X ^ (-c) := by
  have hr0 := zero_lt_one.trans hr
  have hq := Real.rpow_lt_one_of_one_lt_of_neg hr (neg_lt_zero.mpr hc)
  have hd : 0 < 1 - r ^ (-c) := sub_pos.mpr hq
  let K := C / (1 - r ^ (-c))
  have hid : C + K * r ^ (-c) = K := by
    have he : K * (1 - r ^ (-c)) = C := div_mul_cancel₀ C hd.ne'
    linarith
  have hK : C ≤ K := by
    conv_rhs => rw [← hid]
    exact le_add_of_nonneg_right (by unfold K; positivity)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.log Y / Real.log X) hr
  have hbound := ((div_lt_iff₀ (Real.log_pos hX)).mp hn).le
  clear hn
  induction n generalizing X with
  | zero =>
    rw [pow_zero, one_mul] at hbound
    have he := (Real.log_le_log_iff (zero_lt_one.trans (hX.trans_le hXY))
      (zero_lt_one.trans hX)).mp hbound
    rw [le_antisymm hXY he, sub_self, abs_zero]
    have := Real.log_pos (hX.trans_le hXY)
    positivity
  | succ n ih =>
    have hL := Real.log_pos hX
    have hX0 := zero_lt_one.trans hX
    by_cases hy : Y ≤ X ^ r
    · exact (h X Y le_rfl hXY hy).trans (mul_le_mul_of_nonneg_right hK (by positivity))
    have hZ : X < X ^ r := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt hX hr
    have hb : Real.log Y ≤ r ^ n * Real.log (X ^ r) := by
      rw [Real.log_rpow hX0, ← mul_assoc, ← pow_succ]
      exact hbound
    have hh := ih (hX.trans hZ) (le_of_not_ge hy)
      (fun Z W hz => h Z W (hZ.le.trans hz)) hb
    refine (abs_sub_le (f X) (f (X ^ r)) (f Y)).trans
      ((add_le_add (h _ _ le_rfl hZ.le le_rfl) hh).trans ?_)
    rw [Real.log_rpow hX0, Real.mul_rpow hr0.le hL.le, ← mul_assoc, ← add_mul]
    exact le_of_eq (congrArg (· * Real.log X ^ (-c)) hid)

/-- The comparison needed from the local passage analysis in Lemma 16(a).
The intermediate height may depend on the pair of sources. -/
def LocalEntranceComparison : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ c C r X₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < r ∧ 3 ≤ X₀ ∧
      ∀ X W : ℝ, X₀ ≤ X → X ≤ W → W ≤ X ^ r →
        ∃ z : ℝ, X ^ (1 - ε) ≤ z ∧
          tvSup ((shell X).map (F.hit z)) ((shell W).map (F.hit z)) ≤ C * Real.log X ^ (-c)

/-- Transport the comparison to a common lower barrier before summing. -/
theorem entrance_comparison (h : F.LocalEntranceComparison)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c K X₀ : ℝ, 0 < c ∧ 0 < K ∧ 3 ≤ X₀ ∧
      ∀ X Y y : ℝ, X₀ ≤ X → X ≤ Y → y ≤ X ^ (1 - ε) → ∀ s : Set Height,
      |((shell X).map (F.hit y)).real s - ((shell Y).map (F.hit y)).real s|
        ≤ K * Real.log X ^ (-c) := by
  obtain ⟨c,C,r,X₀,hc,hC,hr,h₀,hh⟩ := h ε hε hε1
  have hd := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (neg_lt_zero.mpr hc))
  refine ⟨c,C / (1 - r ^ (-c)),X₀,hc,div_pos hC hd,h₀,?_⟩
  intro X Y y hX hXY hy s
  have hX1 : 1 < X := by linarith
  apply log_chain hc hC hr hX1 hXY (fun Z => ((shell Z).map (F.hit y)).real s)
  intro Z W hZ hW hWr
  obtain ⟨z,hz,hb⟩ := hh Z W (hX.trans hZ) hW hWr
  have hyz := hy.trans ((Real.rpow_le_rpow (by linarith) hZ (sub_nonneg.mpr hε1.le)).trans hz)
  let g : Height → Height := fun o => match o with
    | .cemetery => .cemetery
    | .height i => F.hit y i
  have hg (V : ℝ) : ((shell V).map (F.hit y)).real s =
      ((shell V).map (F.hit z)).real (g ⁻¹' s) := by
    have e : F.hit y = g ∘ F.hit z := funext fun x => (F.hit_comp hyz x).symm
    rw [Measure.real, Measure.real, Measure.map_apply (measurable_of_countable _)
      MeasurableSpace.measurableSet_top, Measure.map_apply (measurable_of_countable _)
      MeasurableSpace.measurableSet_top, e]
    rfl
  have hp (V : ℝ) (hV : 1 ≤ V) : IsProbabilityMeasure ((shell V).map (F.hit z)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      (isProbabilityMeasure_shell hV)
  have := hp Z (by linarith)
  have := hp W (by linarith)
  rw [hg, hg]
  exact (le_tvSup _ _ MeasurableSpace.measurableSet_top).trans hb

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
