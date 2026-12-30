/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Defs

/-!
# Bounded tests from a finite family of cones
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
variable {I E : Type} [Fintype I] [Nonempty I]

/-- The test at a prospective target is the highest of the cones from
the source, truncated from below at zero. -/
noncomputable def tent (r : ℝ) (f : I → ℝ) (c : I → E → ℝ) (x : E) : ℝ :=
  univ.sup' univ_nonempty fun i => max 0 (r * f i - c i x)

theorem tent_le {r : ℝ} {f : I → ℝ} {c : I → E → ℝ} {x : E} {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ i, r * f i - c i x ≤ a) : tent r f c x ≤ a :=
  sup'_le _ _ fun i _ => max_le ha (h i)

theorem le_tent (r : ℝ) (f : I → ℝ) (c : I → E → ℝ) (x : E) (i : I) :
    max 0 (r * f i - c i x) ≤ tent r f c x :=
  le_sup' (fun i => max 0 (r * f i - c i x)) (mem_univ i)

theorem tent_range {r : ℝ} (hr : 0 ≤ r) {f : I → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    {c : I → E → ℝ} (hc : ∀ i x, 0 ≤ c i x) (x : E) :
    tent r f c x ∈ Set.Icc (0 : ℝ) r := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨(le_max_left ..).trans (le_tent r f c x i),tent_le hr fun j =>
    (sub_le_self _ (hc j x)).trans (mul_le_of_le_one_right hr (hf j).2)⟩

theorem tent_lip {r : ℝ} (hr : 0 ≤ r) {f : I → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    {c : I → E → ℝ} (hc : ∀ i x, 0 ≤ c i x) {x y : E} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i, c i y ≤ c i x + d) : tent r f c x ≤ tent r f c y + d := by
  apply tent_le (add_nonneg (tent_range hr hf hc y).1 hd)
  intro i
  linarith [h i,(le_max_right ..).trans (le_tent r f c y i)]

theorem tent_measurable [MeasurableSpace E] (r : ℝ) (f : I → ℝ) {c : I → E → ℝ}
    (hc : ∀ i, Measurable (c i)) : Measurable (tent r f c) := by
  have h : Measurable (univ.sup' univ_nonempty
      (fun i x => max 0 (r * f i - c i x))) :=
    Finset.measurable_sup' _ fun i _ =>
      measurable_const.max (measurable_const.sub (hc i))
  convert h using 1
  ext x
  simp [tent]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
