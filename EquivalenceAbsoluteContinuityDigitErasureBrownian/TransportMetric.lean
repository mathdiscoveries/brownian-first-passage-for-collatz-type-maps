/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TransportBound

/-!
# From bounded Lipschitz tests to matching labels and nearby displacements
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
variable {I Y E Ω : Type} [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
  [Nonempty I] [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Countable Y] [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Lemma 16(b), coupling from tests on labelled metric spaces.
With a finite source, one can couple the underlying samples directly.
The exceptional probability and the allowed displacement are both r. -/
theorem labelled_transport (P : Measure I) (Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A : I → Y) (X : I → E) {B : Ω → Y} {Z : Ω → E}
    (hB : Measurable B) (hZ : Measurable Z) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (ht : ∀ φ : Y → E → ℝ, (∀ y x, φ y x ∈ Set.Icc (0 : ℝ) 1) →
      (∀ y x z, |φ y x - φ y z| ≤ dist x z) →
      (∫ i, φ (A i) (X i) ∂P) ≤ (∫ ω, φ (B ω) (Z ω) ∂Q) + r ^ 2) :
    ∃ μ : Measure (I × Ω), IsProbabilityMeasure μ ∧ μ.map Prod.fst = P ∧
      μ.map Prod.snd = Q ∧ μ.real {p | A p.1 ≠ B p.2 ∨ r < dist (X p.1) (Z p.2)} ≤ r := by
  classical
  let C := fun i (p : Y × E) => if A i = p.1 then dist (X i) p.2 else 1
  have hc (i p) : 0 ≤ C i p := by unfold C; split <;> simp [dist_nonneg]
  let c := fun i ω => C i (B ω,Z ω)
  have hm (i) : Measurable (c i) :=
    Measurable.ite (measurableSet_eq_fun measurable_const hB)
      (measurable_const.dist hZ) measurable_const
  have hd : MeasurableSet {p : I × Ω | A p.1 ≠ B p.2 ∨ r < dist (X p.1) (Z p.2)} :=
    (measurableSet_eq_fun ((measurable_of_countable A).comp measurable_fst)
      (hB.comp measurable_snd)).compl.union (measurableSet_lt measurable_const
        (((measurable_of_countable X).comp measurable_fst).dist (hZ.comp measurable_snd)))
  apply tent_transport P Q hd hr (fun i ω => hc i (B ω,Z ω)) hm
  · rintro i ω (h | h)
    · simpa [c,C,h] using hr'
    · unfold C; split
      · exact h.le
      · exact hr'
  intro f hf
  let φ := fun y x => tent r f C (y,x)
  have hφ (y x) : φ y x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(tent_range hr.le hf hc (y,x)).1,(tent_range hr.le hf hc (y,x)).2.trans hr'⟩
  have hle (y x z) : φ y x ≤ φ y z + dist x z := by
    apply tent_lip hr.le hf hc dist_nonneg
    intro i
    by_cases h : A i = y
    · simpa [C,h] using dist_triangle (X i) x z
    · simp [C,h,dist_nonneg]
  have hφ' (y x z) : |φ y x - φ y z| ≤ dist x z := by
    have h := hle y z x
    rw [dist_comm] at h
    exact abs_sub_le_iff.mpr ⟨by linarith [hle y x z],by linarith⟩
  rw [← integral_const_mul]
  refine (integral_mono Integrable.of_finite Integrable.of_finite
    (g := fun i => φ (A i) (X i)) ?_).trans ?_
  · intro i
    have h := (le_max_right ..).trans (le_tent r f C (A i,X i) i)
    simpa [C,φ] using h
  · rw [← sq]
    exact ht φ hφ hφ'

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
