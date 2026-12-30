/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Basic

/-!
# Finite sources and the discrete label space
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- A finite realization of the uniform source at a real scale. -/
theorem shell_finite_law {X : ℝ} (hX : 1 ≤ X) :
    ∃ (I : Type) (_ : MeasurableSpace I) (_ : Fintype I) (_ : Nonempty I)
      (_ : MeasurableSingletonClass I) (P : Measure I) (N : I → ℕ),
      IsProbabilityMeasure P ∧ MeasurePreserving N P (shell X) := by
  classical
  let S := {n : ℕ | X ≤ n ∧ (n : ℝ) < 2 * X}
  have hs : S.Nonempty := shellSet_nonempty hX
  let : Fintype S := (shellSet_finite X).fintype
  let d : S := ⟨hs.choose,hs.choose_spec⟩
  let f := fun n => if h : n ∈ S then (⟨n,h⟩ : S) else d
  have hf := measurable_of_countable f
  have := isProbabilityMeasure_shell hX
  refine ⟨S,inferInstance,inferInstance,⟨d⟩,inferInstance,(shell X).map f,Subtype.val,
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,
    measurable_subtype_coe,?_⟩
  rw [Measure.map_map measurable_subtype_coe hf]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  have hmem : ∀ᵐ n ∂shell X, n ∈ S :=
    (mem_ae_iff_prob_eq_one (Set.to_countable S).measurableSet).mpr (shell_support hX)
  filter_upwards [hmem] with n hn
  simp [f,hn]

theorem height_countable : Countable Height := by
  let g : Option ℕ → Height := fun x => match x with
    | none => .cemetery
    | some i => .height i
  apply Function.Surjective.countable (f := g)
  rintro (_ | i)
  · exact ⟨none,rfl⟩
  · exact ⟨some i,rfl⟩

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
