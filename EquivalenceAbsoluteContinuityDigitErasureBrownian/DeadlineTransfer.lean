/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RoughDeadline
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Entrance

/-!
# Transporting remaining passage times through an entrance law
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Compare deadline misses using the event that the remaining journey after
first entry takes too long. A cemetery entrance belongs to that event. -/
theorem transfer_miss {X W y z L M : ℝ} (hX : 1 ≤ X) (hW : 1 ≤ W) (hyz : y ≤ z)
    (ρ : Measure Height) [IsProbabilityMeasure ρ] :
    F.miss X y (L+M) ≤ F.miss W y M + F.miss X z L +
      tvSup ((shell X).map (F.hit z)) ρ + tvSup ((shell W).map (F.hit z)) ρ := by
  classical
  let E : Set Height := {o | ∀ j : ℕ, o = .height j → ∀ i : ℕ,
    (i : ℝ) ≤ M → y < ((F.T^[i] j : ℕ) : ℝ)}
  let A (y L : ℝ) := {n | F.tau y n = ⊤ ∨ L < ((F.tau y n).toNat : ℝ)}
  have hs : A y (L+M) ⊆ A z L ∪ F.hit z ⁻¹' E := by
    intro x hx
    by_cases h : x ∈ A z L
    · exact Or.inl h
    right
    have hn : F.tau z x ≠ ⊤ := fun he => h (Or.inl he)
    have ht : ((F.tau z x).toNat : ℝ) ≤ L := le_of_not_gt fun he => h (Or.inr he)
    change F.hit z x ∈ E
    rw [hit, ite_eq_right hn]
    intro j hj i hi
    cases hj
    rw [← Function.iterate_add_apply]
    exact F.late_iff.mp hx _ (by push_cast; linarith)
  have ht : F.hit z ⁻¹' E ⊆ A y M := by
    intro x hx
    apply F.late_iff.mpr
    intro i hi
    by_contra! hl
    have h : ∃ n : ℕ, ((F.T^[n] x : ℕ) : ℝ) ≤ z := ⟨i,hl.trans hyz⟩
    have he := F.tau_eq_coe (Nat.find_spec h) fun _ hj => lt_of_not_ge (Nat.find_min h hj)
    have hh : Nat.find h ≤ i := Nat.find_min' h (hl.trans hyz)
    have hb := hx _ (F.hit_eq_some he) (i - Nat.find h)
      ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hi)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hh] at hb
    exact hb.not_ge hl
  have := isProbabilityMeasure_shell hX
  have := isProbabilityMeasure_shell hW
  have hh (Y : ℝ) (hY : 1 ≤ Y) :
      |(shell Y).real (F.hit z ⁻¹' E) - ρ.real E| ≤ tvSup ((shell Y).map (F.hit z)) ρ := by
    have hP : IsProbabilityMeasure ((shell Y).map (F.hit z)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
        (isProbabilityMeasure_shell hY)
    have he : MeasurableSet E := MeasurableSpace.measurableSet_top
    have hb := le_tvSup ((shell Y).map (F.hit z)) ρ he
    rw [Measure.real,Measure.map_apply (measurable_of_countable _) he] at hb
    exact hb
  have h1 := (measureReal_mono (μ := shell X) hs).trans (measureReal_union_le _ _)
  have h2 := measureReal_mono (μ := shell W) ht
  change (shell X).real (A y (L+M)) ≤ (shell W).real (A y M) + (shell X).real (A z L) + _ + _
  linarith [(abs_le.mp (hh X hX)).2,(abs_le.mp (hh W hW)).1]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
