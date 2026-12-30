/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.DeadlineTransfer

/-!
# Remaining passage times at a moving entrance
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- The exceptional heights in Lemma 21(b). Only finite remaining
journeys matter on the event of an integer endpoint. -/
def slowLanding (y L : ℝ) : Set Height :=
  {o | ∃ j, o = .height j ∧ L < ((F.tau y j).toNat : ℝ)}

theorem first_time {x : ℕ} {y : ℝ} (ht : F.tau y x ≠ ⊤) :
    ((F.T^[(F.tau y x).toNat] x : ℕ) : ℝ) ≤ y := by
  by_contra! he
  have h : ∃ i : ℕ, ((F.T^[i] x : ℕ) : ℝ) ≤ y := by
    by_contra! hn
    exact ht (F.tau_eq_top hn)
  have ht' := F.tau_eq_coe (Nat.find_spec h) fun _ hj => lt_of_not_ge (Nat.find_min h hj)
  rw [ht',ENat.toNat_natCast] at he
  exact he.not_ge (Nat.find_spec h)

/-- Splice a finite arrival to the lower barrier at the first entrance
to the upper one. -/
theorem time_split {x : ℕ} {y z : ℝ} (hyz : y ≤ z) (ht : F.tau y x ≠ ⊤) :
    F.tau z x ≠ ⊤ ∧
    (F.tau y x).toNat = (F.tau z x).toNat +
      (F.tau y (F.T^[(F.tau z x).toNat] x)).toNat := by
  have ha := F.first_time ht
  have hb : ¬ (F.tau z x = ⊤ ∨ ((F.tau y x).toNat : ℝ) < (F.tau z x).toNat) :=
    fun h => (F.late_iff.mp h _ le_rfl).not_ge (ha.trans hyz)
  push Not at hb
  refine ⟨hb.1,?_⟩
  let a := (F.tau y x).toNat
  let b := (F.tau z x).toNat
  have hab : b ≤ a := by exact_mod_cast hb.2
  have h : F.tau y (F.T^[b] x) = ↑(a-b) := by
    apply F.tau_eq_coe
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab]
      exact ha
    intro j hj
    rw [← Function.iterate_add_apply]
    have hj' : ((j+b : ℕ) : ℝ) < a := by exact_mod_cast (show j+b < a by omega)
    exact F.late_iff.mp (Or.inr hj') _ le_rfl
  change a = b + (F.tau y (F.T^[b] x)).toNat
  rw [h,ENat.toNat_natCast]; omega

/-- A fixed intermediate height M leaves a finite list of possible
entrances. Bound all their finite passage times at once. -/
theorem slow_subset (y : ℝ) {z M L : ℝ} (hm : y ≤ M) (hz : M ≤ z)
    (hL : 0 ≤ L) :
    F.hit z ⁻¹' F.slowLanding y (L + ∑ j ∈ range (⌊M⌋₊+1), ((F.tau y j).toNat : ℝ)) ⊆
      {x | F.tau M x = ⊤ ∨ L < ((F.tau M x).toNat : ℝ)} := by
  rintro x ⟨j,hj,hslow⟩
  by_contra! h
  have ht : F.tau M x ≠ ⊤ := fun e => h (Or.inl e)
  have hl : ((F.tau M x).toNat : ℝ) ≤ L := le_of_not_gt fun e => h (Or.inr e)
  obtain ⟨htz,he⟩ := F.time_split hz ht
  rw [hit, ite_eq_right htz] at hj
  cases hj
  let u := F.T^[(F.tau z x).toNat] x
  have hu : (F.tau M u).toNat ≤ (F.tau M x).toNat :=
    (Nat.le_add_left ..).trans he.ge
  have hy : F.tau y u ≠ ⊤ := by
    intro e
    change L + _ < ((F.tau y u).toNat : ℝ) at hslow
    rw [e,ENat.toNat_top,Nat.cast_zero] at hslow
    exact hslow.not_ge (by positivity)
  let v := F.T^[(F.tau M u).toNat] u
  have hv : v ∈ range (⌊M⌋₊+1) := mem_range.mpr (Nat.lt_succ_of_le
    (Nat.le_floor (F.first_time (F.time_split hm hy).1)))
  apply hslow.not_ge
  change ((F.tau y u).toNat : ℝ) ≤ _
  rw [(F.time_split hm hy).2,Nat.cast_add]
  exact add_le_add ((Nat.cast_le.mpr hu).trans hl)
    (single_le_sum (f := fun j => ((F.tau y j).toNat : ℝ)) (fun _ _ => by positivity) hv)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
