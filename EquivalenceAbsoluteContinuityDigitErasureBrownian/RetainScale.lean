/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkRenewal

/-!
# Length of the retained middle segment
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- The middle segment ends a power of the scale before the earliest
time in the band. Its initial index is the length of the short prefix. -/
noncomputable def middleLength (Δ : ℝ) (a : ℕ) : ℕ :=
  ⌈Δ/F.v - Real.sqrt Δ * Real.log Δ⌉₊ - ⌈Δ^((201:ℝ)/202)⌉₊ - a

theorem retained_scale (hv : 0 < F.v) :
    ∀ᶠ Δ : ℝ in atTop, ∀ a : ℕ, (a:ℝ) ≤ Real.sqrt Δ * Real.log Δ →
      let l := F.middleLength Δ a
      let D := Δ^((201:ℝ)/202)
      let W := Real.sqrt Δ * Real.log Δ
      a + l + ⌈D⌉₊ = ⌈Δ/F.v-W⌉₊ ∧
      Δ/(4*F.v) ≤ (l:ℝ) ∧ (l:ℝ) ≤ Δ/F.v ∧ Δ/F.v - (l:ℝ) ≤ 4*D ∧
      (∀ n ∈ F.timeBand Δ, a + l ≤ n ∧ (n:ℝ) - l ≤ 5*D) ∧
      ((F.timeBand Δ).card:ℝ) ≤ (2/F.v + 1)*Δ := by
  filter_upwards [local_margin (16*F.v) 1 (by positivity),walk_scale hv,
    F.retention_room hv,eventually_gt_atTop 1] with Δ hw hs hr hΔ
  intro a ha
  let D := Δ^((201:ℝ)/202)
  let W := Real.sqrt Δ * Real.log Δ
  let l := F.middleLength Δ a
  have h0 : 0 < Δ := by linarith
  have h1 : 1 ≤ W := hw.1
  have h2 : 16*W ≤ Δ/F.v := (le_div_iff₀ hv).mpr (by unfold W; linarith [hw.2])
  have hd : D ≤ Δ/F.v/2 := by
    have h := hs.1
    rw [← Real.rpow_mul_natCast h0.le,← Real.rpow_mul h0.le,← Real.rpow_add h0,
      show Δ/(2*F.v) = Δ/F.v/2 by ring] at h
    norm_num at h
    exact h
  have hw' : W ≤ D := by
    have h := hs.2
    rw [← Real.rpow_mul_natCast h0.le] at h
    apply le_trans (b := Δ^(((1:ℝ)/101)*(51:ℕ)))
    · unfold W at *
      linarith
    exact Real.rpow_le_rpow_of_exponent_le hΔ.le (by norm_num)
  have he : a + l + ⌈D⌉₊ = ⌈Δ/F.v-W⌉₊ := by
    have h := hr a ha
    unfold l middleLength D W
    omega
  have he' : (a:ℝ) + l + (⌈D⌉₊:ℝ) = (⌈Δ/F.v-W⌉₊:ℝ) := by exact_mod_cast he
  have h3 := Nat.le_ceil (Δ/F.v-W)
  have h4 := Nat.ceil_lt_add_one (show 0 ≤ Δ/F.v-W by linarith)
  have h5 := Nat.ceil_lt_add_one (show 0 ≤ D by linarith)
  change (a:ℝ) ≤ W at ha
  refine ⟨he,?_,?_,?_,?_,?_⟩
  · rw [show Δ/(4*F.v) = Δ/F.v/4 by ring]
    change _ ≤ (l:ℝ)
    linarith
  · change (l:ℝ) ≤ _
    linarith [Nat.le_ceil D]
  · change Δ/F.v - (l:ℝ) ≤ 4*D
    linarith
  · intro n hn
    have hn' : |(n:ℝ) - Δ/F.v| ≤ W := (F.mem_timeBand.mp hn).2
    have hn'' := abs_le.mp hn'
    have h6 : ⌈Δ/F.v-W⌉₊ ≤ n := Nat.ceil_le.mpr (by linarith)
    change a + l ≤ n ∧ (n:ℝ) - l ≤ 5*D
    exact ⟨by omega,by linarith⟩
  · have h : (F.timeBand Δ).card ≤ ⌊Δ/F.v+W⌋₊ + 1 :=
      (card_filter_le _ _).trans_eq (card_range _)
    apply le_trans (Nat.cast_le.mpr h)
    rw [Nat.cast_add,Nat.cast_one,add_mul,div_mul_eq_mul_div,mul_div_assoc]
    linarith [Nat.floor_le (show 0 ≤ Δ/F.v+W by linarith)]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
