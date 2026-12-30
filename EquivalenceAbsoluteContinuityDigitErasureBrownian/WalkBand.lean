/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkScale

/-!
# Reindexing the local time window
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Remove the fixed prefix by reindexing the time sum. -/
theorem walk_band {Δ W : ℝ} (hv : 0 < F.v) 
    (hw : W = Real.sqrt Δ * Real.log Δ) (h1 : 1 ≤ W) (h2 : W*(4*F.v) ≤ Δ)
    (b : ℕ) (hbl : b < ⌈Δ/F.v-W⌉₊) :
    ∃ l u : ℕ, 0 < l ∧ l ≤ u ∧
    l = ⌈Δ/F.v-W⌉₊-b ∧ (u:ℝ) ≤ 2/F.v * Δ ∧ (u:ℝ)-l ≤ 3*W ∧
    (l:ℝ)+b ≤ Δ/F.v-W+1 ∧ Δ/F.v+W ≤ (u:ℝ)+b ∧
    ∀ r J, (∑ n ∈ F.timeBand Δ, F.shellSlice Δ r b n J) =
      F.walkWindow shellWeight l u (F.idealDecrease b J - Δ - r) := by
  let L := ⌈Δ/F.v-W⌉₊
  let U := ⌊Δ/F.v+W⌋₊+1
  have hd : 4*W ≤ Δ/F.v := (le_div_iff₀ hv).mpr (by linarith)
  have hl : Δ/F.v-W ≤ (L:ℝ) := Nat.le_ceil _
  have hl' : (L:ℝ) < Δ/F.v-W+1 := Nat.ceil_lt_add_one (by linarith)
  have hu : Δ/F.v+W < (U:ℝ) := by
    unfold U
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hu' : (U:ℝ) ≤ Δ/F.v+W+1 := by
    unfold U
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by linarith)) _
  have hlu : L ≤ U := by exact_mod_cast (show (L:ℝ) ≤ U by linarith)
  refine ⟨L-b,U-b,by omega,by omega,rfl,?_⟩
  rw [Nat.cast_sub hbl.le,Nat.cast_sub (hbl.le.trans hlu)]
  refine ⟨?_,by linarith,by linarith,by linarith,?_⟩
  · rw [div_mul_eq_mul_div,mul_div_assoc]
    linarith
  intro r J
  have mem (n : ℕ) : n ∈ F.timeBand Δ ↔ L ≤ n ∧ n < U := by
    rw [F.mem_timeBand,← hw,abs_le]
    have e1 : L ≤ n ↔ Δ/F.v-W ≤ (n:ℝ) := Nat.ceil_le
    have e2 : n < U ↔ (n:ℝ) ≤ Δ/F.v+W :=
      Nat.lt_succ_iff.trans (Nat.le_floor_iff (by linarith))
    rw [e1,e2]
    constructor
    · rintro ⟨_,h,h'⟩
      constructor <;> linarith
    · rintro ⟨h,h'⟩
      have := e1.mpr h
      exact ⟨by omega,by linarith,by linarith⟩
  unfold walkWindow
  refine sum_bij (fun n _ => n-b) ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem] at hn
    rw [mem_Ico]
    omega
  · intro n hn n' hn' he
    rw [mem] at hn hn'
    omega
  · intro n hn
    rw [mem_Ico] at hn
    exact ⟨n+b,(mem _).mpr (by omega),by omega⟩
  · exact fun n _ => F.shellSlice_walk Δ r b n J

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
