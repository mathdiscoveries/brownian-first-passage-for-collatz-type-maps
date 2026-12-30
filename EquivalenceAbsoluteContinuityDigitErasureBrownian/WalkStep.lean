/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkSmall
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkLinear
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkRate

/-!
# Interpolation of the cumulative renewal function
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Test for crossing a fixed level. -/
noncomputable def above (t : ℝ) : ℝ := if 0 ≤ t then 1 else 0

/-- Test for the part of a crossing count lost on raising the level by z. -/
noncomputable def cell (z t : ℝ) : ℝ := above t - above (t-z)

theorem above_mono (l u : ℕ) : Monotone (F.walkWindow above l u) := by
  intro x y h
  unfold walkWindow walkSlice
  refine sum_le_sum fun n _ => sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold above
  split <;> split <;> linarith

theorem window_cell (z : ℝ) (l u : ℕ) (x : ℝ) :
    F.walkWindow (cell z) l u (x+z) =
      F.walkWindow above l u (x+z) - F.walkWindow above l u x := by
  simp only [walkWindow,walkSlice,cell,mul_sub,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => sum_congr rfl fun w _ => ?_
  rw [add_right_comm x z,add_sub_cancel_right]

/-- The narrow cell estimate applies directly to the discrete derivative
of the cumulative occupation count. -/
theorem interpolate_window (hF : F.Admissible) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ P : ℝ in atTop, ∀ l u : ℕ,
    l ≤ u → P^100 * P^((1:ℝ)/2) ≤ (l:ℝ) → (u:ℝ)-l ≤ P^51 →
    ∀ x : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |y| ≤ P/2 →
    |F.walkWindow above l u (x+y) - F.walkWindow above l u x - y*M| ≤ P^(-e)*(M+1) := by
  obtain ⟨e,he,hs⟩ := F.small_period hF
  obtain ⟨C,hC,h⟩ := F.window_shift hF
  have hq := F.log_q_pos hF
  refine ⟨e,he,?_⟩
  filter_upwards [hs,eventually_ge_atTop 4,eventually_ge_atTop C,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).eventually (eventually_ge_atTop (C^2)),
    (tendsto_rpow_neg_atTop he).eventually (ge_mem_nhds hq)]
    with P hP h4 hC' hC2 hq'
  obtain ⟨z,hz,hz',hp⟩ := hP
  have h0 : 0 < P := by linarith
  have hzz : 0 < z := lt_of_lt_of_le (by positivity) hz
  intro l u hlu hl hu x
  have h1 : C * P^50 ≤ Real.sqrt l := by
    apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ hl
    rw [mul_pow,← pow_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hC2 (by positivity)
  have h2 : ∀ t, |cell z t| ≤ 1 := by
    intro t
    unfold cell above
    split <;> split <;> norm_num
  have h3 : ∀ t, cell z t ≠ 0 → 0 ≤ t ∧ t < Real.log F.q := by
    intro t ht
    have := hz'.trans hq'
    unfold cell above at ht
    split at ht <;> split at ht <;> norm_num at ht
    all_goals constructor <;> linarith
  have hh := hp _ (h P h4 hC' l u hlu h1 hu _ h2 h3)
  let U := F.walkWindow above l u
  have hm := F.above_mono l u
  have hn : 0 ≤ (U (x+z) - U x)/z :=
    div_nonneg (sub_nonneg.mpr (hm (by linarith))) hzz.le
  refine ⟨_,hn,fun y hy => (mesh_interpolate hm h4 hz ?_ x y hy).trans
    (mul_le_mul_of_nonneg_right hz' (by linarith))⟩
  intro t
  simpa only [F.window_cell] using hh (t+z)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
