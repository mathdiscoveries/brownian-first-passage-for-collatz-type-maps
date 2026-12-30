/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkStep
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrating cell counts over the source shell
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- The cell test at `log u` is interval integrable for
`u` in the source interval scaled to `[1, 2]`. -/
theorem cell_integrable (t : ℝ) :
    IntervalIntegrable (fun u => cell (Real.log u) t) volume 1 2 := by
  apply MonotoneOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
  intro u hu v _ huv
  dsimp only
  have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one hu.1) huv
  unfold cell above
  split_ifs <;> linarith

/-- Recover the exponential weight with the correct endpoint conventions. -/
theorem cell_integral (t : ℝ) :
    shellWeight t = 2 * cell (Real.log 2) t - ∫ u in (1:ℝ)..2, cell (Real.log u) t := by
  have h12 : (1:ℝ) ≤ 2 := by norm_num
  by_cases ht : 0 ≤ t
  · by_cases hl : t < Real.log 2
    · have he : Real.exp t ∈ Set.Icc (1:ℝ) 2 :=
        ⟨Real.one_le_exp_iff.mpr ht,((Real.lt_log_iff_exp_lt (by norm_num)).mp hl).le⟩
      have h : (∫ u in (1:ℝ)..2, above (t - Real.log u)) = Real.exp t - 1 := by
        trans ∫ u in (1:ℝ)..2, Set.indicator {x | x ≤ Real.exp t} (fun _ => (1:ℝ)) u
        · apply intervalIntegral.integral_congr
          rw [Set.uIcc_of_le h12]
          intro u hu
          simp [above,sub_nonneg,Real.log_le_iff_le_exp (by linarith [hu.1] : 0 < u),
            Set.indicator]
        rw [intervalIntegral.integral_indicator he,intervalIntegral.integral_const]
        simp
      have ha : IntervalIntegrable (fun u => above (t-Real.log u)) volume 1 2 := by
        apply AntitoneOn.intervalIntegrable
        rw [Set.uIcc_of_le h12]
        intro u hu v _ huv
        dsimp only
        have := Real.log_le_log (lt_of_lt_of_le zero_lt_one hu.1) huv
        unfold above
        split_ifs <;> linarith
      unfold cell
      rw [intervalIntegral.integral_sub intervalIntegrable_const ha,h,
        intervalIntegral.integral_const]
      simp [shellWeight,ht,hl,above,not_le.mpr hl,sub_nonneg]
    · have h : ∀ u ∈ Set.Icc (1:ℝ) 2, cell (Real.log u) t = 0 := by
        intro u hu
        have := (Real.log_le_log (lt_of_lt_of_le zero_lt_one hu.1) hu.2).trans (le_of_not_gt hl)
        simp [cell,above,sub_nonneg,ht,this]
      rw [h 2 ⟨h12,le_rfl⟩,intervalIntegral.integral_congr (g := fun _ => (0:ℝ))
        (by rw [Set.uIcc_of_le h12]; exact fun u hu => h u hu)]
      simp [shellWeight,hl]
  · have h : ∀ u ∈ Set.Icc (1:ℝ) 2, cell (Real.log u) t = 0 := by
      intro u hu
      have := Real.log_nonneg hu.1
      simp [cell,above,ht,show ¬ 0 ≤ t-Real.log u by linarith]
    rw [h 2 ⟨h12,le_rfl⟩,intervalIntegral.integral_congr (g := fun _ => (0:ℝ))
      (by rw [Set.uIcc_of_le h12]; exact fun u hu => h u hu)]
    simp [shellWeight,ht]

theorem interval_finite {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume 1 2) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume 1 2 := by
  simpa only [← show (∑ i ∈ s, f i) = fun u => ∑ i ∈ s, f i u by
    funext u; rw [Finset.sum_apply]] using IntervalIntegrable.sum s h

theorem walkSlice_cell_integrable (n : ℕ) (x : ℝ) :
    IntervalIntegrable (fun u => F.walkSlice (cell (Real.log u)) n x) volume 1 2 := by
  unfold walkSlice
  exact interval_finite univ (fun (w : Fin n → Fin F.p) u =>
    ((F.p:ℝ)^n)⁻¹ * cell (Real.log u) (x + (n*Real.log F.p - F.wordSum w * Real.log F.q)))
    (fun _ _ => (cell_integrable _).const_mul _)

theorem walkWindow_cell_integrable (l r : ℕ) (x : ℝ) :
    IntervalIntegrable (fun u => F.walkWindow (cell (Real.log u)) l r x) volume 1 2 := by
  unfold walkWindow
  exact interval_finite (Ico l r) (fun n u => F.walkSlice (cell (Real.log u)) n x)
    fun n _ => F.walkSlice_cell_integrable n x

theorem window_integral (l r : ℕ) (x : ℝ) :
    F.walkWindow shellWeight l r x = 2 * F.walkWindow (cell (Real.log 2)) l r x -
      ∫ u in (1:ℝ)..2, F.walkWindow (cell (Real.log u)) l r x := by
  unfold walkWindow
  rw [intervalIntegral.integral_finsetSum (f := fun n u => F.walkSlice (cell (Real.log u)) n x)
    (fun n _ => F.walkSlice_cell_integrable n x),Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold walkSlice
  rw [intervalIntegral.integral_finsetSum (f := fun (w : Fin n → Fin F.p) u =>
      ((F.p:ℝ)^n)⁻¹ * cell (Real.log u) (x + (n*Real.log F.p - F.wordSum w * Real.log F.q)))
    (fun _ _ => (cell_integrable _).const_mul _),Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [cell_integral,intervalIntegral.integral_const_mul]
  ring

theorem window_shell_bound {l r : ℕ} {x M E : ℝ}
    (h : ∀ a : ℝ, 0 ≤ a → a ≤ Real.log 2 →
      |F.walkWindow above l r (x + -a) - F.walkWindow above l r x - -a*M| ≤ E) :
    |F.walkWindow shellWeight l r x - M| ≤ 3*E := by
  have he (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ Real.log 2) :
      |F.walkWindow (cell a) l r x - a*M| ≤ E := by
    have hc := F.window_cell a l r (x + -a)
    rw [neg_add_cancel_right] at hc
    rw [hc,← abs_neg,show -(F.walkWindow above l r x -
      F.walkWindow above l r (x + -a) - a*M) =
      F.walkWindow above l r (x + -a) - F.walkWindow above l r x - -a*M by ring]
    exact h a ha ha'
  have h12 : (1:ℝ) ≤ 2 := by norm_num
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1:ℝ)) (b := 2)
    (f := fun u => F.walkWindow (cell (Real.log u)) l r x - Real.log u*M) (C := E)
    (by
      rw [Set.uIoc_of_le h12]
      intro u hu
      rw [Real.norm_eq_abs]
      exact he _ (Real.log_nonneg hu.1.le) (Real.log_le_log (by linarith [hu.1]) hu.2))
  rw [Real.norm_eq_abs,intervalIntegral.integral_sub (F.walkWindow_cell_integrable l r x)
    (intervalIntegral.intervalIntegrable_log'.mul_const M),intervalIntegral.integral_mul_const,integral_log,
    Real.log_one] at hi
  norm_num at hi
  have ha := he _ (Real.log_nonneg h12) le_rfl
  rw [F.window_integral]
  rw [abs_le] at hi ha ⊢
  constructor <;> linarith

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
