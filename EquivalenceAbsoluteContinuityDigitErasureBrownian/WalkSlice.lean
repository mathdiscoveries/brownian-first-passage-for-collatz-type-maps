/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkShift
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ShellSlice

/-!
# Finite renewal sums and their averaging equation
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- A possible logarithmic increment of the descent. -/
noncomputable def branchStep (j : Fin F.p) : ℝ :=
  Real.log F.p - F.d j * Real.log F.q

/-- A translated test after n independent increments. -/
noncomputable def walkSlice (g : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ w : Fin n → Fin F.p, ((F.p:ℝ)^n)⁻¹ *
    g (x + ((n:ℝ)*Real.log F.p - F.wordSum w * Real.log F.q))

/-- Expected occupation in the half-open time interval [l,u). -/
noncomputable def walkWindow (g : ℝ → ℝ) (l u : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Ico l u, F.walkSlice g n x

theorem expSum_extend_eq {n : ℕ} (w : Fin n → Fin F.p) :
    F.expSum n (F.extendWord w) = F.wordSum w := by
  unfold expSum wordSum
  rw [← Fin.sum_univ_eq_sum_range]
  simp [extendWord]

theorem shellSlice_walk (Δ r : ℝ) (b n : ℕ) (J : ℕ → Fin F.p) :
    F.shellSlice Δ r b n J =
    F.walkSlice shellWeight (n-b) (F.idealDecrease b J - Δ - r) := by
  unfold shellSlice walkSlice
  refine sum_congr rfl fun w _ => ?_
  rw [idealDecrease,idealDecrease,F.expSum_extend_eq]
  congr 2
  ring

theorem walkSlice_succ (g : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    ∑ j, F.walkSlice g n (x + F.branchStep j) = F.p * F.walkSlice g (n+1) x := by
  have hp := F.p_pos_real
  unfold walkSlice
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin F.p)).sum_comp,
    Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp [wordSum,Fin.consEquiv,Fin.sum_univ_succ,branchStep,pow_succ]
  rw [show x + (Real.log F.p - F.d j * Real.log F.q) +
      (n * Real.log F.p - (∑ i, (F.d (w i):ℝ)) * Real.log F.q) =
      x + ((n+1) * Real.log F.p -
        (F.d j + ∑ i, (F.d (w i):ℝ)) * Real.log F.q) by ring]
  field_simp

/-- The defect of the finite renewal sum contains only boundary terms. -/
theorem walkWindow_defect (g : ℝ → ℝ) {l u : ℕ} (h : l ≤ u) (x : ℝ) :
    walkDefect F.branchStep (F.walkWindow g l u) x =
      F.p * (F.walkSlice g u x - F.walkSlice g l x) := by
  unfold walkDefect walkWindow
  simp only [← sum_sub_distrib]
  rw [sum_comm,← sum_Ico_sub (fun n => F.walkSlice g n x) h,Finset.mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_sub_distrib,F.walkSlice_succ]
  simp [mul_sub]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
