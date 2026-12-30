/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkStep

/-!
# Normalization by the net crossing count
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
theorem sum_branchStep : ∑ j, F.branchStep j = F.p * F.v := by
  have hp := F.p_pos_real
  simp [branchStep,v,mu,sum_sub_distrib,← Finset.sum_mul]
  field_simp

/-- Identify the slope by summing the increments at the branch displacements.
Their sum telescopes in time, giving the net crossing at the endpoints. -/
theorem window_flux {l u : ℕ} (hlu : l ≤ u) {x M E : ℝ}
    (h : ∀ i, |F.walkWindow above l u (x+F.branchStep i) -
        F.walkWindow above l u x - F.branchStep i*M| ≤ E) :
    |F.walkSlice above u x - F.walkSlice above l x - F.v*M| ≤ E := by
  have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun i _ => h i)
  rw [sum_sub_distrib,← Finset.sum_mul,F.sum_branchStep,
    show (∑ j, (F.walkWindow above l u (x+F.branchStep j) -
      F.walkWindow above l u x)) = _ from F.walkWindow_defect above hlu x,
    mul_assoc,← mul_sub,abs_mul,abs_of_pos F.p_pos_real,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact (mul_le_mul_iff_right₀ F.p_pos_real).mp hh

/-- The error from interpolation is proportional to the unknown slope.
Absorb it before estimating arbitrary intervals in the source shell. -/
theorem flux_normalize {v M E D a b : ℝ} (hv : 0 < v) (hm : 0 ≤ M)
    (he : 0 ≤ E) (he' : E ≤ v/2) (he1 : E ≤ 1)
    (hd' : D ≤ 1)
    (h : |a - b - v*M| ≤ E*(M+1)) (ha : |a-1| ≤ D) (hb : |b| ≤ D) :
    M ≤ 8/v ∧ |M - 1/v| ≤ (E*(8/v+1)+2*D)/v := by
  rw [abs_le] at h ha hb
  have hM : M ≤ 8/v := (le_div_iff₀ hv).mpr (by
    linarith [mul_le_mul_of_nonneg_right he' hm])
  refine ⟨hM,?_⟩
  rw [abs_le,neg_div',div_le_iff₀ hv,le_div_iff₀ hv]
  have := mul_le_mul_of_nonneg_left hM he
  rw [sub_mul,div_mul_cancel₀ _ hv.ne']
  constructor <;> linarith

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
