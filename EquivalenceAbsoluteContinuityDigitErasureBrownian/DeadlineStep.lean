/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.DeadlineTransfer

/-!
# Comparing deadlines at two source sizes
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Exponential decay at the intermediate height pays for the logarithmic cost. -/
theorem cubic_decay {d : ℝ} (hd : 0 < d) (c : ℝ) :
    ∀ᶠ R : ℝ in atTop, R^3 * (Real.exp (R/2)) ^ (-d) ≤ R ^ (-c) := by
  have he := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).const_mul_left
    ((3+c)*2/d)).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [he,eventually_gt_atTop 0] with R h hR
  simp only [Real.norm_eq_abs,Real.rpow_one,one_mul,abs_of_pos hR] at h
  have h1 := (le_abs_self _).trans h
  rw [div_mul_eq_mul_div] at h1
  have h2 := (div_le_iff₀ hd).mp h1
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity), Real.log_pow,Real.log_rpow (Real.exp_pos _),Real.log_exp,Real.log_rpow hR]
  push_cast
  linarith

/-- The comparison at successive logarithmic scales, with one common entrance
barrier. Both sources use the entrance estimate with ε = 1/2. -/
theorem deadline_step {ν : ℝ → Measure Height} (hν : F.IsEntranceLimit ν)
    {A K d : ℝ} (hK : 0 < K) (hd : 0 < d)
    (hrough : ∀ᶠ y : ℝ in atTop, ∀ R : ℝ, 2 ≤ R →
        F.miss (Real.exp R) y (A * R) ≤ K * R^3 * y ^ (-d)) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ R : ℝ in atTop, ∀ y ≤ Real.exp (R/2),
      F.miss (Real.exp (2*R)) y (2*A * (2*R)) ≤
        F.miss (Real.exp R) y (2*A * R) + D * R ^ (-c) := by
  obtain ⟨c,C,hc,hC,h⟩ := hν.2 (1/2) (by norm_num) (by norm_num)
  refine ⟨c,8*K + 2*C,hc,by positivity,?_⟩
  have hlim : Tendsto (fun R : ℝ => Real.exp (R/2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
  filter_upwards [hlim.eventually hrough, cubic_decay hd c, eventually_ge_atTop 2]
    with R hr hd' hR
  intro y hy
  have h1 : 3 ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
  have h2 : 3 ≤ Real.exp (2*R) := by linarith [Real.add_one_le_exp (2*R)]
  have hz : 1 ≤ Real.exp (R/2) := by linarith [Real.add_one_le_exp (R/2)]
  have := (hν.1 _ hz).1
  have hh (S : ℝ) (hs : 3 ≤ Real.exp S) (hrs : R ≤ S) :
      tvSup ((shell (Real.exp S)).map (F.hit (Real.exp (R/2)))) (ν (Real.exp (R/2)))
        ≤ C * R ^ (-c) := by
    have hle : Real.exp (R/2) ≤ (Real.exp S) ^ ((1:ℝ)-1/2) := by
      rw [← Real.exp_mul,Real.exp_le_exp]
      linarith
    refine (h _ hs _ hz hle).trans ?_
    rw [Real.log_exp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hrs
      (neg_nonpos.mpr hc.le)) hC.le
  have h3 := F.transfer_miss (by linarith : 1 ≤ Real.exp (2*R)) (by linarith : 1 ≤ Real.exp R)
    (L := A * (2*R)) (M := 2*A*R) hy (ν (Real.exp (R/2)))
  rw [show A*(2*R) + 2*A*R = 2*A*(2*R) by ring] at h3
  refine h3.trans ?_
  linarith only [hh _ h2 (by linarith), hh _ h1 le_rfl, hr (2*R) (by linarith),
    mul_le_mul_of_nonneg_left hd' hK.le]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
