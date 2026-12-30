/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.DeadlineScales

/-!
# The uniform deadline and cemetery bound given an entrance family
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Apply the halving argument with the cutoff determined by the barrier. -/
theorem eventual_deadline (hF : F.Admissible) (hv : 0 < F.v)
    {ν : ℝ → Measure Height} (hν : F.IsEntranceLimit ν) :
    ∃ A C e : ℝ, 0 < A ∧ 0 < C ∧ 0 < e ∧
      ∀ᶠ y : ℝ in atTop, ∀ X ≥ y, F.miss X y (A * Real.log (2 * X)) ≤ C * y ^ (-e) := by
  obtain ⟨A,K,d,hA,hK,hd,hr⟩ := F.rough_deadline hF hv
  obtain ⟨c,D,hc,hD,hs⟩ := F.deadline_step hν hK hd hr
  obtain ⟨R₀,h₀⟩ := eventually_atTop.1 hs
  let E := D/(1-(2:ℝ)^(-c))
  have hE : 0 < E := div_pos hD (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num : (1:ℝ) < 2) (neg_lt_zero.mpr hc)))
  let e := min (d/2) (d/6*c)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  refine ⟨2*A,8*K+E,e,by positivity,by positivity,he,?_⟩
  have hp : 0 < d/6 := by positivity
  have hl := ((isLittleO_log_rpow_atTop hp).const_mul_left (2:ℝ)).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [hr,hl,eventually_ge_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop 2,
    (tendsto_rpow_atTop hp).eventually_ge_atTop R₀] with y hb hlog hy hly hR₀
  have hy0 := zero_lt_one.trans_le hy
  have hlog' : 2 * Real.log y ≤ y ^ (d/6) := by
    simp only [Real.norm_eq_abs,one_mul,abs_of_pos (Real.rpow_pos_of_pos hy0 (d/6))] at hlog
    exact (le_abs_self _).trans hlog
  intro X hX
  let f := fun R : ℝ => F.miss (Real.exp R) y (2*A*R)
  have hLX := hly.trans (Real.log_le_log hy0 hX)
  have hX0 := hy0.trans_le hX
  have hu := halve_scales (r := y^(d/6)) (P := 8*K * y ^ (-(d/2))) (by linarith) hc hD f
    (fun R hR h => F.base_miss hA hK hy0 hR h (hb R hR))
    (fun R hR => h₀ R (hR₀.trans hR) y ((Real.log_le_iff_le_exp hy0).mp (by linarith))) hLX
  unfold f at hu
  rw [Real.exp_log hX0, ← Real.rpow_mul hy0.le, mul_neg] at hu
  refine (F.miss_anti (hy.trans hX) (mul_le_mul_of_nonneg_left
    (Real.log_le_log hX0 (by linarith : X ≤ 2 * X)) (by positivity : 0 ≤ 2*A))).trans
      (hu.trans ?_)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hy (neg_le_neg (min_le_left _ _))) (by positivity))
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (neg_le_neg (min_le_right _ _))) hE.le)

/-- Lemma 18 for each entrance family. The only input from the passage
comparison is the convergence rate already in the entrance property. -/
theorem deadline_of_entrance (hF : F.Admissible) (hv : 0 < F.v)
    {ν : ℝ → Measure Height} (hν : F.IsEntranceLimit ν) : F.Deadline ν := by
  obtain ⟨A,C,e,hA,hC,he,h⟩ := F.eventual_deadline hF hv hν
  obtain ⟨Y,hb⟩ := eventually_atTop.1 h
  refine F.deadline_of_shell hν hA (lt_of_lt_of_le hC (le_max_left C (Y^e))) he ?_
  intro X y hX hy hyX
  have hy0 := zero_lt_one.trans_le hy
  rcases le_total Y y with h | h
  · exact ((hb y h) X hyX).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have := isProbabilityMeasure_shell (by linarith : 1 ≤ X)
  refine le_trans measureReal_le_one ?_
  rw [Real.rpow_neg hy0.le, ← div_eq_mul_inv]
  exact (one_le_div (by positivity)).mpr ((Real.rpow_le_rpow hy0.le h he.le).trans
    (le_max_right _ _))

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
