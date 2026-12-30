/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RecordTail

/-!
# A first deadline bound with a cubic logarithmic factor
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Probability of a missed deadline, including infinite first passage. -/
noncomputable def miss (X y L : ℝ) : ℝ :=
  (shell X).real {n | F.tau y n = ⊤ ∨ L < ((F.tau y n).toNat : ℝ)}

/-- Enlarging the time allowance can only decrease the exceptional probability. -/
theorem miss_anti {X y L M : ℝ} (hX : 1 ≤ X) (h : L ≤ M) :
    F.miss X y M ≤ F.miss X y L := by
  have := isProbabilityMeasure_shell hX
  exact measureReal_mono (fun _ he => Or.imp_right (lt_of_le_of_lt h) he)

/-- The record estimate before comparing different source shells, in log coordinates. -/
theorem rough_deadline (hF : F.Admissible) (hv : 0 < F.v) :
    ∃ A K d : ℝ, 0 < A ∧ 0 < K ∧ 0 < d ∧
      ∀ᶠ y : ℝ in atTop, ∀ R : ℝ, 2 ≤ R →
        F.miss (Real.exp R) y (A * R) ≤ K * R^3 * y ^ (-d) := by
  obtain ⟨a,b,d,ha,hb,_,hd,hbad⟩ := F.bad_records_rare hF hv
  obtain ⟨C,hC,hCb⟩ := F.abs_log_T_sub_le hF
  obtain ⟨Z,hZ⟩ := eventually_atTop.1 hbad
  have hp := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num : (1:ℝ) < 2) (neg_lt_zero.mpr hd))
  let A := 2 * (a/b)
  have hA : 0 < A := by unfold A; positivity
  let K := 6 * (1 + F.dstar : ℝ) * (4 + 8*C)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨A,K * (1+A)^3 / (1 - (2:ℝ)^(-d)),d,hA,by positivity,hd,?_⟩
  filter_upwards [eventually_ge_atTop Z, eventually_ge_atTop 2] with y hy hy2
  intro R hR
  let X := Real.exp R
  have hX : 3 ≤ X := by unfold X; linarith [Real.add_one_le_exp R]
  have hX1 : 1 ≤ X := by linarith
  have hP := isProbabilityMeasure_shell hX1
  have hs : {x : ℕ | X ≤ x ∧ (x : ℝ) < 2 * X} ∈ ae (shell X) :=
    (mem_ae_iff_prob_eq_one MeasurableSet.of_discrete).mpr (shell_support hX1)
  have hy0 : 0 < y := by linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*X/y) (by norm_num : (1:ℝ) < 2)
  let T := ⌊A * R⌋₊
  have hR0 : 0 < R := by linarith
  have hT : (T : ℝ) ≤ A * R := Nat.floor_le (by positivity)
  have hu := F.record_dyadic (a := a) (b := b) (T := T)
    (K := K * (1 + T : ℝ)^3) (by linarith : 2 ≤ X) hd (by positivity) hy0
    (fun z hz => F.record_shell_prob hF hC.le hCb (by linarith) (by linarith)
      T (hZ z (hy.trans hz))) n
  refine le_trans ?_ (hu.trans ?_)
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hs] with x hx
    intro he
    have hx0 := lt_of_lt_of_le (by linarith : 0 < X) hx.1
    have hl := Real.log_le_log hx0 hx.2.le
    rw [Real.log_mul (by norm_num) (by linarith : X ≠ 0), show Real.log X = R from
      Real.log_exp R] at hl
    have hu' : a/b * Real.log x ≤ A * R := by
      unfold A
      rw [mul_comm 2, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]) (by positivity)
    obtain ⟨t,ht,hr,hz,hm⟩ := F.find_bad_record hF ha hb (by linarith : 1 ≤ y) x
      (fun i hi => F.late_iff.mp he i (hi.trans hu'))
    have hz' : F.T^[t] x ≤ x := by
      by_cases h : t = 0
      · simp [h]
      · exact hm 0 (by omega)
    have hzx := (Nat.cast_le.mpr hz').trans hx.2.le
    exact ⟨_,hz.le,hzx.trans_lt ((div_lt_iff₀ hy0).mp hn),hzx,hr,t,
      Nat.le_floor (ht.trans hu'),rfl,hm⟩
  · rw [show K * (1+A)^3 / (1 - (2:ℝ)^(-d)) * R^3 =
        K * ((1+A)*R)^3 / (1 - (2:ℝ)^(-d)) by ring]
    have hle : 1 + (T : ℝ) ≤ (1+A)*R := by linarith
    gcongr

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
