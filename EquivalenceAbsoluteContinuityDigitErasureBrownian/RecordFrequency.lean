/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RecordDeviation

/-!
# A power bound for exceptional records on each large shell
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Convert the two exponential errors into a common power of the source size. -/
theorem record_errors {a K D X : ℝ} {n : ℕ} (hX : 1 < X)
    (hK : 0 < K) (hD : 0 < D) (ha : 0 < a)
    (hpa : a * Real.log F.p ≤ 1/2)
    (hl : a * Real.log X / 2 ≤ n) (hu : (n : ℝ) ≤ a * Real.log X) :
    Real.exp (-2 * (K * n) ^ 2 / (n * D ^ 2)) + 2 * (F.p : ℝ) ^ n / X ≤
      3 * X ^ (-min (1/2 : ℝ) (K ^ 2 * a / D ^ 2)) := by
  have hL := Real.log_pos hX
  have hX0 := zero_lt_one.trans hX
  have hn : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hl
  have hp := F.p_pos_real
  have hp1 : 1 < (F.p : ℝ) := by have := F.hp; exact_mod_cast (show 1 < F.p by omega)
  let d := min (1/2 : ℝ) (K ^ 2 * a / D ^ 2)
  have h1 : Real.exp (-2 * (K * n) ^ 2 / (n * D ^ 2)) ≤ X ^ (-d) := by
    rw [Real.rpow_def_of_pos hX0, Real.exp_le_exp]
    calc
      _ = -(K ^ 2 * (2 * n) / D ^ 2) := by field_simp
      _ ≤ -(K ^ 2 * (a * Real.log X) / D ^ 2) := by
        gcongr -(_ * ?_ / _)
        linarith
      _ = Real.log X * (-(K ^ 2 * a / D ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (neg_le_neg (min_le_right _ _)) hL.le
  have h2 : (F.p : ℝ) ^ n / X ≤ X ^ (-d) := by
    rw [div_le_iff₀ hX0, ← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) hX0.ne', Real.log_pow, Real.log_rpow hX0]
    have hlp := Real.log_pos hp1
    have hd : d ≤ 1/2 := min_le_left _ _
    nlinarith only [mul_le_mul_of_nonneg_right hu hlp.le,
      mul_le_mul_of_nonneg_right hpa hL.le, mul_le_mul_of_nonneg_right hd hL.le]
  rw [mul_div_assoc 2]
  change _ ≤ 3 * X ^ (-d)
  linarith

/-- First estimate of Lemma 18, in the shell probability normalization. -/
theorem bad_records_rare (hF : F.Admissible) (hv : 0 < F.v) :
    ∃ a b d : ℝ, 0 < a ∧ 0 < b ∧ b < 1 ∧ 0 < d ∧
      ∀ᶠ X : ℝ in atTop, (shell X).real (F.badRecords a b) ≤ 3 * X ^ (-d) := by
  obtain ⟨C,hC,hCb⟩ := F.abs_log_T_sub_le hF
  have hp : 1 < (F.p : ℝ) := by have := F.hp; exact_mod_cast (show 1 < F.p by omega)
  have hlp := Real.log_pos hp
  have hlq := F.log_q_pos hF
  obtain ⟨j,hj⟩ := F.exists_d_pos hF
  have hd : (0 : ℝ) < F.dstar := by
    exact_mod_cast lt_of_lt_of_le hj (le_sup (f := F.d) (mem_univ j))
  let a := 1 / (2 * Real.log F.p)
  let b := min (1/2 : ℝ) (a * F.v / 8)
  let K := F.v / (4 * Real.log F.q)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hb1 : b < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hK : 0 < K := by unfold K; positivity
  have hpa : a * Real.log F.p ≤ 1/2 := by unfold a; field_simp; exact le_rfl
  refine ⟨a,b,min (1/2) (K^2*a/(F.dstar : ℝ)^2),ha,hb,hb1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (2/a)), (tendsto_rpow_atTop (sub_pos.mpr hb1)).eventually
    (eventually_ge_atTop (C/(F.v/4)))] with X hX hL hcost
  have hX1 : 1 < X := by linarith
  have hX0 := zero_lt_one.trans hX1
  have hl := Real.log_pos hX1
  let n := ⌊a * Real.log X⌋₊
  have hu : (n : ℝ) ≤ a * Real.log X := Nat.floor_le (by positivity)
  have hn : a * Real.log X / 2 ≤ n := by
    have := (div_le_iff₀ ha).mp hL
    have : a * Real.log X < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hdrop : b * Real.log (2 * X) ≤ n * F.v / 2 := by
    rw [Real.log_mul (by norm_num) hX0.ne']
    have hb' : b ≤ a * F.v / 8 := min_le_right _ _
    nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hX) hb.le,
      mul_le_mul_of_nonneg_right hb' hl.le, mul_le_mul_of_nonneg_right hn hv.le]
  have hs : {x : ℕ | X ≤ x ∧ (x : ℝ) < 2 * X} ∈ ae (shell X) := by
    have := isProbabilityMeasure_shell hX1.le
    exact (mem_ae_iff_prob_eq_one MeasurableSet.of_discrete).mpr (shell_support hX1.le)
  have := isProbabilityMeasure_shell hX1.le
  refine le_trans ?_ ((F.shell_sum_upper hF hX n (r := K * n) (by positivity)).trans
    (F.record_errors hX1 hK hd ha hpa hn hu))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hs] with x hx
  exact fun hx' => F.bad_record_deviation hF hC.le ha hb hb1 hCb hX1 hx' hx.1 hx.2 hu
    ((div_le_iff₀ (by positivity)).mpr (by
      rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hcost)) hdrop

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
