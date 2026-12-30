/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ShortenTests

/-!
# Exponential errors for the two terminal truncations
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Single-time estimate for R1. -/
theorem late_decrease (hF : F.Admissible) (hv : 0 < F.v) :
    ∃ c : ℝ, 0 < c ∧ ∀ i : ℕ, 0 < i → 2 * Real.log (2 * F.p) ≤ F.v * i →
      F.letters.real {J | F.idealDecrease i J ≤ Real.log (2 * F.p)} ≤ Real.exp (-(c * i)) := by
  have hq := F.log_q_pos hF
  obtain ⟨j,hj⟩ := F.exists_d_pos hF
  have hd : (0 : ℝ) < F.dstar := by
    exact_mod_cast lt_of_lt_of_le hj (le_sup (f := F.d) (mem_univ j))
  let r := F.v / (2 * Real.log F.q)
  have hr : 0 < r := by unfold r; positivity
  have he : 2 * r * Real.log F.q = F.v := by unfold r; field_simp
  refine ⟨2 * r^2 / (F.dstar : ℝ)^2, by positivity, ?_⟩
  intro i hi h
  have hs : {J | F.idealDecrease i J ≤ Real.log (2 * F.p)} ⊆
      {J | F.mu * i + r * i ≤ (F.expSum i J : ℝ)} := by
    intro J hJ
    change F.idealDecrease i J ≤ _ at hJ
    apply (mul_le_mul_iff_left₀ hq).mp
    unfold idealDecrease at hJ
    have he' := congrArg (fun u => u * (i : ℝ)) he
    unfold v at h he'
    linarith
  refine (measureReal_mono hs (μ := F.letters) (measure_ne_top _ _)).trans
    ((F.letters_expSum_gt_le i (r := r*i) (by positivity)).trans (le_of_eq ?_))
  congr 1
  field_simp

/-- R1, union over the possible violation times, retaining a factor n. -/
theorem late_violation_bound (hF : F.Admissible) (hv : 0 < F.v)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      F.letters.real (F.lateViolation ⌊δ * m⌋₊ n) ≤ n * Real.exp (-(c * m)) := by
  obtain ⟨c,hc,ht⟩ := F.late_decrease hF hv
  refine ⟨c * δ,by positivity,?_⟩
  have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2 * Real.log (2 * F.p) / (F.v * δ)))
  filter_upwards [hg] with m hm
  intro n
  let S := (range n).filter fun i => ⌊δ * m⌋₊ < i
  let E := fun i => {J | F.idealDecrease i J ≤ Real.log (2 * F.p)}
  have hs : F.lateViolation ⌊δ * m⌋₊ n ⊆ ⋃ i ∈ S, E i := by
    rintro J ⟨i,hi,hi',he⟩
    exact Set.mem_iUnion₂.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi',hi⟩,he⟩
  refine (measureReal_mono hs (μ := F.letters) (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _i ∈ S, Real.exp (-(c * δ * m)) := by
      refine sum_le_sum fun i hi => ?_
      have h1 := (mem_filter.mp hi).2
      have h2 : δ * m ≤ (i : ℝ) := (Nat.lt_of_floor_lt h1).le
      refine (ht i (by omega) ?_).trans (Real.exp_le_exp.mpr ?_)
      · have h3 := (div_le_iff₀ (mul_pos hv hδ)).mp hm
        linarith [mul_le_mul_of_nonneg_left h2 hv.le]
      · rw [mul_assoc]
        exact neg_le_neg (mul_le_mul_of_nonneg_left h2 hc.le)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_filter_le ..).trans_eq
        (card_range n))) (by positivity)

/-- R3, valid for any positive depth b with μb at least 2m. -/
theorem scarce_digits (hF : F.Admissible) :
    ∃ c : ℝ, 0 < c ∧ ∀ m b : ℕ, 0 < b → 2 * (m : ℝ) ≤ F.mu * b →
      F.letters.real {J | F.expSum b J < m} ≤ Real.exp (-(c * m)) := by
  have hu := F.mu_pos hF
  obtain ⟨j,hj⟩ := F.exists_d_pos hF
  have hd : (0 : ℝ) < F.dstar := by
    exact_mod_cast lt_of_lt_of_le hj (le_sup (f := F.d) (mem_univ j))
  refine ⟨F.mu / (F.dstar : ℝ)^2,by positivity,?_⟩
  intro m b hb hm
  have hs : {J | F.expSum b J < m} ⊆
      {J | (F.expSum b J : ℝ) ≤ F.mu * b - F.mu * b / 2} := by
    intro J hJ
    have h : (F.expSum b J : ℝ) < m := by exact_mod_cast (show F.expSum b J < m from hJ)
    change (F.expSum b J : ℝ) ≤ _
    linarith
  refine (measureReal_mono hs (μ := F.letters) (measure_ne_top _ _)).trans
    ((F.letters_expSum_lt_le b (r := F.mu * b / 2) (by positivity)).trans
      (Real.exp_le_exp.mpr ?_))
  field_simp
  linarith

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
