/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.OneDigitRange
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Lemma6

/-!
# Truncating the integer numerator in the first block of Lemma 7
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Approximate the exponent path by a line with positive slack in the slope.
The logarithmic displacement gives the desired failure probability for each prefix. -/
theorem prefix_bound (hF : F.Admissible) {δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ℓ b : ℕ), 1 ≤ ℓ →
      F.letters.real {J | ∃ i < b, (F.mu + δ) * i + K * Real.log ℓ < F.expSum i J}
        ≤ b * (ℓ : ℝ) ^ (-A) := by
  obtain ⟨j, hj⟩ := F.exists_d_pos hF
  have hd : (0 : ℝ) < F.dstar := by
    exact_mod_cast hj.trans_le (le_sup (f := F.d) (mem_univ j))
  let K := A * (F.dstar : ℝ) ^ 2 / δ
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, fun ℓ b hℓ => ?_⟩
  have h1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hl := Real.log_nonneg h1
  let S := fun i : ℕ => {J | (F.mu + δ) * i + K * Real.log ℓ < F.expSum i J}
  have hS : ∀ i : ℕ, F.letters.real (S i) ≤ (ℓ : ℝ) ^ (-A) := by
    intro i
    by_cases hi : i = 0
    · subst i
      have : S 0 = ∅ := by
        ext J
        simp [S, expSum, not_lt, mul_nonneg hK.le hl]
      rw [this, measureReal_empty]
      positivity
    have hi' : (0 : ℝ) < i := by positivity
    let r := δ * i + K * Real.log ℓ
    have hr : 0 ≤ r := by unfold r; positivity
    refine le_trans (measureReal_mono (μ := F.letters) ?_) ((F.letters_expSum_gt_le i hr).trans ?_)
    · intro J hJ
      change (F.mu + δ) * i + K * Real.log ℓ < F.expSum i J at hJ
      change F.mu * i + r ≤ (F.expSum i J : ℝ)
      unfold r
      linarith
    rw [neg_mul, neg_div]
    apply exp_neg_le_rpow_neg (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have he : K * δ = A * (F.dstar : ℝ) ^ 2 := div_mul_cancel₀ _ hδ.ne'
    calc
      _ = K * δ * (Real.log ℓ * i) := by rw [he]; ring
      _ ≤ 2 * r ^ 2 := by
        unfold r
        nlinarith [sq_nonneg (δ * (i : ℝ) - K * Real.log ℓ),
          sq_nonneg (δ * (i : ℝ)), sq_nonneg (K * Real.log ℓ)]
  have e : {J | ∃ i < b, (F.mu + δ) * i + K * Real.log ℓ < F.expSum i J} =
      ⋃ i ∈ range b, S i := by ext; simp [S]
  rw [e]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  simpa using (sum_le_sum (s := range b) fun i _ => hS i)

open Classical in
/-- Restrict a marked character to one exact mark and pass to the uniform finite word law. -/
theorem character_indicator {k c L : ℕ} {ξ : ℤ} (m : Marks F.p k) {C : ℝ}
    (h : ∀ f : Marks F.p k → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      ‖∫ J, f (F.marks k 0 c 1 J) * charAt F.q L ξ (F.offset c J) ∂F.letters‖ ≤ C) :
    ‖((F.p : ℂ) ^ c)⁻¹ * ∑ w : Fin c → Fin F.p,
      (if F.marks k 0 c 1 (F.extendWord w) = m then
        charAt F.q L ξ (F.offset c (F.extendWord w)) else 0)‖ ≤ C := by
  let f : Marks F.p k → ℂ := fun x => if x = m then 1 else 0
  let g := fun J => f (F.marks k 0 c 1 J) * charAt F.q L ξ (F.offset c J)
  have h1 : ‖∫ J, g J ∂F.letters‖ ≤ C := h f (by intro x; unfold f; split <;> simp)
  have e : ∀ J, g J = g (F.extendWord fun i : Fin c => J i) := by
    intro J
    have hh := F.extendWord_restrict (n := c) J
    unfold g
    rw [F.marks_congr k 0 1 hh, F.offset_congr hh]
  rw [integral_congr_ae (ae_of_all _ e),
    F.integral_comp_restrict c (fun w => g (F.extendWord w)), Complex.real_smul] at h1
  simpa [g, f, ite_mul] using h1

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
