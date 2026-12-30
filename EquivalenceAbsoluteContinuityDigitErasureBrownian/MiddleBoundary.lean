/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ProjectedEstimate
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainFactor

/-!
# From the retained mark to a scaled prefix
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Omit windows that continue past the end of the retained word. -/
theorem middle_boundary {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (I : ℤ → Fin F.p)
    (w : Fin k → Fin F.p) :
    |F.middleMark k (F.reversedWindow n I) (some w) - F.prefixVec k n I (some w)| ≤ k := by
  simp only [middleMark,WithLp.ofLp_toLp,F.reversedWindow_string]
  let P (a : ℕ) := ∀ i : Fin k, I ((a:ℤ)+i.val) = w i
  let f (a : ℕ) : ℝ := if P a then 1 else 0
  have he : (listWordCount k (List.ofFn (F.windowZ n 0 I)) w : ℝ) =
      ∑ a ∈ range (n+1-k), f a := by
    have heq : listWordCount k (List.ofFn (F.windowZ n 0 I)) w =
        ((range (n+1-k)).filter P).card := by
      unfold listWordCount
      congr 1
      ext a
      simp only [mem_filter,mem_range,List.length_ofFn]
      by_cases ha : a+k ≤ n
      · have hlt (i : Fin k) : a+i.val < n := by omega
        simp [ha,show a < n+1-k by omega,show a < n+1 by omega,hlt,windowZ,P]
      · simp [ha,show ¬ a < n+1-k by omega]
    rw [heq,natCast_card_filter]
  have hs : n+1-k ≤ n := by omega
  have hc : ((Ico (n+1-k) n).card : ℝ) ≤ k := by
    rw [Nat.card_Ico]
    exact_mod_cast (show n - (n+1-k) ≤ k by omega)
  have htail : |∑ a ∈ Ico (n+1-k) n, f a| ≤ (k : ℝ) := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
      (g := fun _ => (1 : ℝ)) (fun i _ => ?_)).trans ?_)
    · unfold f; split <;> norm_num
    · simpa using hc
  have h2 : F.prefixVec k n I (some w) =
      (∑ a ∈ range n, f a) - n * ((F.p : ℝ) ^ k)⁻¹ := by
    simp [prefixVec,Yvec,sum_sub_distrib,f,P]
  rw [he,h2,← sum_range_add_sum_Ico f hs,mul_comm (((F.p : ℝ)^k)⁻¹),sub_sub_sub_cancel_right,
    sub_add_cancel_left,abs_neg]
  exact htail

/-- Scaling by the retained length leaves just the boundary error. -/
theorem middle_scaled {k : ℕ} (hk : 1 ≤ k) (hv : 0 < F.v) {n : ℕ} (hn : 0 < n)
    (Δ : ℝ) (I : ℤ → Fin F.p) :
    dist ((Real.sqrt Δ)⁻¹ • F.middleMark k (F.reversedWindow n I))
      ((Real.sqrt F.v * Real.sqrt n / Real.sqrt Δ) • F.scaledPrefix (F.scaleD k) n I) ≤
        (Fintype.card (Option (Fin k → Fin F.p)) : ℝ) * k / Real.sqrt Δ := by
  have hn' : 0 < Real.sqrt n := by positivity
  have hv' : 0 < Real.sqrt F.v := by positivity
  rw [dist_eq_norm,mul_div_assoc]
  refine (euclidean_le_oneNorm _).trans ((sum_le_sum (g := fun _ => k / Real.sqrt Δ) ?_).trans ?_)
  · intro o _
    simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,scaledPrefix,
      div_mul_eq_mul_div,mul_assoc, mul_div_cancel₀ _ hn'.ne']
    cases o with
    | none =>
      have he : F.middleMark k (F.reversedWindow n I) none =
          Real.sqrt F.v * (F.scaleD k none * F.prefixVec k n I none) := by
        simp only [middleMark,WithLp.ofLp_toLp,F.reversedWindow_sum,scaleD,
          prefixVec,Yvec,zero_add,Nat.cast_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
        rw [show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add hv,Real.rpow_one,
          ← Real.sqrt_eq_rpow]
        field_simp
      rw [he,← mul_div_assoc (Real.sqrt F.v),div_eq_inv_mul,sub_self,abs_zero]
      positivity
    | some w =>
      rw [scaleD,← mul_div_assoc (Real.sqrt F.v),← mul_assoc (Real.sqrt F.v),one_div,mul_inv_cancel₀ hv'.ne',
        one_mul,div_eq_inv_mul,← mul_sub,abs_mul,abs_of_nonneg (by positivity :
          0 ≤ (Real.sqrt Δ)⁻¹),div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (F.middle_boundary hk n I w) (by positivity)
  · simp [mul_div_assoc]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
