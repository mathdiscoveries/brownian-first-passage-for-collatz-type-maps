/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainSplit

/-!
# Uniform factorization for middle-word tests
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- The shortened inverse sum tested on the middle segment. -/
noncomputable def middleBand (R Δ : ℝ) (m d a l : ℕ) (A : Set Height)
    (g : (Fin l → Fin F.p) → ℕ → ℝ) : ℝ :=
  let Y := Real.exp (R-Δ)
  ∑ n ∈ F.timeBand Δ, F.bandForm (F.heightBand Y A) n
    (F.frontTest (Real.exp R) Y n d (fun V => g (F.middleWord a l V)))
    (fun _ => m) (F.offset a)

/-- Summing over times gives the renewal density pointwise on the retained word. -/
theorem middleBand_eq (R Δ : ℝ) (m d a l : ℕ) (hd : d ≤ a)
    (hn : ∀ n ∈ F.timeBand Δ, a+l ≤ n) (A : Set Height)
    (g : (Fin l → Fin F.p) → ℕ → ℝ) :
    let Y := Real.exp (R-Δ)
    F.middleBand R Δ m d a l A g =
      ∑ u : Fin a → Fin F.p, ∑ y ∈ F.heightBand Y A,
        F.prefixWeight Y m d a y (F.extendWord u) * (((F.p:ℝ)^l)⁻¹ *
          ∑ w, g w y * F.middleDensity Δ (Real.log (Y/y)) a l (F.extendWord u) w) := by
  intro Y
  have hl : Real.log (Real.exp R / Y) = Δ := by
    unfold Y
    rw [← Real.exp_sub,Real.log_exp]
    ring
  calc
    _ = ∑ n ∈ F.timeBand Δ, ∑ u : Fin a → Fin F.p, ∑ y ∈ F.heightBand Y A,
        F.prefixWeight Y m d a y (F.extendWord u) * (((F.p:ℝ)^l)⁻¹ *
          ∑ w, g w y * F.shellSlice Δ (Real.log (Y/y)) (a+l) n
            (joinSeq a (F.extendWord u) (F.extendWord w))) := by
      unfold middleBand
      refine sum_congr rfl fun n h => ?_
      exact (F.bandForm_retain _ Y m _ hd (hn n h) g).trans (by rw [hl])
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      simp only [middleDensity,mul_sum]
      rw [sum_comm]

/-- Test the product of the common entrance weights and the uniform
distribution on middle words. -/
noncomputable def middleProduct (Y : ℝ) (m d a l : ℕ) (A : Set Height)
    (g : (Fin l → Fin F.p) → ℕ → ℝ) : ℝ :=
  ∑ u : Fin a → Fin F.p, ∑ y ∈ F.heightBand Y A,
    F.prefixWeight Y m d a y (F.extendWord u) *
      (((F.p:ℝ)^l)⁻¹ * ∑ w, g w y * (1/F.v))

/-- Transfer the averaged renewal bound to a marked version of the
common-weight comparison. The test may depend arbitrarily on the
middle letters and on the height. -/
theorem middleBand_error (hq : 0 < F.q) (R Δ : ℝ) (m d a l : ℕ) (hd : d ≤ a)
    (hn : ∀ n ∈ F.timeBand Δ, a+l ≤ n)
    (hm : (F.q:ℝ)^m ≤ Real.exp (R-Δ)) {E : ℝ} (he : 0 ≤ E)
    (hs : ∀ r : ℝ, 0 ≤ r → r ≤ Real.log (2*F.p) → ∀ J,
      ((F.p:ℝ)^l)⁻¹ * (∑ w, |F.middleDensity Δ r a l J w - 1/F.v|) ≤ E)
    (A : Set Height) (g : (Fin l → Fin F.p) → ℕ → ℝ) (hg : ∀ w y, |g w y| ≤ 1) :
    |F.middleBand R Δ m d a l A g - F.middleProduct (Real.exp (R-Δ)) m d a l A g| ≤
      4*F.p*E := by
  have hp := F.p_pos_real
  rw [F.middleBand_eq R Δ m d a l hd hn A g,middleProduct,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (F.prefix_total hq (Real.exp_pos _) hm d a A) he))
  rw [sum_mul]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y hy => ?_)
  have h := F.height_shift (Real.exp_pos _) hy
  have hW := F.prefixWeight_nonneg (Real.exp (R-Δ)) m d a y (F.extendWord u)
  rw [← mul_sub,abs_mul,abs_of_nonneg hW]
  apply mul_le_mul_of_nonneg_left _ hW
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < ((F.p:ℝ)^l)⁻¹),← sum_sub_distrib]
  refine le_trans ?_ (hs _ h.1 h.2 (F.extendWord u))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun w _ => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hg w y)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
