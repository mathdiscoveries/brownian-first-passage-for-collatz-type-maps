/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkPeriod

/-!
# A mesh with a polynomially bounded reciprocal
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Select the mesh on the same scale as the shift estimate. -/
theorem small_period (hF : F.Admissible) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ P : ℝ in atTop, ∃ z : ℝ,
      (P^2)⁻¹ ≤ z ∧ z ≤ P^(-e) ∧
      ∀ f : ℝ → ℝ, (∀ k x, |f (x+F.branchStep k) - f x| ≤ (P^10)⁻¹) →
        ∀ x, |f (x+z) - f x| ≤ (P^8)⁻¹ := by
  obtain ⟨K,c,D,hK,hc,hD,h⟩ := F.period_choice hF
  let e := (1/(K+1))/2
  have he : 0 < e := by unfold e; positivity
  have he' : e+e ≤ 1 := by
    rw [show e+e = 1/(K+1) by unfold e; ring]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have heK : (e+e)*K ≤ 1 := by
    rw [show e+e = 1/(K+1) by unfold e; ring,div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨e,he,?_⟩
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop D,
    eventually_ge_atTop (1/c),(tendsto_rpow_atTop he).eventually
      (eventually_ge_atTop (D+2))] with P hP hPD hPc hPe
  have h0 : 0 < P := by linarith
  have h1 : 1 ≤ P := by linarith
  let H := ⌊P^(e+e)⌋₊
  have hh : P^e * P^e < (H:ℝ) + 1 := by
    rw [← Real.rpow_add h0]
    exact Nat.lt_floor_add_one _
  have hH : 0 < H := by exact_mod_cast (show (0:ℝ) < H by nlinarith)
  have hH0 : (0:ℝ) < H := by exact_mod_cast hH
  have hH' : (H:ℝ) ≤ P^(e+e) := Nat.floor_le (by positivity)
  have hHP : (H:ℝ) ≤ P := hH'.trans (Real.rpow_le_self_of_one_le h1 he')
  obtain ⟨z,hl,hu,hz⟩ := h H hH
  refine ⟨z,?_,hu.trans ?_,fun f hf x => (hz f _ (by positivity) hf x).trans ?_⟩
  · have hK' : (H:ℝ)^K ≤ P := by
      refine (Real.rpow_le_rpow hH0.le hH' hK.le).trans ?_
      rw [← Real.rpow_mul h0.le]
      exact Real.rpow_le_self_of_one_le h1 heK
    refine le_trans ?_ hl
    rw [Real.rpow_neg hH0.le,← div_eq_mul_inv,← one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hPc) h0.le]
  · rw [Real.rpow_neg h0.le,← one_div,div_le_div_iff₀ hH0 (by positivity)]
    nlinarith
  · rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hPD hHP hH0.le h0.le)
      (by positivity)).trans_eq (by ring)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
