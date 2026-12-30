/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MiddleIntegral
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MiddleAdjust
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.SmoothScale

/-!
# Gaussian approximation of the retained middle mark
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- A power estimate uniform over the permitted lengths, landing labels
and bounded Lipschitz tests. -/
theorem middle_gaussian {k : ℕ} (hk : 1 ≤ k) (hv : 0 < F.v) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ Δ : ℝ, 1 ≤ Δ → ∀ n : ℕ,
    Δ/(4*F.v) ≤ (n:ℝ) → (n:ℝ) ≤ Δ/F.v →
    Δ/F.v - (n:ℝ) ≤ 4*Δ^((201:ℝ)/202) →
    ∀ φ : Height → EuclideanSpace ℝ (Option (Fin k → Fin F.p)) → ℝ,
    (∀ y x, φ y x ∈ Set.Icc (0:ℝ) 1) → (∀ y, LipschitzWith 1 (φ y)) →
    ∀ y, F.middleMean Δ n φ y -
      (∫ x, φ y x ∂multivariateGaussian 0 (F.SigmaCov k)) ≤ C * Δ^(-c) := by
  let Q := multivariateGaussian 0 (F.SigmaCov k)
  let M := ∫ x, ‖x‖ ∂Q
  let D := (Fintype.card (Option (Fin k → Fin F.p)) : ℝ) * k
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨A,hA,h⟩ := F.projected_charFun hk (F.scaleD k)
  obtain ⟨a,K,ha,hK,h'⟩ := smooth_upper Q hA
  let c := min a (1/202)
  refine ⟨c,D+K*(4*F.v)^a+4*F.v*M,by unfold c; positivity,by positivity,?_⟩
  intro Δ hΔ n hl hu he φ hf ht y
  have h0 : 0 < Δ := by linarith
  have hn : 0 < n := by exact_mod_cast (lt_of_lt_of_le (by positivity) hl : 0 < (n:ℝ))
  let r := Real.sqrt F.v * Real.sqrt n / Real.sqrt Δ
  let P := F.lettersZ.map (F.scaledPrefix (F.scaleD k) n)
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (F.scaledPrefix_meas hk (F.scaleD k) n).aemeasurable).mpr inferInstance
  obtain ⟨hr,hr',hrd,hd,ha'⟩ := middle_adjust hv hΔ ha hl hu he
  obtain ⟨hL,hQ⟩ := smooth_scale Q hr hr' (hf y) (ht y)
  have hP := h' n (by exact_mod_cast hn) P (h n hn)
    (fun x => φ y (r • x)) (fun _ => hf y _) hL
  have h1 := F.middle_integral hk hv hn Δ φ hf ht y
  rw [div_eq_mul_inv] at h1
  have h₂ := h1.trans (mul_le_mul_of_nonneg_left hd hD)
  have h₃ := hP.trans (mul_le_mul_of_nonneg_left ha' hK.le)
  have h₄ := hQ.trans (mul_le_mul_of_nonneg_right hrd hM)
  change _ - (∫ x, φ y x ∂Q) ≤ _
  change F.middleMean Δ n φ y - (∫ x, φ y (r • x) ∂P) ≤ D * Δ^(-c) at h₂
  change (∫ x, φ y (r • x) ∂Q) - _ ≤ 4*F.v*Δ^(-c)*M at h₄
  linarith only [h₂,h₃,h₄]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
