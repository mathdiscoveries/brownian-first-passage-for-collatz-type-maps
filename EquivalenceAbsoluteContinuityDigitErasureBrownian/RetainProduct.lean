/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainInverse

/-!
# The joint passage law and common entrance weights
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Approximate the joint passage law by the product of a uniform
middle word and the unnormalized entrance weights. -/
theorem passage_product (hF : F.Admissible) (hv : 0 < F.v) {k : ℕ} (hk : 1 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (hfrac : 2 * δ * F.dstar ≤ 1) (hu : δ ≤ 2/F.mu) :
    ∃ κ c C : ℝ, 0 < κ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ Δ : ℝ in atTop,
    ∀ R : ℝ, Δ ≤ κ * R →
    ∀ m : ℕ, Δ^((1:ℝ)/10)/2 ≤ (m:ℝ) → (m : ℝ) ≤ 2 * Δ^((3:ℝ)/10) →
    let a := ⌈2*(m:ℝ)/F.mu⌉₊
    let l := F.middleLength Δ a
    let Y := Real.exp (R-Δ)
    ∀ φ : Height → EuclideanSpace ℝ (Option (Fin k → Fin F.p)) → ℝ,
    (∀ y x, |φ y x| ≤ 1) → (∀ y x z, |φ y x - φ y z| ≤ dist x z) →
    |(∫ x, φ (F.hit Y x) ((Real.sqrt Δ)⁻¹ • F.Vk k (Real.exp R) x Y) ∂shell (Real.exp R)) -
      F.middleProduct Y m ⌊δ*m⌋₊ a l Set.univ (F.middleTest Δ (fun y => φ (.height y)))| ≤
        C * Δ^(-c) := by
  obtain ⟨u,hu',h₁⟩ := F.marked_band_bound hF hv hk hδ hfrac
  obtain ⟨v,K,hv',hK,h₂⟩ := F.replace_marks hF hv hk hδ hfrac
  obtain ⟨w,b,D,hw,hb,hD,h₃⟩ := F.middle_comparison hF hv hδ hu
  let c := min b (1/1000)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨B,hB,h₄⟩ := h₁ c hc
  refine ⟨min (min u v) w,c,B+K+D,by positivity,hc,by positivity,?_⟩
  filter_upwards [h₂,h₃,h₄,eventually_ge_atTop 1] with Δ he hf hg hΔ
  intro R hR m hlo hhi a l Y φ hφ hl
  have hr : 0 < R := pos_of_mul_pos_right ((zero_lt_one.trans_le hΔ).trans_le hR) (by positivity)
  have ht (t : ℝ) (h : min (min u v) w ≤ t) :=
    hR.trans (mul_le_mul_of_nonneg_right h hr.le)
  let ψ := fun y => φ (.height y)
  have h1 := hg R (ht u ((min_le_left _ _).trans (min_le_left _ _))) m hlo hhi φ hφ
  have h2 := he R (ht v ((min_le_left _ _).trans (min_le_right _ _))) m hlo hhi
    Set.univ ψ (fun _ => hφ _) (fun _ => hl _)
  have h3 := hf R (ht w (min_le_right _ _)) m hhi Set.univ (F.middleTest Δ ψ)
    (fun _ _ => hφ ..)
  have he₂ : Δ^(-(1:ℝ)/1000) ≤ Δ^(-c) :=
    Real.rpow_le_rpow_of_exponent_le hΔ (by linarith [show c ≤ 1/1000 from min_le_right _ _])
  have he₃ : Δ^(-b) ≤ Δ^(-c) :=
    Real.rpow_le_rpow_of_exponent_le hΔ (neg_le_neg (min_le_left _ _))
  rw [add_mul,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans
    (add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left he₂ hK.le))))
    (h3.trans (mul_le_mul_of_nonneg_left he₃ hD.le)))

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
