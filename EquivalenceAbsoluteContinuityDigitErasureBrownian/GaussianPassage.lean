/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.GaussianTest
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MiddleGaussian

/-!
# Joint Gaussian approximation at a single barrier
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

theorem unit_average {E : Type} [MeasurableSpace E] (Q : Measure E) [IsProbabilityMeasure Q]
    {f : E → ℝ} (hm : Measurable f) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x ∂Q) ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun x => (hf x).1,?_⟩
  exact (integral_mono (unit_integrable hm hf) (integrable_const (1:ℝ))
    (fun x => (hf x).2)).trans (by simp)

/-- Joint test bound using the actual landing distribution. -/
theorem passage_gaussian (hF : F.Admissible) (hv : 0 < F.v) {k : ℕ} (hk : 1 ≤ k) :
    ∃ κ c C : ℝ, 0 < κ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ Δ : ℝ in atTop,
    ∀ R : ℝ, Δ ≤ κ * R →
    let Y := Real.exp (R-Δ)
    ∀ φ : Height → EuclideanSpace ℝ (Option (Fin k → Fin F.p)) → ℝ,
    (∀ y x, φ y x ∈ Set.Icc (0:ℝ) 1) → (∀ y x z, |φ y x - φ y z| ≤ dist x z) →
    (∫ x, φ (F.hit Y x) ((Real.sqrt Δ)⁻¹ • F.Vk k (Real.exp R) x Y) ∂shell (Real.exp R)) -
      (∫ y, (∫ x, φ y x ∂multivariateGaussian 0 (F.SigmaCov k))
        ∂(shell (Real.exp R)).map (F.hit Y)) ≤ C * Δ^(-c) := by
  obtain ⟨κ,c,C,hκ,hc,hC,h⟩ := F.passage_factorization hF hv hk
  obtain ⟨a,K,ha,hK,h'⟩ := F.middle_gaussian hk hv
  refine ⟨κ,min c a,C+K,hκ,by positivity,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with Δ hh hΔ
  obtain ⟨n,hl,hu,he,hs⟩ := hh
  intro R hR Y φ hf ht
  have hr : 0 < R := pos_of_mul_pos_right ((zero_lt_one.trans_le hΔ).trans_le hR) hκ.le
  have := isProbabilityMeasure_shell (Real.one_le_exp hr.le)
  have hφ (y x) : |φ y x| ≤ 1 := by rw [abs_of_nonneg (hf y x).1]; exact (hf y x).2
  have hL (y) : LipschitzWith 1 (φ y) := by
    refine LipschitzWith.of_dist_le_mul fun x z => ?_
    rw [NNReal.coe_one,one_mul,Real.dist_eq]
    exact ht y x z
  have h1 := (abs_le.mp (hs R hR φ hφ ht)).2
  have h2 := h' Δ hΔ n hl hu he φ hf hL
  let g := fun y => ∫ x, φ y x ∂multivariateGaussian 0 (F.SigmaCov k)
  let P := shell (Real.exp R)
  have : MeasurableSingletonClass Height := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have := height_countable
  have hm := measurable_of_countable g
  have h3 : (∫ x, F.middleMean Δ n φ (F.hit Y x) ∂P) -
      (∫ y, g y ∂P.map (F.hit Y)) ≤ K * Δ^(-a) := by
    have hi : Integrable (fun x => F.middleMean Δ n φ (F.hit Y x)) P :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
        (ae_of_all _ fun x => F.middleMean_bound Δ n hφ _)
    have hj : Integrable (fun x => g (F.hit Y x)) P := unit_integrable
      (measurable_of_countable _) (fun _ => unit_average _ (hL _).continuous.measurable (hf _))
    rw [integral_map (measurable_of_countable _).aemeasurable hm.aestronglyMeasurable,
      ← integral_sub hi hj]
    exact (integral_mono (hi.sub hj) (integrable_const (K * Δ^(-a)))
      (fun x => h2 (F.hit Y x))).trans (by simp [P])
  have e1 := h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hΔ
    (neg_le_neg (min_le_left c a))) hC.le)
  have e2 := h3.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hΔ
    (neg_le_neg (min_le_right c a))) hK.le)
  dsimp only [P,g,Y] at *
  linarith only [e1,e2]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
