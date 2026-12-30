/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.GaussianPassage
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TransportLanding

/-!
# Transport of the joint Gaussian approximation
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Transfer the single-barrier estimate to a joint target with additional variables. -/
theorem passage_transport (hF : F.Admissible) (hv : 0 < F.v) {k : ℕ} (hk : 1 ≤ k) :
    ∃ κ c C : ℝ, 0 < κ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ D : ℝ in atTop,
    ∀ T : ℝ, D ≤ κ * T →
    let Y := Real.exp (T-D)
    let X := Real.exp T
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {μ : Measure Height} [IsProbabilityMeasure μ]
      {B : Ω → Height} {Z : Ω → EuclideanSpace ℝ (Option (Fin k → Fin F.p))},
      Measurable B → Measurable Z →
      P.map (fun ω => (B ω,Z ω)) = μ.prod (multivariateGaussian 0 (F.SigmaCov k)) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → C * D^(-c) + tvSup ((shell X).map (F.hit Y)) μ ≤ r ^ 2 →
      ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (Q : Measure Ξ) (N : Ξ → ℕ) (S : Ξ → Ω),
        IsProbabilityMeasure Q ∧ MeasurePreserving N Q (shell X) ∧ MeasurePreserving S Q P ∧
        Q.real {p | F.hit Y (N p) ≠ B (S p) ∨
          r < dist ((Real.sqrt D)⁻¹ • F.Vk k X (N p) Y) (Z (S p))} ≤ r := by
  obtain ⟨κ,c,C,hκ,hc,hC,h⟩ := F.passage_gaussian hF hv hk
  refine ⟨κ,c,C,hκ,hc,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with D hD hd
  intro T hT Y X Ω mΩ P hp μ hμ B Z hb hz he r hr hr' her
  have hX : 1 ≤ X := Real.one_le_exp (pos_of_mul_pos_right (hd.trans_le hT) hκ.le).le
  have := isProbabilityMeasure_shell hX
  have : IsProbabilityMeasure ((shell X).map (F.hit Y)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance
  have : MeasurableSingletonClass Height := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have := height_countable
  let V := fun n => (Real.sqrt D)⁻¹ • F.Vk k X n Y
  obtain ⟨I,mI,fI,nI,sI,A,L,hA,hL⟩ := shell_finite_law hX
  have ht (φ : Height → EuclideanSpace ℝ (Option (Fin k → Fin F.p)) → ℝ)
      (hf : ∀ y x, φ y x ∈ Set.Icc (0:ℝ) 1)
      (hl : ∀ y x z, |φ y x - φ y z| ≤ dist x z) :
      (∫ i, φ (F.hit Y (L i)) (V (L i)) ∂A) ≤ (∫ ω, φ (B ω) (Z ω) ∂P) + r^2 := by
    have hm (y) : Measurable (φ y) := by
      have : LipschitzWith 1 (φ y) := by
        refine LipschitzWith.of_dist_le_mul fun x z => ?_
        rw [NNReal.coe_one,one_mul,Real.dist_eq]
        exact hl y x z
      exact this.continuous.measurable
    rw [labelled_integral hb hz he hm hf]
    have h1 := hD T hT φ hf hl
    have h2 := integral_unit_tv ((shell X).map (F.hit Y)) μ
      (measurable_of_countable (fun y => ∫ x, φ y x ∂multivariateGaussian 0 (F.SigmaCov k)))
      (fun y => unit_average _ (hm y) (hf y))
    refine (hL.hasLaw.integral_comp (measurable_of_countable
      (fun n => φ (F.hit Y n) (V n))).aestronglyMeasurable).trans_le ?_
    dsimp only [V,Y,X] at *
    linarith only [h1,h2,her]
  obtain ⟨Q,hQ,h1,h2,h3⟩ :=
    labelled_transport A P (F.hit Y ∘ L) (V ∘ L) hb hz hr hr' ht
  exact ⟨I × Ω,inferInstance,Q,L ∘ Prod.fst,Prod.snd,hQ,
    hL.comp ⟨measurable_fst,h1⟩,⟨measurable_snd,h2⟩,h3⟩

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
