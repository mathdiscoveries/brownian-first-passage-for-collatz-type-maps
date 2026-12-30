/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.GaussianTransport
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkRenewal

/-!
# Two shells at a common barrier
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Common-barrier coupling. The auxiliary space can record the rest of
the construction below the barrier. Nonpassage is charged separately
by the simultaneous local estimate. -/
theorem pair_transport (hF : F.Admissible) (hv : 0 < F.v) {k : ℕ} (hk : 1 ≤ k) :
    ∃ κ a : ℝ, 0 < κ ∧ 0 < a ∧ ∀ᶠ d : ℝ in atTop,
    ∀ D R T : ℝ, d ≤ D → D ≤ d^3 → d ≤ κ * R → D ≤ κ * T → R-d = T-D →
    let Y := Real.exp (T-D)
    let X := Real.exp T
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {M : Ω → ℕ} {Z : Ω → EuclideanSpace ℝ (Option (Fin k → Fin F.p))},
      MeasurePreserving M P (shell (Real.exp R)) → Measurable Z →
      P.map (fun ω => (M ω,Z ω)) =
        (shell (Real.exp R)).prod (multivariateGaussian 0 (F.SigmaCov k)) →
      ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (Q : Measure Ξ) (N : Ξ → ℕ) (S : Ξ → Ω),
        IsProbabilityMeasure Q ∧ MeasurePreserving N Q (shell X) ∧ MeasurePreserving S Q P ∧
        Q.real {p | F.hit Y (N p) ≠ F.hit Y (M (S p)) ∨
          d^(-a) < dist ((Real.sqrt D)⁻¹ • F.Vk k X (N p) Y) (Z (S p))} ≤ d^(-a) := by
  obtain ⟨κ,c,C,hκ,hc,hC,h⟩ := F.passage_transport hF hv hk
  obtain ⟨η,b,B,hη,hb,hB,h'⟩ := F.compare_common_weights
    (F.common_weights_of_renewal hF hv (F.shell_renewal hF hv))
  obtain ⟨D₀,hD₀⟩ := eventually_atTop.mp h
  let a := min c b / 3
  have ha : 0 < a := by unfold a; positivity
  refine ⟨min κ η,a,by positivity,ha,?_⟩
  filter_upwards [h',eventually_ge_atTop 1,eventually_ge_atTop D₀,
    (tendsto_rpow_atTop ha).eventually_ge_atTop (C+B)] with d hd hd1 hd0 hd2
  intro D R T hD hD' hR hT he Y X Ω mΩ P hp M Z hm hz hl
  have hd' := zero_lt_one.trans_le hd1
  have hr := pos_of_mul_pos_right (hd'.trans_le hR) (by positivity)
  have ht := pos_of_mul_pos_right ((hd'.trans_le hD).trans_le hT) (by positivity)
  have hT' := hT.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le)
  have := isProbabilityMeasure_shell (Real.one_le_exp hr.le)
  have := isProbabilityMeasure_shell (Real.one_le_exp ht.le)
  let μ := (shell (Real.exp R)).map (F.hit Y)
  have hi : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance
  have hey : P.map (fun ω => (F.hit Y (M ω),Z ω)) =
      μ.prod (multivariateGaussian 0 (F.SigmaCov k)) := by
    have hmap := Measure.map_map ((measurable_of_countable (F.hit Y)).prodMap
      (measurable_id (α := EuclideanSpace ℝ (Option (Fin k → Fin F.p)))))
      (hm.measurable.prodMk hz) (μ := P)
    rw [hl,← Measure.map_prod_map _ _ (measurable_of_countable _) measurable_id,
      Measure.map_id] at hmap
    exact hmap.symm
  refine hD₀ _ (hd0.trans hD) T hT' P
    ((measurable_of_countable (F.hit Y)).comp hm.measurable) hz hey _ (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith)) ?_
  have he' := hd D R T hD hD' (hR.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le))
    (hT.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le)) he
  rw [he] at he'
  have he'' : tvSup ((shell X).map (F.hit Y)) μ ≤ B*d^(-b) := by
    apply ciSup_le
    intro A
    rw [abs_sub_comm]
    exact (le_tvSup _ _ A.2).trans he'
  have hca : 3*a ≤ c := by unfold a; linarith [min_le_left c b]
  have hba : 3*a ≤ b := by unfold a; linarith [min_le_right c b]
  calc
    _ ≤ C*d^(-(3*a)) + B*d^(-(3*a)) := add_le_add
      (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos hd' hD (neg_nonpos.mpr hc.le)).trans
        (Real.rpow_le_rpow_of_exponent_le hd1 (neg_le_neg hca))) hC.le)
      (he''.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hd1 (neg_le_neg hba)) hB.le))
    _ ≤ d^a*d^(-(3*a)) := by rw [← add_mul]; gcongr
    _ = _ := by rw [← Real.rpow_add hd',sq,← Real.rpow_add hd']; ring_nf


end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
