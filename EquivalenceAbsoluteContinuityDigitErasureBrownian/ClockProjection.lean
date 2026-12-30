/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BrownClock
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ClockCenter

/-!
# From a joint coupling to the scalar clock
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [MeasurableSpace Ω] in
/-- Projection does not increase the Euclidean error. -/
theorem clock_projection {k : ℕ} {X B b : ℝ} (hv : 0 < F.v) (hB : 0 < B)
    (hX : 1 < X) (hL : 1 ≤ Real.log X) (hb : 0 < b)
    (G : unitInterval → Ω → EuclideanSpace ℝ (Option (Fin k → Fin F.p)))
    (ω : Ω × Ω) (x : ℕ) (t : ℝ≥0) (ht : t ≤ 1) :
    let y := max (Real.log X ^ B) (X ^ (1-(t:ℝ)))
    let u : unitInterval := ⟨t,t.2,ht⟩
    |((F.tau y x).toNat:ℝ) - 1/F.v * t * Real.log X -
      b * Real.sqrt (Real.log X) * longPath (unitClock G none b) t ω| ≤
    ‖F.Vk k X x y - Real.sqrt (Real.log X) • G u ω.1‖ + B/F.v*Real.log (Real.log X) := by
  intro y u
  have he := PiLp.norm_apply_le (F.Vk k X x y - Real.sqrt (Real.log X) • G u ω.1) none
  rw [Real.norm_eq_abs] at he
  change |((F.tau y x).toNat:ℝ) - Real.log (X/y)/F.v -
    Real.sqrt (Real.log X) * G u ω.1 none| ≤ _ at he
  rw [longPath_eq _ t ht]
  change |((F.tau y x).toNat:ℝ) - 1/F.v * t * Real.log X -
    b * Real.sqrt (Real.log X) * (b⁻¹ * G u ω.1 none)| ≤ _
  refine le_trans ?_ (add_le_add he (clock_center hv hB hX hL (t := t) ht))
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  congr 1
  dsimp only [y]
  field_simp
  ring

/-- Discard the landing and all word coordinates in part (a), retaining
a polynomial error and a Brownian motion on the full time domain. -/
theorem clock_of_joint (hF : F.Admissible) (hv : 0 < F.v)
    {ν : ℝ → Measure Height} {k : ℕ} {B : ℝ} (hB : 0 < B)
    (hj : F.JointCoupling k B ν) :
    F.ClockCoupling (1/F.v) (F.sigma / F.v ^ ((3:ℝ)/2)) B := by
  let b := F.sigma / F.v ^ ((3:ℝ)/2)
  have hb : 0 < b := div_pos (F.sigma_pos hF) (by positivity)
  obtain ⟨c,C,X₀,hc,hC,hX₀,h⟩ := hj
  obtain ⟨d,hd,hdc,hs⟩ := clock_slack hc (B/F.v)
  obtain ⟨X₁,hX₁⟩ := eventually_atTop.1 ((Real.tendsto_log_atTop.eventually hs).and
    (Real.tendsto_log_atTop.eventually_ge_atTop 1))
  refine ⟨d,C,max X₀ X₁,hd,hC,hX₀.trans (le_max_left _ _),?_⟩
  intro X hx
  obtain ⟨hx₀,hx₁⟩ := max_le_iff.mp hx
  obtain ⟨hs',hl⟩ := hX₁ X hx₁
  have hX : 1 < X := by linarith
  obtain ⟨Ω,m,P,N,G,Z,hP,hN,hG,_,_,herr⟩ := h X hx₀
  let W := longPath (unitClock G none b)
  refine ⟨Ω × Ω,inferInstance,P.prod P,N ∘ Prod.fst,W,inferInstance,
    hN.comp measurePreserving_fst.hasLaw,brownian_unitClock hG hb (F.sigma_clock k),?_⟩
  have aux (S : Set Ω) : (P.prod P).real (Prod.fst ⁻¹' S) ≤ P.real S := by
    have hu := Measure.le_map_apply (μ := P.prod P) measurable_fst.aemeasurable S
    rw [measurePreserving_fst.map_eq] at hu
    exact ENNReal.toReal_mono (measure_ne_top _ _) hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hl (neg_le_neg hdc)) hC.le)
  refine le_trans ?_ herr
  refine le_trans (measureReal_mono ?_) (aux _)
  intro ω hω
  rcases hω with hτ|⟨t,ht,he⟩
  · exact Or.inl hτ
  right; right
  refine ⟨⟨t,t.2,ht⟩,?_⟩
  by_contra! hle
  exact he.not_ge ((F.clock_projection hv hB hX hl hb G ω (N ω.1) t ht).trans
    ((add_le_add_left hle _).trans hs'))

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
