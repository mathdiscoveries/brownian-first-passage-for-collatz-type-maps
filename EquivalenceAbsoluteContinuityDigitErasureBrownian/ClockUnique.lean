/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ClockConverse

/-!
# Uniqueness of the drift and fluctuation coefficients from the endpoint law
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped NNReal

/-- Strict separation of the two Gaussian probabilities used in the comparison. -/
theorem gaussian_cdf_lt {v u : ℝ} (hvu : v < u) :
    (gaussianReal 0 1).real (Set.Iic v) < (gaussianReal 0 1).real (Set.Iic u) := by
  let γ := gaussianReal 0 1
  have h : γ (Set.Ioc v u) ≠ 0 := by
    intro h0
    have hv := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) h0
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hv
    linarith
  have hpos : 0 < γ.real (Set.Ioc v u) :=
    ENNReal.toReal_pos h (measure_ne_top _ _)
  have hsplit := measureReal_add_sdiff (μ := γ) (s := Set.Iic v) (t := Set.Iic u)
    measurableSet_Iic (measure_ne_top _ _) (measure_ne_top _ _)
  rw [Set.union_eq_self_of_subset_left (Set.Iic_subset_Iic.mpr hvu.le),
    show Set.Iic u \ Set.Iic v = Set.Ioc v u by ext; simp [and_comm]] at hsplit
  exact hsplit ▸ (lt_add_of_pos_right (γ.real (Set.Iic v)) hpos)

/-- Scaled endpoint time at log source size L and floor exponent one.
Infinite times are assigned zero by ENat.toNat. -/
noncomputable def clockEndpoint (L : ℝ) (x : ℕ) : ℝ :=
  ((F.tau (max (L ^ (1 : ℝ)) (Real.exp L ^ (1 - ((1 : ℝ≥0) : ℝ)))) x).toNat : ℝ) /
    Real.sqrt L

/-- Two event comparisons on each coupling space, with thresholds in the common shell law. -/
theorem clock_sandwich {a b : ℝ} (hb : 0 < b) (h : F.ClockCoupling a b 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ u : ℝ,
      (gaussianReal 0 1).real (Set.Iic u) ≤
        (shell (Real.exp L)).real {x | F.clockEndpoint L x ≤ a * Real.sqrt L + b * u + ε} + ε ∧
      (shell (Real.exp L)).real {x | F.clockEndpoint L x ≤ a * Real.sqrt L + b * u - ε} ≤
        (gaussianReal 0 1).real (Set.Iic u) + ε := by
  obtain ⟨c,C,X₀,hc,_,_,hX⟩ := h
  have hlim := tendsto_rpow_neg_atTop hc
  have hlim' : Tendsto (fun L : ℝ => C * L ^ (-c)) atTop (𝓝 0) := by
    simpa using hlim.const_mul C
  filter_upwards [eventually_gt_atTop 0,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop X₀),
    hlim.eventually (gt_mem_nhds he), hlim'.eventually (gt_mem_nhds he)] with L hL hXL he₁ he₂
  intro u
  obtain ⟨Ω,m,P,N,W,hP,hN,hW,hbad⟩ := hX (Real.exp L) hXL
  rw [Real.log_exp] at hbad
  let E := {ω | |F.clockEndpoint L (N ω) - a * Real.sqrt L - b * W 1 ω| > ε}
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hE : P.real E ≤ ε := by
    refine le_trans (measureReal_mono ?_) (hbad.trans (le_of_lt he₂))
    intro ω hω
    right
    refine ⟨1, le_rfl, ?_⟩
    change ε < |F.clockEndpoint L (N ω) - a * Real.sqrt L - b * W 1 ω| at hω
    have ht := mul_lt_mul_of_pos_right (lt_trans he₁ hω) hs
    rw [show |F.clockEndpoint L (N ω) - a * Real.sqrt L - b * W 1 ω| * Real.sqrt L =
      |(F.clockEndpoint L (N ω) - a * Real.sqrt L - b * W 1 ω) * Real.sqrt L| by rw [abs_mul, abs_of_pos hs]] at ht
    rw [sub_eq_add_neg, Real.rpow_add hL, ← Real.sqrt_eq_rpow]
    simp only [clockEndpoint, sub_mul, div_mul_cancel₀ _ hs.ne',
      mul_assoc a, Real.mul_self_sqrt hL.le] at ht
    simpa only [NNReal.coe_one, mul_one, div_eq_mul_inv, inv_inv, mul_comm, mul_left_comm,
      mul_assoc] using ht
  have hw := hW.toIsPreBrownianReal.hasLaw_eval 1
  have hw' : (gaussianReal 0 1).real (Set.Iic u) = P.real {ω | W 1 ω ≤ u} := by
    rw [measureReal_def, ← hw.map_eq, Measure.map_apply_of_aemeasurable hw.aemeasurable
      measurableSet_Iic]
    rfl
  have hn (r : ℝ) : (shell (Real.exp L)).real {x | F.clockEndpoint L x ≤ r} =
      P.real {ω | F.clockEndpoint L (N ω) ≤ r} := by
    rw [measureReal_def, ← hN.map_eq, Measure.map_apply_of_aemeasurable hN.aemeasurable
      MeasurableSet.of_discrete]
    rfl
  rw [hw', hn, hn]
  constructor
  · refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ E).trans
      (add_le_add le_rfl hE))
    intro ω hω
    apply or_iff_not_imp_right.mpr
    intro hne
    have he' : |F.clockEndpoint L (N ω) - a * Real.sqrt L - b * W 1 ω| ≤ ε :=
      le_of_not_gt hne
    change W 1 ω ≤ u at hω
    change F.clockEndpoint L (N ω) ≤ _
    linarith [(abs_le.mp he').2, mul_le_mul_of_nonneg_left hω hb.le]
  · refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ E).trans
      (add_le_add le_rfl hE))
    intro ω hω
    apply or_iff_not_imp_right.mpr
    intro hne
    have he' : |F.clockEndpoint L (N ω) - a * Real.sqrt L - b * W 1 ω| ≤ ε :=
      le_of_not_gt hne
    change F.clockEndpoint L (N ω) ≤ a * Real.sqrt L + b * u - ε at hω
    change W 1 ω ≤ u
    apply le_of_mul_le_mul_left _ hb
    linarith [(abs_le.mp he').1]

/-- A fixed gap between Gaussian quantiles cannot be reversed by the two affine clocks. -/
theorem clock_order {a b a' b' : ℝ} (hb : 0 < b) (hb' : 0 < b')
    (h : F.ClockCoupling a b 1) (h' : F.ClockCoupling a' b' 1)
    {u v ε : ℝ} (hu : v < u) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, a' * Real.sqrt L + b' * v < a * Real.sqrt L + b * u + ε := by
  let γ := gaussianReal 0 1
  let δ := min (ε / 3) ((γ.real (Set.Iic u) - γ.real (Set.Iic v)) / 3)
  have hgap : 0 < γ.real (Set.Iic u) - γ.real (Set.Iic v) :=
    sub_pos.mpr (gaussian_cdf_lt hu)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : δ ≤ ε / 3 := min_le_left _ _
  have hδ₂ : δ ≤ (γ.real (Set.Iic u) - γ.real (Set.Iic v)) / 3 := min_le_right _ _
  filter_upwards [F.clock_sandwich hb h hδ, F.clock_sandwich hb' h' hδ,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop 1)] with L hl hr hL
  have := isProbabilityMeasure_shell hL
  by_contra! hle
  have hsub : {x | F.clockEndpoint L x ≤ a * Real.sqrt L + b * u + δ} ⊆
      {x | F.clockEndpoint L x ≤ a' * Real.sqrt L + b' * v - δ} :=
    fun x hx => by
      change F.clockEndpoint L x ≤ a * Real.sqrt L + b * u + δ at hx
      change F.clockEndpoint L x ≤ a' * Real.sqrt L + b' * v - δ
      linarith
  have hh := (hl u).1.trans (add_le_add_left
    ((measureReal_mono (μ := shell (Real.exp L)) hsub).trans (hr v).2) δ)
  unfold γ at *
  linarith

/-- Compare rates before comparing the fluctuation coefficients. -/
theorem clock_rate_le {a b a' b' : ℝ} (hb : 0 < b) (hb' : 0 < b')
    (h : F.ClockCoupling a b 1) (h' : F.ClockCoupling a' b' 1) : a' ≤ a := by
  by_contra! ha
  obtain ⟨L,hL,hcomp⟩ := ((Real.tendsto_sqrt_atTop.eventually
    (eventually_ge_atTop ((b+1)/(a'-a)))).and
      (F.clock_order hb hb' h h' (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1))).exists
  have := (div_le_iff₀ (sub_pos.mpr ha)).mp hL
  linarith

/-- The common center cancels, so the quantile comparison also orders the scales. -/
theorem clock_scale_le {a b b' : ℝ} (hb : 0 < b) (hb' : 0 < b')
    (h : F.ClockCoupling a b 1) (h' : F.ClockCoupling a b' 1) : b' ≤ b := by
  by_contra! hlt
  have hd := sub_pos.mpr hlt
  obtain ⟨L, hl⟩ := (F.clock_order hb hb' h h'
    (by linarith [div_pos hd hb] : (1 : ℝ) < 1 + (b'-b)/b/3)
    (by positivity : 0 < (b'-b)/3)).exists
  have he : b * ((b'-b)/b) = b'-b := mul_div_cancel₀ _ hb.ne'
  linarith

/-- Uniqueness in Lemma 22(a) only needs the coupling at floor exponent one. -/
theorem clock_unique {a b a' b' : ℝ} (hb : 0 < b) (hb' : 0 < b')
    (h : F.ClockCoupling a b 1) (h' : F.ClockCoupling a' b' 1) :
    a = a' ∧ b = b' := by
  obtain rfl := le_antisymm (F.clock_rate_le hb' hb h' h) (F.clock_rate_le hb hb' h h')
  exact ⟨rfl, le_antisymm (F.clock_scale_le hb' hb h' h) (F.clock_scale_le hb hb' h h')⟩


/-- Once the canonical coupling is constructed, the coefficient statement follows
without a common realization of the competing couplings. -/
theorem clock_coefficients_of_canonical (hF : F.Admissible) (hv : 0 < F.v)
    (hc : ∀ B : ℝ, 0 < B → F.ClockCoupling (1 / F.v) (F.sigma / F.v ^ ((3 : ℝ) / 2)) B) :
    ∀ a b : ℝ, 0 < a → 0 < b → (∀ B : ℝ, 0 < B → F.ClockCoupling a b B) →
        a = 1 / F.v ∧ b = F.sigma / F.v ^ ((3 : ℝ) / 2) := by
  intro a b _ hb h
  have := F.sigma_pos hF
  exact F.clock_unique hb (by positivity) (h 1 one_pos) (hc 1 one_pos)


end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
