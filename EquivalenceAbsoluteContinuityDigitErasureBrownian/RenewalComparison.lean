/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RenewalWeights
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Deadline

/-!
# From scalar shell renewal to uniform entrance laws
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- The unmarked part of Lemma 15 from (5.4) with constant tests. -/
theorem common_weights_of_renewal (hF : F.Admissible) (hv : 0 < F.v)
    (hs : F.ShellRenewal) : F.CommonWeights := by
  have hu := F.mu_pos hF
  have hp := F.p_pos_real
  have hq : 1 ≤ F.q := by have := hF.two_le_q; omega
  let δ := min (1 / (2 * (F.dstar:ℝ) + 1)) (2/F.mu)
  have hδ : 0 < δ := by unfold δ; positivity
  have hfrac : 2 * δ * F.dstar ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (F.dstar:ℝ) + 1)).mp
      (show δ ≤ 1/(2 * (F.dstar:ℝ) + 1) from min_le_left _ _)
    linarith
  obtain ⟨c,C,hc,hC,h⟩ := hs
  obtain ⟨κ,hκ,h₁⟩ := F.terminal_marginal_bound hF hv hδ hfrac
  obtain ⟨K,hK,h₂⟩ := h₁ c hc
  obtain ⟨u,hu',h₃⟩ := F.terminal_scale hF hv hδ
  refine ⟨F.entranceWeight δ,min κ u,c,K+4*F.p*C,lt_min hκ hu',hc,by positivity,?_⟩
  filter_upwards [h,h₂,h₃,local_margin F.v 1 hv,eventually_gt_atTop 0] with
    Δ h' h₂' h₃' hw hΔ
  intro R hR m hm hm' A
  have hr := pos_of_mul_pos_right (hΔ.trans_le hR) (lt_min hκ hu').le
  have ha : ⌊δ*m⌋₊ ≤ ⌈2 * (m:ℝ)/F.mu⌉₊ := by
    have he := mul_le_mul_of_nonneg_right
      (show δ ≤ 2/F.mu from min_le_right _ _) (Nat.cast_nonneg (α := ℝ) m)
    rw [div_mul_eq_mul_div] at he
    exact_mod_cast ((Nat.floor_le (by positivity : 0 ≤ δ*m)).trans
      (he.trans (Nat.le_ceil _)))
  have ht := h₃' R (hR.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)) m hm'
  have hceil : |(⌈Δ/F.v⌉₊:ℝ) - Δ/F.v| ≤ Real.sqrt Δ * Real.log Δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.le_ceil _))]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Δ/F.v),hw.1]
  obtain ⟨_,_,hle,hY,_⟩ := ht _ hceil
  have hpow := (pow_le_pow_right₀ (by exact_mod_cast hq : (1:ℝ) ≤ F.q) hle).trans hY
  rw [add_mul,mul_assoc (4 * (F.p:ℝ))]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (h₂' R (hR.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)) m hm hm' A)
    (F.marginal_weight_error hq δ R Δ m ha
      (fun n hn => (ht n (F.mem_timeBand.mp hn).2).2.1) hpow
      (by positivity : 0 ≤ C * Δ^(-c)) (h' m hm hm') A))

/-- Reduction of existence in (b) to the unmarked finite sum (5.4).
Uniqueness and projectivity use just the limiting property. -/
theorem entrance_of_renewal (hF : F.Admissible) (hv : 0 < F.v) (hs : F.ShellRenewal) :
    ∃ ν : ℝ → Measure Height, F.IsEntranceLimit ν :=
  F.entrance_of_comparison hF
    (F.local_comparison_of_common_weights (F.common_weights_of_renewal hF hv hs))
end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
