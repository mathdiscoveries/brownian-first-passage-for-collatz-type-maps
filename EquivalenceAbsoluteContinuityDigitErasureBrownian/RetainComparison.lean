/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainWeight

/-!
# Factorization on the local passage scales
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- On the scales of Lemma 15, the shortened inverse sum factors
against arbitrary bounded middle-word and height tests. -/
theorem middle_comparison (hF : F.Admissible) (hv : 0 < F.v) {δ : ℝ}
    (hδ : 0 < δ) (hu : δ ≤ 2/F.mu) :
    ∃ κ c C : ℝ, 0 < κ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ Δ : ℝ in atTop,
    ∀ R : ℝ, Δ ≤ κ * R → ∀ m : ℕ, (m : ℝ) ≤ 2*Δ^((3:ℝ)/10) →
    let a := ⌈2*(m:ℝ)/F.mu⌉₊
    let l := F.middleLength Δ a
    ∀ A : Set Height, ∀ g : (Fin l → Fin F.p) → ℕ → ℝ, (∀ w y, |g w y| ≤ 1) →
      |F.middleBand R Δ m ⌊δ*m⌋₊ a l A g -
        F.middleProduct (Real.exp (R-Δ)) m ⌊δ*m⌋₊ a l A g| ≤ C*Δ^(-c) := by
  have hp := F.p_pos_real
  have hq : 1 ≤ F.q := by have := hF.two_le_q; omega
  obtain ⟨c,C,hc,hC,h⟩ := F.middle_renewal hF hv
  obtain ⟨κ,hκ,h₁⟩ := F.terminal_scale hF hv hδ
  refine ⟨κ,c,4*F.p*C,hκ,hc,by positivity,?_⟩
  filter_upwards [F.walk_center hF hv,F.retained_scale hv,h,h₁,local_margin F.v 1 hv,
    eventually_gt_atTop 0] with Δ ht hs hr hu' hw hΔ
  intro R hR m hm
  let a := ⌈2*(m:ℝ)/F.mu⌉₊
  have ha : ⌊δ*m⌋₊ ≤ a := by
    have he := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) m)
    rw [div_mul_eq_mul_div] at he
    unfold a
    exact_mod_cast ((Nat.floor_le (by positivity : 0 ≤ δ*m)).trans
      (he.trans (Nat.le_ceil _)))
  have hn := (hs a (ht m hm).1).2.2.2.2.1
  have hceil : |(⌈Δ/F.v⌉₊:ℝ) - Δ/F.v| ≤ Real.sqrt Δ * Real.log Δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.le_ceil _))]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Δ/F.v),hw.1]
  obtain ⟨_,_,hle,hY,_⟩ := hu' R hR m hm _ hceil
  have hpow := (pow_le_pow_right₀ (by exact_mod_cast hq : (1:ℝ) ≤ F.q) hle).trans hY
  dsimp only
  intro A g hg
  rw [mul_assoc (4 * (F.p:ℝ))]
  exact F.middleBand_error hq R Δ m _ a _ ha (fun n h => (hn n h).1) hpow
    (by positivity : 0 ≤ C*Δ^(-c)) (hr m hm) A g hg

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
