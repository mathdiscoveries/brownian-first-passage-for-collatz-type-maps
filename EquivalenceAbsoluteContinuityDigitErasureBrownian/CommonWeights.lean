/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.EntranceLimit

/-!
# Comparison using common entrance weights
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- The unmarked approximation needed in Lemma 16(a). The same real
weights on height events are used at every source with the indicated
landing barrier and digit depth. They need not be normalized. -/
def CommonWeights : Prop :=
  ∃ (W : ℝ → ℕ → Set Height → ℝ) (κ c C : ℝ), 0 < κ ∧ 0 < c ∧ 0 < C ∧
    ∀ᶠ Δ : ℝ in atTop, ∀ R : ℝ, Δ ≤ κ * R →
      ∀ m : ℕ, Δ^((1:ℝ)/10)/2 ≤ (m:ℝ) → (m : ℝ) ≤ 2 * Δ^((3:ℝ)/10) →
      ∀ A : Set Height,
      |((shell (Real.exp R)).map (F.hit (Real.exp (R-Δ)))).real A -
        W (Real.exp (R-Δ)) m A| ≤ C * Δ^(-c)

/-- The two admissible depth intervals meet even at a cubic separation. -/
theorem common_depth {d D : ℝ} (hd : 1 ≤ d) (hle : d ≤ D) (hc : D ≤ d^3) :
    ∃ m : ℕ, ∀ z : ℝ, d ≤ z → z ≤ D →
      z^((1:ℝ)/10)/2 ≤ (m:ℝ) ∧ (m : ℝ) ≤ 2 * z^((3:ℝ)/10) := by
  let m := ⌈D^((1:ℝ)/10)⌉₊
  have hd0 : 0 < d := by linarith
  have hD : 0 < D := hd0.trans_le hle
  refine ⟨m,fun z hz hz' => ?_⟩
  have hz0 := hd0.trans_le hz
  constructor
  · have h := (Real.rpow_le_rpow hz0.le hz' (by norm_num : (0:ℝ) ≤ 1/10)).trans
      (Nat.le_ceil _)
    change z^((1:ℝ)/10)/2 ≤ (m:ℝ)
    have : z^((1:ℝ)/10) ≤ (m:ℝ) := h
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have he := Real.rpow_le_rpow hD.le hc (by norm_num : (0 : ℝ) ≤ 1/10)
  rw [← Real.rpow_natCast_mul hd0.le, show (↑(3:ℕ) : ℝ) * (1/10) = 3/10 by norm_num] at he
  have h := he.trans (Real.rpow_le_rpow hd0.le hz (by norm_num))
  have h1 := Real.one_le_rpow (hd.trans hz) (by norm_num : (0:ℝ) ≤ 3/10)
  have hm : (m:ℝ) < D^((1:ℝ)/10) + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

/-- Lemma 16(a) from the height marginal of Lemma 15, on an ordered
pair of log gaps between one and the cube of the smaller gap. -/
theorem compare_common_weights (h : F.CommonWeights) :
    ∃ κ c C : ℝ, 0 < κ ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ d : ℝ in atTop, ∀ D R T : ℝ, d ≤ D → D ≤ d^3 →
      d ≤ κ * R → D ≤ κ * T → R-d = T-D →
      tvSup ((shell (Real.exp R)).map (F.hit (Real.exp (R-d))))
        ((shell (Real.exp T)).map (F.hit (Real.exp (R-d)))) ≤ C * d^(-c) := by
  obtain ⟨W,κ,c,C,hκ,hc,hC,hW⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hW
  refine ⟨κ,c,2*C,hκ,hc,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop N] with d hd hNd
  intro D R T hD he hr ht heq
  obtain ⟨m,hm⟩ := common_depth hd hD he
  apply ciSup_le
  intro A
  have a := hN d hNd R hr m (hm d le_rfl hD).1 (hm d le_rfl hD).2 A.1
  have b := hN D (hNd.trans hD) T ht m (hm D hD le_rfl).1 (hm D hD le_rfl).2 A.1
  rw [← heq,abs_sub_comm] at b
  have hh := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith) hD (neg_nonpos.mpr hc.le)) hC.le
  exact (abs_sub_le _ _ _).trans ((add_le_add a (b.trans hh)).trans (le_of_eq (by ring)))
end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
