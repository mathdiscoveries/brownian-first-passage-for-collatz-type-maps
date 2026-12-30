/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.LocalScale

/-!
# Simultaneous local passage for the clock, words and landing
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- The simultaneous conclusion of Lemma 12. Every intermediate crossing is
finite, the landing at z belongs to [z/(2p),z], the clock error is at most
√Δ log Δ and the vector error is at most K times this quantity. -/
def LocalPassage (k : ℕ) (K R Δ : ℝ) (x : ℕ) : Prop :=
  ∀ z : ℝ, Real.exp (R-Δ) ≤ z → z ≤ Real.exp R →
    ∃ s : ℕ, F.tau z x = s ∧
      z / (2 * F.p) ≤ ((F.T^[s] x : ℕ) : ℝ) ∧ ((F.T^[s] x : ℕ) : ℝ) ≤ z ∧
      |(s : ℝ) - Real.log (Real.exp R / z) / F.v| ≤ Real.sqrt Δ * Real.log Δ ∧
      ‖F.Vk k (Real.exp R) x z‖ ≤ K * (Real.sqrt Δ * Real.log Δ)

theorem local_passage_of_prefix (hF : F.Admissible) (hv : 0 < F.v) {k : ℕ} (hk : 1 ≤ k)
    {C R Δ ε : ℝ} {x n : ℕ} (hC : 0 < C)
    (hCb : ∀ a : ℕ, 0 < a → |F.logIncrementError a| ≤ C / a)
    (hx : Real.exp R ≤ x) (hx' : (x : ℝ) < 2 * Real.exp R)
    (hR : 2 * ((∑ j, (F.r j).natAbs : ℕ) : ℝ) ≤ Real.exp (R-Δ))
    (hCY : n * C ≤ Real.exp (R-Δ)) (hn : 2*Δ ≤ n * F.v)
    (he : 0 < ε) (he' : ε * Real.log F.q = F.v / 2)
    (hW : k ≤ Real.sqrt Δ * Real.log Δ)
    (hW' : 2 * (1 + Real.log 2 + F.v) / F.v ≤ Real.sqrt Δ * Real.log Δ)
    (hΔ : Real.sqrt Δ * Real.log Δ * F.v ≤ Δ)
    (hdev : ∀ j ≤ n, ‖F.prefixVec k j (F.orbitZ x)‖ ≤ ε * (Real.sqrt Δ * Real.log Δ)) :
    F.LocalPassage k (Fintype.card (Option (Fin k → Fin F.p)) * (ε+1)) R Δ x := by
  intro z hz hz'
  let W := Real.sqrt Δ * Real.log Δ
  let D := 1 + ε * W * Real.log F.q
  have hx0 : 0 < x := by exact_mod_cast (Real.exp_pos R).trans_le hx
  have hw : D + Real.log 2 + F.v ≤ W * F.v := by
    have h1 := (div_le_iff₀ hv).mp hW'
    change 2 * _ ≤ W * F.v at h1
    unfold D
    linarith [congrArg (fun t => t * W) he']
  have h1 : Real.log (Real.exp R) - Real.log (Real.exp (R-Δ)) + D + Real.log 2 ≤ n * F.v := by
    rw [Real.log_exp, Real.log_exp]
    change W * F.v ≤ Δ at hΔ
    linarith
  obtain ⟨s,hs,hsn,hlo,hhi,ht⟩ := F.local_crossing hF hv (Real.exp_pos _) hz hz' hx hx' hR
    hw h1 (F.local_log_band hF hC.le hCb (Real.exp_pos _) hCY hx0 hdev)
  refine ⟨s, hs, hlo, hhi, ht, ?_⟩
  rw [mul_assoc]
  apply F.Vk_le_of_prefix hk
  · rw [hs, ENat.toNat_natCast]
    have hW0 : 0 ≤ W := (Nat.cast_nonneg k).trans hW
    exact ht.trans (le_mul_of_one_le_left hW0 (by linarith))
  · rw [hs, ENat.toNat_natCast]
    linarith [hdev s hsn]

/-- Lemma 12. The constants κ and K can be fixed before the requested
polynomial order A. -/
theorem simultaneous_local_passage (hF : F.Admissible) (hv : 0 < F.v) {k : ℕ} (hk : 1 ≤ k) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ Δ : ℝ in atTop, ∀ R : ℝ, Δ ≤ κ * R →
        (shell (Real.exp R)).real {x | ¬ F.LocalPassage k K R Δ x} ≤ C * Δ ^ (-A) := by
  obtain ⟨C,hC,hCb⟩ := F.abs_log_T_sub_le hF
  obtain ⟨c,B,hc,hB,ht⟩ := F.shell_prefix_tail hF hk
  let M := 2/F.v + 1
  let ε := F.v / (2 * Real.log F.q)
  have hq := F.log_q_pos hF
  have hM : 0 < M := by unfold M; positivity
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε * Real.log F.q = F.v / 2 := by unfold ε; field_simp
  obtain ⟨κ,hκ,hscale⟩ := F.local_source_scale k hM hC (2 * ((∑ j, (F.r j).natAbs : ℕ) : ℝ))
  refine ⟨κ,Fintype.card (Option (Fin k → Fin F.p)) * (ε+1),hκ,by positivity,?_⟩
  intro A hA
  refine ⟨(M+1)*B + 2*(A/1)^A,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1, hscale, local_prefix_rate hc hB he hM hA,
    local_margin _ (max (k : ℝ) (2 * (1 + Real.log 2 + F.v) / F.v)) hv] with
    Δ hΔ hS hP hW
  intro R hR
  have hd : 0 < Δ := by linarith
  let n := ⌈2 * Δ / F.v⌉₊
  have hn : 2*Δ ≤ n * F.v := (div_le_iff₀ hv).mp (Nat.le_ceil _)
  have hn0 : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hn' : (n : ℝ) ≤ M * Δ := by
    unfold M n
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Δ / F.v)).le.trans ?_
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    linarith
  obtain ⟨hX,hR',hCY,hE⟩ := hS R n hR hn'
  have hL := Real.log_pos hΔ
  let r := ε * (Real.sqrt Δ * Real.log Δ)
  have hr : 0 < r := by unfold r; positivity
  have hp := isProbabilityMeasure_shell (by linarith : 1 ≤ Real.exp R)
  have hs : {x : ℕ | Real.exp R ≤ x ∧ (x : ℝ) < 2 * Real.exp R} ∈ ae (shell (Real.exp R)) :=
    (mem_ae_iff_prob_eq_one MeasurableSet.of_discrete).mpr (shell_support (by linarith))
  refine le_trans ?_ ((ht n _ r hX hr).trans ?_)
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hs] with x hx
    intro hbad
    by_contra h
    apply hbad
    exact F.local_passage_of_prefix hF hv hk hC hCb hx.1 hx.2 hR' hCY hn he he'
      (le_trans (le_max_left ..) hW.1) (le_trans (le_max_right ..) hW.1) hW.2
      (fun j hj => le_of_not_ge (fun hh => h ⟨j, hj, hh⟩))
  · rw [add_mul ((M+1)*B), mul_assoc 2]
    refine add_le_add (hP n hn0 hn') (hE.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    simpa only [one_mul] using exp_neg_mul_le_rpow_neg (by norm_num : (0 : ℝ) < 1) hA hd

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
