/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkLimit
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkCenter
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkBand
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RenewalComparison

/-!
# Scalar renewal with uniformity in the reversed prefix
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Conditioning on an initial segment leaves the same renewal density
when the segment ends sufficiently early and its displacement is typical. -/
theorem retained_renewal (hF : F.Admissible) (hv : 0 < F.v) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ Δ : ℝ in atTop,
      let W := Real.sqrt Δ * Real.log Δ
      ∀ b : ℕ, b + ⌈Δ^((201:ℝ)/202)⌉₊ ≤ ⌈Δ/F.v-W⌉₊ →
      ∀ r J, |F.idealDecrease b J - b*F.v - r| + F.v ≤ W*F.v/2 →
      |(∑ n ∈ F.timeBand Δ, F.shellSlice Δ r b n J) - 1/F.v| ≤ C * Δ^(-c) := by
  obtain ⟨e,C,he,hC,h⟩ := F.walk_limit hF hv
  let a := (1:ℝ)/101*e
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,C,ha,hC,?_⟩
  filter_upwards [local_margin (4*F.v) 1 (by positivity),
    walk_scale hv,F.window_tail (by norm_num : (0:ℝ)<2) hF hv ha,eventually_gt_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/101)).eventually h]
      with Δ hw hs ht hΔ hh
  dsimp only
  intro b hb r J hx
  let W := Real.sqrt Δ * Real.log Δ
  have h0 : 0 < Δ := by linarith
  have hp : 0 < ⌈Δ^((201:ℝ)/202)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨l,u,hl,hlu,hl',hu',hw',hlb,hub,hsum⟩ :=
    F.walk_band hv rfl hw.1 hw.2 b (by omega)
  have hlen : (Δ^((1:ℝ)/101))^100 * (Δ^((1:ℝ)/101))^((1:ℝ)/2) ≤ (l:ℝ) := by
    rw [← Real.rpow_mul_natCast h0.le,← Real.rpow_mul h0.le,← Real.rpow_add h0]
    norm_num
    apply Nat.ceil_le.mp
    omega
  have hq := F.log_q_pos hF
  let x := F.idealDecrease b J - Δ - r
  let t := F.v/(2*Real.log F.q)*W
  have ht0 : 0 ≤ t := by
    have : 0 ≤ W := (zero_le_one.trans hw.1)
    unfold t
    positivity
  have heq : t * Real.log F.q = W*F.v/2 := by unfold t; field_simp
  have hh' := hh l u hlu hlen (hw'.trans hs.2) x
  have he' : (Δ ^ ((1:ℝ)/101))^(-e) = Δ^(-a) := by
    rw [← Real.rpow_mul h0.le,mul_neg]
  rw [he'] at hh'
  rw [hsum]
  change |F.idealDecrease b J - b*F.v - r| + F.v ≤ W*F.v/2 at hx
  have hD := div_mul_cancel₀ Δ hv.ne'
  have h1 := (abs_le.mp (le_sub_iff_add_le.mpr hx)).1
  have h2 := (abs_le.mp (le_sub_iff_add_le.mpr hx)).2
  apply hh'
  · refine ((F.walkSlice_endpoints hF l x t ht0).1 ?_).trans
      (ht l hl ((Nat.cast_le.mpr hlu).trans hu'))
    rw [neg_mul,heq]
    unfold x
    linarith [mul_le_mul_of_nonneg_right hlb hv.le]
  · refine ((F.walkSlice_endpoints hF u x t ht0).2 ?_).trans
      (ht u (hl.trans_le hlu) hu')
    rw [heq]
    unfold x
    linarith [mul_le_mul_of_nonneg_right hub hv.le]

/-- The deterministic short prefix fits before the renewal segment. -/
theorem retention_room (hv : 0 < F.v) :
    ∀ᶠ Δ : ℝ in atTop, ∀ b : ℕ, (b:ℝ) ≤ Real.sqrt Δ * Real.log Δ →
      b + ⌈Δ^((201:ℝ)/202)⌉₊ ≤ ⌈Δ/F.v-Real.sqrt Δ * Real.log Δ⌉₊ := by
  filter_upwards [local_margin (4*F.v) 1 (by positivity), walk_scale hv,
    eventually_gt_atTop 1] with Δ hw hs hΔ
  intro b hb
  have h0 : 0 < Δ := by linarith
  have hs' : Δ^((201:ℝ)/202) ≤ Δ/(2*F.v) := by
    have h := hs.1
    rw [← Real.rpow_mul_natCast h0.le,← Real.rpow_mul h0.le,← Real.rpow_add h0] at h
    norm_num at h
    exact h
  have hd : 4*(Real.sqrt Δ * Real.log Δ) ≤ Δ/F.v :=
    (le_div_iff₀ hv).mpr (by linarith [hw.2])
  rw [show Δ/(2*F.v) = Δ/F.v/2 by ring] at hs'
  have hL := Nat.le_ceil (Δ/F.v-Real.sqrt Δ * Real.log Δ)
  have hbL : b ≤ ⌈Δ/F.v-Real.sqrt Δ * Real.log Δ⌉₊ := Nat.cast_le (α := ℝ) |>.mp (by linarith)
  suffices ⌈Δ^((201:ℝ)/202)⌉₊ ≤ ⌈Δ/F.v-Real.sqrt Δ * Real.log Δ⌉₊ - b by omega
  rw [Nat.ceil_le,Nat.cast_sub hbL]
  linarith

/-- Scalar form of (5.4). The cumulative occupation estimate replaces
the lattice slice approximation for tests with no Gaussian marks. -/
theorem shell_renewal (hF : F.Admissible) (hv : 0 < F.v) : F.ShellRenewal := by
  obtain ⟨c,C,hc,hC,h⟩ := F.retained_renewal hF hv
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [F.walk_center hF hv,F.retention_room hv,h] with Δ ht hr hs
  intro m _ hm r h1 h2 J
  obtain ⟨hb,hx⟩ := ht m hm
  apply hs _ (hr _ hb) r J
  have h0 := hx r h1 h2 J
  linarith [abs_nonneg (F.idealDecrease ⌈2*(m:ℝ)/F.mu⌉₊ J - (⌈2*(m:ℝ)/F.mu⌉₊:ℝ)*F.v - r)]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
