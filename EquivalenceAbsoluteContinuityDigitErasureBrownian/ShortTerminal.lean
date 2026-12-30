/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TerminalScale
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TerminalSum

/-!
# Uniform replacement by short terminal data
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Lemma 14. On the local time window, the inverse sum can use the first
⌊δm⌋ crossing tests and the first ⌈2m/μ⌉ letters for the m-digit density.
The total error is uniform over tests of height, time and all retained marks
of modulus at most one and over subsets of both the window and the landing band. -/
theorem short_terminal_data (hF : F.Admissible) (hv : 0 < F.v) {k : ℕ} (hk : 1 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (hfrac : 2 * δ * F.dstar ≤ 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ Δ : ℝ in atTop, ∀ R : ℝ, Δ ≤ κ * R →
    ∀ m : ℕ, Δ^((1:ℝ)/10)/2 ≤ (m:ℝ) → (m : ℝ) ≤ 2 * Δ^((3:ℝ)/10) →
    ∀ I S : Finset ℕ, (∀ n ∈ I, 1 ≤ n ∧ |(n:ℝ) - Δ/F.v| ≤ Real.sqrt Δ * Real.log Δ) →
    (∀ y ∈ S, Real.exp (R-Δ) / (2 * F.p) ≤ (y:ℝ) ∧ (y:ℝ) ≤ Real.exp (R-Δ)) →
    ∀ f : ℕ → ℕ → Marks F.p k → ℝ, (∀ n y z, |f n y z| ≤ 1) →
    let φ := fun n J y => f n y (F.marks k δ n m J)
    |(∑ n ∈ I, ∑ w : Fin n → Fin F.p, ∑ y ∈ S,
       φ n (F.extendWord w) y * F.inverseWeight (Real.exp R) (Real.exp (R-Δ)) n y (F.extendWord w)) -
     ∑ n ∈ I, F.bandForm S n
       (F.frontTest (Real.exp R) (Real.exp (R-Δ)) n ⌊δ * m⌋₊ (φ n))
       (fun _ => m) (F.offset ⌈2 * (m:ℝ)/F.mu⌉₊)| ≤ C * Δ^(-A) := by
  obtain ⟨κ,hκ,hs⟩ := F.terminal_scale hF hv hδ
  refine ⟨κ,hκ,?_⟩
  intro A hA
  obtain ⟨C,hC,hc⟩ := F.terminal_rate hF hv hk hδ hfrac
    (show (0:ℝ) < 10*(A+2) by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hc
  let M := 2 / F.v
  have hM : 0 < M := by unfold M; positivity
  have hu := F.mu_pos hF
  have hq : 0 < F.q := by have := hF.two_le_q; omega
  refine ⟨(M+1)*C*M*(1/2:ℝ)^(-(10*(A+2))),by positivity,?_⟩
  filter_upwards [hs,eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually
      (eventually_ge_atTop (2 * (N:ℝ)))] with Δ hs' hΔ hΔN
  intro R hR m hlo hhi I S hi hS f hf
  have hd : 0 < Δ := by linarith
  have hm : N ≤ m := by exact_mod_cast (show (N:ℝ) ≤ m by linarith)
  have hm0 : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hlo
  let b := ⌈2 * (m:ℝ)/F.mu⌉₊
  have hb : 0 < b := Nat.ceil_pos.mpr (by positivity)
  have hb' : 2 * (m:ℝ) ≤ F.mu * b := by
    rw [mul_comm F.mu]
    exact (div_le_iff₀ hu).mp (Nat.le_ceil (2 * (m:ℝ)/F.mu))
  have hscale := hs' R hR m hhi
  dsimp only
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (sum_terminal_rate hM hC hA hΔ hlo I
    (fun n hn => (hscale n (hi n hn).2).2.2.2.2)))
  refine sum_le_sum fun n hn => ?_
  obtain ⟨ha,hb1,hmL,hL,_⟩ := hscale n (hi n hn).2
  exact (F.terminal_replacement hq (Real.exp_pos _) hS _ ha (le_refl _) hb1 hL hmL
    (f n) (hf n)).trans (hN m hm n (hi n hn).1 b hb hb')

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
