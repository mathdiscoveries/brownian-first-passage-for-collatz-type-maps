/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PhaseRecurrence

/-!
# One-window recurrence on a finite sample space
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]

/-- The characteristic function of a scalar projection on a half-open
interval of windows. The frequency is absorbed in the scores X. -/
noncomputable def runPhase (X : ℕ → Ω → ℝ) (i n : ℕ) : ℂ :=
  ∫ u, unitPhase (∑ j ∈ Ico i n, X j u) ∂P

omit [MeasurableSingletonClass Ω] [Finite Ω] in
theorem runPhase_bound (X : ℕ → Ω → ℝ) (i n : ℕ) : ‖runPhase P X i n‖ ≤ 1 := by
  unfold runPhase
  exact (norm_integral_le_of_norm_le_const (C := 1)
    (ae_of_all _ fun u => (norm_unitPhase _).le)).trans (by simp)

theorem runPhase_step {X : ℕ → Ω → ℝ} {i k n : ℕ} (hn : i+1+2*k ≤ n)
    {t r d : ℝ} (ht : 0 ≤ t) (htr : (1+2*(k:ℝ))*t ≤ r) (hr : r ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ r^2)
    (hb : ∀ j < n, ∀ u, |X j u| ≤ t)
    (hi : IndepFun (X i) (fun u => ∑ j ∈ Ico (i+1+k) n, X j u) P)
    (hj : IndepFun (fun u => X i u ^ 2/2 + X i u * ∑ j ∈ Ico (i+1) (i+1+k), X j u)
      (fun u => ∑ j ∈ Ico (i+1+2*k) n, X j u) P)
    (hx : (∫ u, X i u ∂P) = 0)
    (he : (∫ u, (X i u ^ 2/2 + X i u * ∑ j ∈ Ico (i+1) (i+1+k), X j u) ∂P) = d) :
    ‖runPhase P X i n - (Real.exp (-d):ℂ) * runPhase P X (i+1) n‖ ≤
      (2*Real.exp 1+4)*r^3 := by
  let y := fun u => ∑ j ∈ Ico (i+1) (i+1+k), X j u
  let z := fun u => ∑ j ∈ Ico (i+1+k) (i+1+2*k), X j u
  let w := fun u => ∑ j ∈ Ico (i+1+2*k) n, X j u
  have hs (u : Ω) (a b : ℕ) (ha : b-a = k) (hb' : b ≤ n) :
      |∑ j ∈ Ico a b, X j u| ≤ k*t := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
      (g := fun _ => t) fun j hj => hb j ((mem_Ico.mp hj).2.trans_le hb') u).trans ?_)
    simp [Nat.card_Ico,ha]
  have hsum (u : Ω) : |X i u| + |y u| + |z u| ≤ r := by
    have hy : |y u| ≤ k*t := hs u _ _ (by omega) (by omega)
    have hz : |z u| ≤ k*t := hs u _ _ (by omega) hn
    linarith [hb i (by omega) u]
  have h₁ : (fun u => z u + w u) = (fun u => ∑ j ∈ Ico (i+1+k) n, X j u) := by
    funext u
    exact sum_Ico_consecutive (fun j => X j u) (by omega) hn
  have h₂ (u : Ω) : y u + (z u+w u) = ∑ j ∈ Ico (i+1) n, X j u := by
    rw [congrFun h₁ u]
    exact sum_Ico_consecutive (fun j => X j u) (by omega) (by omega)
  have h₃ (u : Ω) : (X i u + y u) + (z u+w u) = ∑ j ∈ Ico i n, X j u := by
    rw [add_assoc,h₂,← sum_Ico_consecutive (fun j => X j u) (show i ≤ i+1 by omega)
      (show i+1 ≤ n by omega)]
    simp
  have he₁ := phase_expand P hsum hr (show IndepFun (X i) (fun u => z u + w u) P by
    rw [h₁]; exact hi) hj hx he
  have he₂ := phase_short_diff P y z w (r := r)
    (fun u => by linarith [hsum u,abs_nonneg (X i u)])
  simp only [h₃,h₂] at he₁ he₂
  exact phase_decay (by exact le_trans (by positivity) htr) hr hd hd' he₁ he₂
    (runPhase_bound P X (i+1) n)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
