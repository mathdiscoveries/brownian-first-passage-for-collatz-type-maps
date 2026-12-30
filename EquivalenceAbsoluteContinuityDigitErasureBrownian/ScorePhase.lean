/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ScoreVariance
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PhaseEstimate

/-!
# Characteristic function bound for overlapping windows
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped Matrix

/-- Characteristic function estimate for any scalar projection of the
overlapping window sums in the indicated small-frequency range. -/
theorem score_phase {k : ℕ} (hk : 1 ≤ k) (θ : Option (Fin k → Fin F.p) → ℝ)
    (n : ℕ) {t r : ℝ} (ht : 0 ≤ t) (htr : (1+2*(k:ℝ))*t ≤ r) (hr : r ≤ 1)
    (hb : ∀ i I, |F.score θ i I| ≤ t) :
    let d := (θ ⬝ᵥ (F.Gamma k *ᵥ θ))/2
    ‖(∫ I, unitPhase (∑ j ∈ range n, F.score θ j I) ∂F.lettersZ) -
      (Real.exp (-(n:ℝ)*d):ℂ)‖ ≤ 2*k*(t+d) + n*((2*Real.exp 1+4)*r^3) := by
  intro d
  have hd : 0 ≤ d := by
    have h := (F.gamma_posSemidef hk).dotProduct_mulVec_nonneg θ
    simp only [star_trivial] at h
    exact div_nonneg h (by norm_num)
  have he (i j : ℕ) (hj : j ≤ n) (I : ℤ → Fin F.p) :
      ∑ a ∈ Ico i j, F.wordScore θ n a (F.scoreWord (n+k) I) =
        ∑ a ∈ Ico i j, F.score θ a I :=
    sum_congr rfl fun a ha => F.wordScore_read hk θ ((mem_Ico.mp ha).2.trans_le hj) I
  have e : runPhase (F.circleLaw (n+k)) (F.wordScore θ n) 0 n =
      ∫ I, unitPhase (∑ j ∈ range n, F.score θ j I) ∂F.lettersZ := by
    unfold runPhase
    rw [F.scoreWord_integral]
    simp only [he 0 n le_rfl]
    rw [Nat.Ico_zero_eq_range]
  rw [← e]
  refine runPhase_estimate _ ht htr hr hd (F.score_variance_le θ hk ht htr hb)
    (fun _ _ _ => hb _ _) ?_ ?_ ?_ (fun i hi => F.wordScore_correction θ hk (by omega))
  · intro i hi
    refine F.scoreWord_indep _ _ ?_
    simp only [F.wordScore_read hk θ (show i < n by omega),he _ n le_rfl]
    exact F.score_split θ hk i n (fun x => x i) (fun _ _ h => h i le_rfl)
  · intro i hi
    refine F.scoreWord_indep _ _ ?_
    simp only [F.wordScore_read hk θ (show i < n by omega),he _ n le_rfl,
      he _ (i+1+k) (by omega)]
    exact F.score_indep_quad θ hk i n
  · intro i hi
    rw [F.scoreWord_integral]
    simp only [F.wordScore_read hk θ hi,F.score_mean hk]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
