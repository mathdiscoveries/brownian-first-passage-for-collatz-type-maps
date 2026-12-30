/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainVector

/-!
# Exceptional words at the deletion scale
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- The power gap allows the removal of both ends at a cost smaller
than any negative power in probability. -/
theorem atypical_rate {k : ℕ} (hk : 1 ≤ k) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Δ : ℝ in atTop,
    ∀ (a n : ℕ), (n:ℝ) ≤ 5*Δ^((201:ℝ)/202) →
    F.letters.real {J | ¬ F.TypicalWord k (Δ^((499:ℝ)/1000)) (F.middleWord a n J)} ≤
      C * Δ^(-A) := by
  obtain ⟨c,C,hc,hC,h⟩ := F.atypical_bound hk
  refine ⟨C,hC,?_⟩
  let e := (499:ℝ)/1000*2 - 201/202
  have he : 0 < e := by unfold e; norm_num
  filter_upwards [((isLittleO_log_rpow_atTop he).const_mul_left A).bound
    (show 0 < c/5 by positivity),eventually_ge_atTop 1] with Δ hl hΔ
  intro a n hn
  have h0 : 0 < Δ := by linarith
  let r := Δ^((499:ℝ)/1000)
  have hr : 0 ≤ r := by unfold r; positivity
  by_cases hz : n = 0
  · subst n
    have ht (J : ℕ → Fin F.p) : F.TypicalWord k r (F.middleWord a 0 J) := by
      have hw : F.middleWord a 0 J = F.reversedWindow 0 (fun i => J i.toNat) :=
        Subsingleton.elim _ _
      rw [hw]
      apply F.typical_of_prefix hk
      rw [show F.prefixVec k 0 (fun i => J i.toNat) = 0 by ext; simp [prefixVec],norm_zero]
      exact hr
    simp only [← show r = Δ^((499:ℝ)/1000) from rfl,ht,not_true_eq_false,Set.ofPred_false,
      measureReal_empty]
    positivity
  have hn' : (0:ℝ) < n := by positivity
  refine (h a n r hr).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [neg_mul,neg_div]
  apply exp_neg_le_rpow_neg h0
  simp only [Real.norm_eq_abs,abs_of_pos (show 0 < Δ^e by positivity)] at hl
  refine ((le_abs_self _).trans hl).trans ?_
  rw [le_div_iff₀ hn']
  refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ c/5*Δ^e)).trans ?_
  unfold r
  rw [show c/5*Δ^e*(5*Δ^((201:ℝ)/202)) = c*(Δ^e * Δ^((201:ℝ)/202)) by ring,
    ← Real.rpow_add h0,← Real.rpow_mul_natCast h0.le]
  norm_num [e]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
