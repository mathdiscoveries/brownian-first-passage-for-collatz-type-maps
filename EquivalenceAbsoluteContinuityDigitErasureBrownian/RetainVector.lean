/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainCounts

/-!
# The clock and the overlapping counts on the shell support
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- The passage vector evaluated directly on the inverse word marks. -/
noncomputable def fullMark {k : ℕ} (Δ : ℝ) (n : ℕ) (z : Marks F.p k) :
    EuclideanSpace ℝ (Option (Fin k → Fin F.p)) :=
  WithLp.toLp 2 fun o => match o with
    | none => (n : ℝ) - Δ/F.v
    | some w => (z.counts w : ℝ) - ((F.p:ℝ)^k)⁻¹*n

/-- Replace the clock by the centered exponent on the middle segment. -/
noncomputable def middleMark (k : ℕ) {l : ℕ} (u : Fin l → Fin F.p) :
    EuclideanSpace ℝ (Option (Fin k → Fin F.p)) :=
  WithLp.toLp 2 fun o => match o with
    | none => Real.log F.q / F.v * ((F.wordSum u:ℝ) - l*F.mu)
    | some w => (listWordCount k (F.forwardString l (F.extendWord u)) w : ℝ) -
        ((F.p:ℝ)^k)⁻¹*l

theorem middle_clock (hF : F.Admissible) (hv : 0 < F.v) {Δ r t : ℝ} {n l : ℕ}
    {J : ℕ → Fin F.p} {u : Fin l → Fin F.p}
    (ht : 0 ≤ t ∧ t ≤ Real.log (2*F.p))
    (hs : shellWeight (F.idealDecrease n J - Δ - t) ≠ 0)
    (he : |((F.expSum n J:ℝ) - n*F.mu) - ((F.wordSum u:ℝ) - l*F.mu)| ≤ 2*r) :
    |((n:ℝ) - Δ/F.v) - Real.log F.q / F.v * ((F.wordSum u:ℝ) - l*F.mu)| ≤
      (2*r*Real.log F.q + Real.log (2*F.p) + Real.log 2)/F.v := by
  have hq := Real.log_nonneg (show (1:ℝ) ≤ F.q by
    exact_mod_cast (show 1 ≤ F.q by have := hF.two_le_q; omega))
  have hb : 0 ≤ F.idealDecrease n J - Δ - t ∧
      F.idealDecrease n J - Δ - t < Real.log 2 :=
    of_not_not fun h => hs (ite_eq_right h)
  have hd : |F.idealDecrease n J - Δ| ≤ Real.log (2*F.p) + Real.log 2 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [show ((n:ℝ) - Δ/F.v) - Real.log F.q / F.v * ((F.wordSum u:ℝ) - l*F.mu) =
      (F.idealDecrease n J - Δ +
        (((F.expSum n J:ℝ) - n*F.mu) - ((F.wordSum u:ℝ) - l*F.mu))*Real.log F.q)/F.v by
        field_simp
        unfold idealDecrease v
        ring,abs_div,abs_of_pos hv]
  apply div_le_div_of_nonneg_right _ hv.le
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg hq]
  linarith [mul_le_mul_of_nonneg_right he hq]

/-- Uniform norm error between the full and middle mark vectors before normalization. -/
theorem middle_mark_error (hF : F.Admissible) (hv : 0 < F.v) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Δ δ r t : ℝ) (m a l n : ℕ) (J : ℕ → Fin F.p),
    1 ≤ r → a+l ≤ n → 0 ≤ t ∧ t ≤ Real.log (2*F.p) →
    shellWeight (F.idealDecrease n J - Δ - t) ≠ 0 →
    F.TypicalWord k r (F.middleWord 0 a J) →
    F.TypicalWord k r (F.middleWord (a+l) (n-(a+l)) J) →
    ‖F.fullMark Δ n (F.marks k δ n m J) - F.middleMark k (F.middleWord a l J)‖ ≤ C*r := by
  let M := Fintype.card (Option (Fin k → Fin F.p))
  let D := (2*Real.log F.q + Real.log (2*F.p) + Real.log 2)/F.v
  have hq := Real.log_nonneg (show (1:ℝ) ≤ F.q by
    exact_mod_cast (show 1 ≤ F.q by have := hF.two_le_q; omega))
  have hp := Real.log_nonneg (show (1:ℝ) ≤ 2*F.p by
    have : (2:ℝ) ≤ F.p := by exact_mod_cast F.hp
    linarith)
  have h₂ := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have hD : 0 ≤ D := by unfold D; positivity
  have hM : 0 < M := Fintype.card_pos
  refine ⟨M*(D+2+4*k),by positivity,?_⟩
  intro Δ δ r t m a l n J hr hn ht hs ha hc
  have h := F.middle_counts hk ha hc
  dsimp only at h
  rw [Nat.add_sub_of_le hn] at h
  have hr' : 0 ≤ r := by linarith
  rw [mul_assoc (M:ℝ)]
  refine (euclidean_le_oneNorm _).trans ((sum_le_sum
    (g := fun _ => (D+2+4*k)*r) ?_).trans ?_)
  · intro o _
    cases o with
    | none =>
      refine (F.middle_clock hF hv ht hs h.1).trans ?_
      refine le_trans (b := D*r) ?_ (mul_le_mul_of_nonneg_right (by linarith) hr')
      unfold D
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hv.le
      nlinarith
    | some w =>
      refine (h.2 w).trans ?_
      nlinarith [mul_nonneg hD hr',mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) k)]
  · simp [M]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
