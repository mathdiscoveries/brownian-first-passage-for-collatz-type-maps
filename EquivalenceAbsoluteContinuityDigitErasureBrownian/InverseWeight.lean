/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.InverseError

/-!
# Logarithmic coordinates for the inverse formula
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped Classical

/-- Ideal decrease of the logarithm along the first i reversed symbols. -/
noncomputable def idealDecrease (i : ℕ) (J : ℕ → Fin F.p) : ℝ :=
  i * Real.log F.p - F.expSum i J * Real.log F.q

/-- Weight of the half-open source interval in logarithmic coordinates. -/
noncomputable def shellWeight (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t < Real.log 2 then Real.exp t else 0

/-- Convert the log weight to the counting weight per word. -/
theorem exp_decrease (hF : F.Admissible) (n : ℕ) (J : ℕ → Fin F.p) :
    Real.exp (F.idealDecrease n J) = (F.p : ℝ)^n / (F.q : ℝ)^F.expSum n J := by
  have hp : (0:ℝ) < F.p := by have := F.hp; positivity
  have hq : (0:ℝ) < F.q := by have := hF.two_le_q; positivity
  rw [idealDecrease,Real.exp_sub,← Real.log_pow,← Real.log_pow,Real.exp_log (by positivity),
    Real.exp_log (by positivity)]

theorem decrease_test (hF : F.Admissible) {Z : ℝ} (hZ : 0 < Z) {y : ℕ} (hy : 0 < y)
    (i : ℕ) (J : ℕ → Fin F.p) :
    ((F.q : ℝ)^F.expSum i J * Z < (F.p : ℝ)^i * y ↔
      Real.log (Z/y) < F.idealDecrease i J) ∧
    ((F.q : ℝ)^F.expSum i J * Z ≤ (F.p : ℝ)^i * y ↔
      Real.log (Z/y) ≤ F.idealDecrease i J) := by
  have hq : (0:ℝ) < F.q := by have := hF.two_le_q; positivity
  rw [← Real.exp_lt_exp (x := Real.log (Z/y)),← Real.exp_le_exp (x := Real.log (Z/y)),Real.exp_log (by positivity),F.exp_decrease hF,
    div_lt_div_iff₀ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm Z]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- The summand of Lemma 13 including the uniform probability p^(-n) of the reversed word. -/
noncomputable def inverseWeight (X Y : ℝ) (n y : ℕ) (J : ℕ → Fin F.p) : ℝ :=
  if (AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ (F.expSum n J) (F.offset n J) =
      Submodule.Quotient.mk (y : ℤ)) ∧
    ∀ i, 1 ≤ i → i < n → Real.log (Y/y) < F.idealDecrease i J then
    ((F.p : ℝ)^n)⁻¹ * (1 / y) * shellWeight
      (F.idealDecrease n J - Real.log (X/Y) - Real.log (Y/y)) * (F.q : ℝ)^F.expSum n J
  else 0

theorem idealCell_weight (hF : F.Admissible) {X Y : ℝ} (hX : 0 < X)
    {y : ℕ} (hy : 0 < y) (hy' : (y:ℝ) ≤ Y) (n : ℕ) (J : ℕ → Fin F.p) :
    (if F.idealCell X Y n y J then (1:ℝ) else 0) / X = F.inverseWeight X Y n y J := by
  have hp : (0:ℝ) < F.p := by have := F.hp; positivity
  have hq : (0:ℝ) < F.q := by have := hF.two_le_q; positivity
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hy'
  have h₁ := (F.decrease_test hF hX hy n J).2
  have h₂ := not_congr (F.decrease_test hF (by positivity : 0 < 2*X) hy n J).2
  rw [not_le, not_le] at h₂
  have h₃ : (∀ i, 1 ≤ i → i < n → (F.q : ℝ)^F.expSum i J * Y < (F.p : ℝ)^i * y) ↔
      ∀ i, 1 ≤ i → i < n → Real.log (Y/y) < F.idealDecrease i J :=
    forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ =>
      (F.decrease_test hF hY hy i J).1
  have ht : F.idealDecrease n J - Real.log (X/Y) - Real.log (Y/y) =
      F.idealDecrease n J - Real.log (X/y) := by
    rw [Real.log_div hX.ne' hY.ne',Real.log_div hY.ne' (by positivity),Real.log_div hX.ne'
      (by positivity)]
    ring
  have hu : Real.log (2*X/y) = Real.log 2 + Real.log (X/y) := by
    rw [mul_div_assoc,Real.log_mul (by norm_num) (by positivity)]
  unfold idealCell inverseWeight shellWeight
  rw [and_iff_right hy', h₁,h₂,h₃,ht,hu]
  simp only [sub_nonneg,sub_lt_iff_lt_add]
  split
  · rename_i h
    rw [ite_eq_left ⟨h.1,h.2.2.2⟩,ite_eq_left ⟨h.2.1,h.2.2.1⟩,
      Real.exp_sub,F.exp_decrease hF,Real.exp_log (by positivity)]
    field_simp
  · rename_i h
    rw [zero_div]
    split
    · rename_i h'
      rw [ite_eq_right (fun hh => h ⟨h'.1,hh.1,hh.2,h'.2⟩),mul_zero,zero_mul]
    · rfl

/-- Lemma 13 for arbitrary finite time and height sets within the logarithmic horizon.
The test can use the entire reversed word. -/
theorem inverse_passage_formula (hF : F.Admissible) :
    ∃ c : ℝ, 0 < c ∧ ∀ {R Y : ℝ}, 2 ≤ Real.exp R → Y < Real.exp R →
      ∀ (I S : Finset ℕ), (∀ n ∈ I, (n:ℝ) ≤ c * R) →
      (∀ y ∈ S, 0 < y ∧ (y:ℝ) ≤ Y) →
      ∀ f : (n : ℕ) → (Fin n → Fin F.p) → ℕ → ℝ, (∀ n w y, |f n w y| ≤ 1) →
      |(∑ n ∈ I, ∑ w : Fin n → Fin F.p, ∑ y ∈ S,
        f n w y * F.passageMass (Real.exp R) Y n w y) -
       (∑ n ∈ I, ∑ w : Fin n → Fin F.p, ∑ y ∈ S,
        f n w y * F.inverseWeight (Real.exp R) Y n y (F.extendWord w))| ≤
          7 * Real.exp (-R/2) := by
  obtain ⟨c,hc,he⟩ := F.inverse_exponential hF
  refine ⟨c,hc,?_⟩
  intro R Y hX hY I S hi hs f hf
  refine le_trans (le_of_eq (congrArg abs ?_)) (he hX hY I S hi f hf)
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y hy => ?_
  rw [← mul_sub,F.idealCell_weight hF (Real.exp_pos R) (hs y hy).1 (hs y hy).2]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
