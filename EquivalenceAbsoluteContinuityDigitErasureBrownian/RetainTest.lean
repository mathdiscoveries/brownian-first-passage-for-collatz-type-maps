/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainBand

/-!
# Bounded Lipschitz tests on each time slice
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Test the normalized vector in the shortened inverse sum. -/
noncomputable def fullTest {k : ℕ} (δ Δ : ℝ) (n m : ℕ)
    (φ : ℕ → EuclideanSpace ℝ (Option (Fin k → Fin F.p)) → ℝ)
    (J : ℕ → Fin F.p) (y : ℕ) : ℝ :=
  φ y ((Real.sqrt Δ)⁻¹ • F.fullMark Δ n (F.marks k δ n m J))

/-- Middle-word test at the same normalization. -/
noncomputable def middleTest {k l : ℕ} (Δ : ℝ)
    (φ : ℕ → EuclideanSpace ℝ (Option (Fin k → Fin F.p)) → ℝ)
    (u : Fin l → Fin F.p) (y : ℕ) : ℝ :=
  φ y ((Real.sqrt Δ)⁻¹ • F.middleMark k u)

theorem middleWord_restrict {a l n : ℕ} (h : a+l ≤ n) (J : ℕ → Fin F.p) :
    F.middleWord a l (F.extendWord (fun i : Fin n => J i)) = F.middleWord a l J := by
  funext i
  exact F.extendWord_restrict J _ (by omega)

/-- Apply the perturbation bound on a single time slice. -/
theorem test_slice (hF : F.Admissible) (hv : 0 < F.v) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ Δ : ℝ in atTop, ∀ R δ : ℝ, ∀ a l n m : ℕ,
    a+l ≤ n → (n:ℝ)-l ≤ 5*Δ^((201:ℝ)/202) → (F.q:ℝ)^m ≤ Real.exp (R-Δ) →
    ∀ A : Set Height, ∀ φ : ℕ → EuclideanSpace ℝ (Option (Fin k → Fin F.p)) → ℝ,
    (∀ y x, |φ y x| ≤ 1) → (∀ y x z, |φ y x - φ y z| ≤ dist x z) →
    let T := fun f => F.bandForm (F.heightBand (Real.exp (R-Δ)) A) n
      (F.frontTest (Real.exp R) (Real.exp (R-Δ)) n ⌊δ*m⌋₊ f) (fun _ => m) (F.offset a)
    |T (F.fullTest δ Δ n m φ) - T (fun J => F.middleTest Δ φ (F.middleWord a l J))| ≤
      C*Δ^(-(2:ℝ)) + D*Δ^(-(1:ℝ)/1000)*T (fun _ _ => 1) := by
  obtain ⟨B,hB,hb⟩ := F.atypical_rate hk 2
  obtain ⟨D,hD,hd⟩ := F.middle_mark_error hF hv hk
  have hp := F.p_pos_real
  refine ⟨16*F.p*(B+B),D,by positivity,hD,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with Δ ht hΔ
  intro R δ a l n m hn hl hm A φ hφ hLip T
  let r := Δ^((499:ℝ)/1000)
  have h0 := zero_lt_one.trans_le hΔ
  have hr : 1 ≤ r := Real.one_le_rpow hΔ (by norm_num)
  let E := fun i j => {J | ¬ F.TypicalWord k r (F.middleWord i j J)}
  have he : F.letters.real (E 0 a ∪ E (a+l) (n-(a+l))) ≤ (B+B)*Δ^(-(2:ℝ)) := by
    rw [add_mul]
    have h₁ : (a:ℝ) + l ≤ n := by exact_mod_cast hn
    refine (measureReal_union_le ..).trans (add_le_add (ht 0 a (by linarith)) (ht _ _ ?_))
    rw [Nat.cast_sub hn,Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) a]
  rw [mul_assoc (16*(F.p:ℝ))]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl)
  have hq : 0 < F.q := by have := hF.two_le_q; omega
  refine F.band_perturb hq (Real.exp_pos _) (fun _ h =>
    ⟨(F.mem_heightBand.mp h).1,(F.mem_heightBand.mp h).2.1⟩) _ _ _ _ hm _ _
    (fun _ _ => hφ ..) (fun _ _ => hφ ..) _ (by positivity) ?_
  intro J hJ y hy W hs
  have ha : F.TypicalWord k r (F.middleWord 0 a W) := by
    rw [F.middleWord_restrict (by omega)]
    exact of_not_not fun h => hJ (.inl h)
  have hc : F.TypicalWord k r (F.middleWord (a+l) (n-(a+l)) W) := by
    rw [F.middleWord_restrict (by omega)]
    exact of_not_not fun h => hJ (.inr h)
  rw [← Real.exp_sub,Real.log_exp,show R - (R-Δ) = Δ by ring] at hs
  have hh := hd Δ δ r _ m a l n W hr hn (F.height_shift (Real.exp_pos _) hy) hs ha hc
  refine (hLip y _ _).trans ?_
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  unfold r
  rw [mul_left_comm,Real.sqrt_eq_rpow,← Real.rpow_neg h0.le,← Real.rpow_add h0]
  norm_num

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
