/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainProduct
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.CommonWeights

/-!
# Independence of the middle word from the shell landing up to a power error
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Average the normalized middle mark over the uniform word, keeping
the given landing fixed. -/
noncomputable def middleMean {k : ℕ} (Δ : ℝ) (l : ℕ)
    (φ : Height → EuclideanSpace ℝ (Option (Fin k → Fin F.p)) → ℝ)
    (h : Height) : ℝ :=
  ((F.p:ℝ)^l)⁻¹ * ∑ w : Fin l → Fin F.p, φ h ((Real.sqrt Δ)⁻¹ • F.middleMark k w)

theorem middleMean_bound {k : ℕ} (Δ : ℝ) (l : ℕ)
    {φ : Height → EuclideanSpace ℝ (Option (Fin k → Fin F.p)) → ℝ}
    (hφ : ∀ y x, |φ y x| ≤ 1) (y : Height) :
    |F.middleMean Δ l φ y| ≤ 1 := by
  have hp := F.p_pos_real
  unfold middleMean
  rw [abs_mul,abs_of_pos (by positivity : 0 < ((F.p:ℝ)^l)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun w _ => hφ y _)) (by positivity : 0 ≤ ((F.p:ℝ)^l)⁻¹)).trans ?_
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,mul_one,inv_mul_cancel₀ (by positivity : (F.p:ℝ)^l ≠ 0),le_refl]

/-- Compare to an independent uniform word using the actual landing law.
The height test need only be Lipschitz in its vector argument. -/
theorem passage_factorization (hF : F.Admissible) (hv : 0 < F.v) {k : ℕ} (hk : 1 ≤ k) :
    ∃ κ c C : ℝ, 0 < κ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ Δ : ℝ in atTop,
    ∃ l : ℕ, Δ/(4*F.v) ≤ (l:ℝ) ∧ (l:ℝ) ≤ Δ/F.v ∧
    Δ/F.v - (l:ℝ) ≤ 4*Δ^((201:ℝ)/202) ∧ ∀ R : ℝ, Δ ≤ κ * R →
    let Y := Real.exp (R-Δ)
    ∀ φ : Height → EuclideanSpace ℝ (Option (Fin k → Fin F.p)) → ℝ,
    (∀ y x, |φ y x| ≤ 1) → (∀ y x z, |φ y x - φ y z| ≤ dist x z) →
    |(∫ x, φ (F.hit Y x) ((Real.sqrt Δ)⁻¹ • F.Vk k (Real.exp R) x Y) ∂shell (Real.exp R)) -
      ∫ x, F.middleMean Δ l φ (F.hit Y x) ∂shell (Real.exp R)| ≤ C * Δ^(-c) := by
  have hu := F.mu_pos hF
  have hp := F.p_pos_real
  let δ := min (1 / (2 * (F.dstar:ℝ) + 1)) (2/F.mu)
  have hδ : 0 < δ := by unfold δ; positivity
  have hfrac : 2 * δ * F.dstar ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (F.dstar:ℝ) + 1)).mp
      (show δ ≤ 1/(2 * (F.dstar:ℝ) + 1) from min_le_left _ _)
    linarith
  obtain ⟨κ,c,C,hκ,hc,hC,h⟩ := F.passage_product hF hv hk hδ hfrac (min_le_right _ _)
  refine ⟨κ,c,C+C,hκ,hc,by positivity,?_⟩
  filter_upwards [h,F.walk_center hF hv,F.retained_scale hv,eventually_ge_atTop 1]
    with Δ he hw hs hΔ
  obtain ⟨m,hm⟩ := common_depth hΔ le_rfl (le_self_pow₀ hΔ (by decide : 3 ≠ 0))
  obtain ⟨hlo,hhi⟩ := hm Δ le_rfl le_rfl
  let a := ⌈2*(m:ℝ)/F.mu⌉₊
  let l := F.middleLength Δ a
  obtain ⟨_,h₁,h₂,h₃,_⟩ := hs a (hw m hhi).1
  refine ⟨l,h₁,h₂,h₃,?_⟩
  intro R hR Y φ hφ hl
  let ψ := fun y (_ : EuclideanSpace ℝ (Option (Fin k → Fin F.p))) => F.middleMean Δ l φ y
  have e₁ := he R hR m hlo hhi φ hφ hl
  have e₂ := he R hR m hlo hhi ψ (fun y _ => F.middleMean_bound Δ l hφ y)
    (fun _ _ _ => by simp [ψ])
  have eq : F.middleProduct Y m ⌊δ*m⌋₊ a l Set.univ (F.middleTest Δ (fun y => ψ (.height y))) =
      F.middleProduct Y m ⌊δ*m⌋₊ a l Set.univ (F.middleTest Δ (fun y => φ (.height y))) := by
    unfold middleProduct
    refine sum_congr rfl fun u _ => sum_congr rfl fun y _ => ?_
    simp only [middleTest,ψ,middleMean,← sum_mul,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,← mul_assoc,
      mul_inv_cancel₀ (by positivity : (F.p:ℝ)^l ≠ 0),one_mul]
  rw [add_mul]
  rw [eq,abs_sub_comm] at e₂
  exact (abs_sub_le _ _ _).trans (add_le_add e₁ e₂)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
