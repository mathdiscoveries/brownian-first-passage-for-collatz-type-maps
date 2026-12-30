/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.DirichletPhase
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PhaseRun

/-!
# Polynomial phase averaging for the branch table
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- The scale of the Dirichlet denominator balances the complete
blocks against the truncated last block in Lemma 11. -/
theorem rotation_rate {A ω e c : ℝ} (hA : Real.log 2 ≤ A) (he : 0 < e) (hc : 0 < c)
    (h : ∀ H : ℕ, 0 < H → ∃ r : ℚ, c * (H:ℝ)^e ≤ r.den ∧ r.den ≤ H ∧
      |ω - (r:ℝ)| ≤ 1 / ((H : ℝ) * r.den)) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (M : ℕ), 0 < M → ∀ x : ℝ,
      |(∑ i ∈ range M, shellPhase A (i * ω + x)) / M - 1 / A| ≤
        C * (M:ℝ)^(-a) := by
  have h₀ := (Real.log_pos (show (1:ℝ) < 2 by norm_num)).trans_le hA
  have hp : 0 < Real.exp A - 1 := by linarith [Real.add_one_le_exp A]
  let K := 1 + 2 * (Real.exp A * A / (Real.exp A - 1))
  have hk : 0 < K := by unfold K; positivity
  let a := min ((1/2:ℝ)*e) (1/2)
  refine ⟨a, 3 * (K/c + 2), by unfold a; positivity, by positivity, ?_⟩
  intro M hM x
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hm' : (0:ℝ) < M := by positivity
  let H := ⌈(M:ℝ)^((1:ℝ)/2)⌉₊
  have hl : (M:ℝ)^((1:ℝ)/2) ≤ H := Nat.le_ceil _
  have h₁ : 1 ≤ (M:ℝ)^((1:ℝ)/2) := Real.one_le_rpow hm (by norm_num)
  have hH : 0 < H := by exact_mod_cast (zero_lt_one.trans_le (h₁.trans hl))
  obtain ⟨r,hr,hr',hs⟩ := h H hH
  have hb : (0:ℝ) < r.den := by exact_mod_cast r.pos
  have hl' : c * (M:ℝ) ^ a ≤ r.den := by
    apply le_trans _ hr
    apply mul_le_mul_of_nonneg_left _ hc.le
    refine (Real.rpow_le_rpow_of_exponent_le hm (min_le_left _ _)).trans ?_
    rw [Real.rpow_mul hm'.le]
    exact Real.rpow_le_rpow (by positivity) hl he.le
  have hu : (r.den : ℝ) ≤ 2 * (M:ℝ) ^ (1-a) := by
    have hh : (H:ℝ) < (M:ℝ)^((1:ℝ)/2) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hh' : (r.den : ℝ) ≤ H := by exact_mod_cast hr'
    have ha : (1:ℝ)/2 ≤ 1-a := by linarith [show a ≤ 1/2 from min_le_right _ _]
    linarith [Real.rpow_le_rpow_of_exponent_le hm ha]
  have hh := shell_phase_run hA r (ω := ω)
    (hs.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hr') hb.le))) M x
  rw [Real.rpow_neg hm'.le]
  rw [Real.rpow_sub hm', Real.rpow_one] at hu
  have hi : (M : ℝ) / r.den ≤ M / (c * (M:ℝ) ^ a) :=
    div_le_div_of_nonneg_left hm'.le (by positivity) hl'
  have heq : 1 / A = ((M:ℝ)/A)/M := by field_simp
  rw [heq, ← sub_div, abs_div, abs_of_pos hm', div_le_iff₀ hm']
  refine hh.trans ?_
  change 3 * (K * _ + _) ≤ _
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hi hk.le) hu) (by norm_num : (0:ℝ) ≤ 3)) ?_
  apply le_of_eq
  field_simp

/-- Lemma 11 for the branch table. The translation x may absorb
the start of any run of M consecutive integers. -/
theorem phase_average (hF : F.Admissible) (d h : ℕ) (hh : 0 < h) :
    let A := (h:ℝ) * Real.log F.q
    let ω := (Real.log F.p - d * Real.log F.q) / A
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (M : ℕ), 0 < M → ∀ x : ℝ,
      |(∑ i ∈ range M, shellPhase A (i * ω + x)) / M - 1 / A| ≤
        C * (M:ℝ)^(-a) := by
  obtain ⟨e,c,he,hc,hs⟩ := F.phase_approximation hF d h hh
  have hA : Real.log 2 ≤ (h:ℝ) * Real.log F.q := by
    apply le_trans (Real.log_le_log (by norm_num) (show (2:ℝ) ≤ F.q by exact_mod_cast hF.two_le_q))
    exact le_mul_of_one_le_left (F.log_q_pos hF).le (by exact_mod_cast hh)
  exact rotation_rate hA he hc hs

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
