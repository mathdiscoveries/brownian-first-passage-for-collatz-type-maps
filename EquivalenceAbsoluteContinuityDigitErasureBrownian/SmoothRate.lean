/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.SmoothTruncate
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.SmoothCompact

/-!
# Power rate on bounded Lipschitz tests
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Balance the truncation radius and the Fourier error. -/
theorem smooth_rate (Q : Measure E) [IsGaussian Q] {C : ℝ} (hC : 0 < C) :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧ ∀ n : ℝ, 1 ≤ n → ∀ P : Measure E,
    ∀ [IsProbabilityMeasure P], (∀ t, ‖charFun P t - charFun Q t‖ ≤
      C * (1+‖t‖)^3 / Real.sqrt n) →
    ∀ f : E → ℝ, (∀ x, f x ∈ Set.Icc (0:ℝ) 1) → LipschitzWith 1 f →
      (∫ x, f x ∂Q) - (∫ x, f x ∂P) ≤ K * n^(-a) := by
  let d := 3+2*Module.finrank ℝ E
  let a : ℝ := 1/2 / ((d:ℝ)+1)
  let M := ∫ t : E, (1+‖t‖)^3 ∂stdGaussian E
  let V := volume.real (Metric.ball (0:E) 1)
  let H := ∫ y : E, ‖y‖ * smoothKernel y
  let L := ∫ y : E, smoothKernel y
  let T := (∫ x, ‖x‖ ∂Q) + 1
  let K := (2*H+C*M*V)/L + T
  have ha : 0 < a := by unfold a; positivity
  have hL : 0 < L := smoothKernel_pos
  refine ⟨a,|K|+1,ha,by positivity,?_⟩
  intro n hn P hP h f hf hl
  have hn0 : 0 < n := by linarith
  let b := n^a
  have hb : 1 ≤ b := Real.one_le_rpow hn ha.le
  have hb0 : 0 < b := by linarith
  have he : b^d * b = Real.sqrt n := by
    rw [← pow_succ,Real.sqrt_eq_rpow]
    unfold b
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, Nat.cast_succ]
    congr 1
    unfold a
    field_simp
  obtain ⟨g,hg,hg',hz,hh⟩ := smooth_truncate (P := P) (Q := Q) hb f hf hl
  have hs := smooth_compact (P := P) (Q := Q)
    (show 0 ≤ C/Real.sqrt n by positivity) hb (fun t => by
      rw [div_mul_eq_mul_div]; exact h t) g hg hg' hz
  change _ * L ≤ 2*H / b + C / Real.sqrt n * b^d * M * V at hs
  rw [← he] at hs
  refine hh.trans ?_
  rw [Real.rpow_neg hn0.le,← div_eq_mul_inv]
  refine le_trans (b := K / b) ?_ (div_le_div_of_nonneg_right
    (by linarith [le_abs_self K]) hb0.le)
  unfold K
  conv_rhs => rw [add_div]
  refine add_le_add (le_of_mul_le_mul_right (hs.trans ?_) hL) le_rfl
  exact le_of_eq (by field_simp)

theorem smooth_upper (Q : Measure E) [IsGaussian Q] {C : ℝ} (hC : 0 < C) :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧ ∀ n : ℝ, 1 ≤ n → ∀ P : Measure E,
    ∀ [IsProbabilityMeasure P], (∀ t, ‖charFun P t - charFun Q t‖ ≤
      C * (1+‖t‖)^3 / Real.sqrt n) →
    ∀ f : E → ℝ, (∀ x, f x ∈ Set.Icc (0:ℝ) 1) → LipschitzWith 1 f →
      (∫ x, f x ∂P) - (∫ x, f x ∂Q) ≤ K * n^(-a) := by
  obtain ⟨a,K,ha,hK,h⟩ := smooth_rate Q hC
  refine ⟨a,K,ha,hK,?_⟩
  intro n hn P hP hc f hf hl
  have hi (M : Measure E) [IsProbabilityMeasure M] : Integrable f M :=
    Integrable.of_bound hl.continuous.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hf x).1]; exact (hf x).2)
  have he := h n hn P hc (fun x => 1-f x) (fun x =>
    ⟨sub_nonneg.mpr (hf x).2,sub_le_self _ (hf x).1⟩) (by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm,← Real.dist_eq]
      exact hl.dist_le_mul _ _)
  rw [integral_sub (integrable_const _) (hi Q),integral_sub (integrable_const _) (hi P)] at he
  simp only [integral_const,probReal_univ,one_smul] at he
  linarith

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
