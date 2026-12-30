/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.CircleCov

/-!
# Locality and centering of scalar window projections
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Evaluate the scalar projection at one window, with all normalizations
included in the coefficients. -/
noncomputable def score {k : ℕ} (θ : Option (Fin k → Fin F.p) → ℝ) (i : ℤ)
    (I : ℤ → Fin F.p) : ℝ := ∑ o, θ o * F.Yvec k i I o

theorem score_local {k : ℕ} (hk : 1 ≤ k) (θ : Option (Fin k → Fin F.p) → ℝ)
    (i : ℤ) {I J : ℤ → Fin F.p} (h : ∀ a ∈ Ico i (i+k), I a = J a) :
    F.score θ i I = F.score θ i J := by
  have he : F.windowZ k i I = F.windowZ k i J :=
    funext fun l => h _ (mem_Ico.mpr (by omega))
  simp only [score,F.Yvec_center hk,he]

theorem score_shift (a : ℤ) :
    MeasurePreserving (fun (I : ℤ → Fin F.p) j => I (a+j)) F.lettersZ F.lettersZ := by
  refine ⟨by fun_prop, ?_⟩
  have h := F.iIndepFun_lettersZ.precomp (g := fun j : ℤ => a+j) (by intro i j he; exact add_left_cancel he)
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop) |>.mp h).trans ?_
  unfold lettersZ
  congr 1
  funext j
  exact (measurePreserving_eval_infinitePi _ _).map_eq

theorem score_shift_eval {k : ℕ} (θ : Option (Fin k → Fin F.p) → ℝ)
    (a i : ℤ) (I : ℤ → Fin F.p) : F.score θ i (fun j => I (a+j)) = F.score θ (a+i) I := by
  refine sum_congr rfl fun o _ => ?_
  cases o <;> simp [Yvec, add_assoc]

theorem Yvec_meas {k : ℕ} (hk : 1 ≤ k) (i : ℤ) (o : Option (Fin k → Fin F.p)) :
    Measurable (fun I => F.Yvec k i I o) := by
  simp_rw [F.Yvec_center hk]
  exact ((measurable_of_finite (F.rawWindow hk o)).comp (F.windowZ_measurable k i)).sub
    measurable_const

theorem Yvec_mean {k : ℕ} (hk : 1 ≤ k) (i : ℤ) (o : Option (Fin k → Fin F.p)) :
    (∫ I, F.Yvec k i I o ∂F.lettersZ) = 0 := by
  simp_rw [F.Yvec_center hk]
  have h : Integrable (F.rawWindow hk o ∘ F.windowZ k i) F.lettersZ :=
    (integrable_map_measure (measurable_of_finite _).aestronglyMeasurable
      (F.windowZ_measurable k i).aemeasurable).mp (.of_finite)
  simp only [Function.comp_def] at h
  rw [integral_sub h (integrable_const _),integral_const]
  simp

theorem Yvec_size {k : ℕ} (hk : 1 ≤ k) (i : ℤ) (I : ℤ → Fin F.p)
    (o : Option (Fin k → Fin F.p)) : |F.Yvec k i I o| ≤ (F.dstar:ℝ)+1 := by
  have hb (J : ℤ → Fin F.p) :
      F.rawWindow hk o (F.windowZ k i J) ∈ Set.Icc 0 ((F.dstar:ℝ)+1) := by
    cases o with
    | none => exact ⟨(F.d_mem_Icc _).1,(F.d_mem_Icc _).2.trans (by linarith)⟩
    | some w =>
      simp only [rawWindow]
      split <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) F.dstar]
  rw [F.Yvec_center hk]
  have h₁ := integral_nonneg (μ := F.lettersZ) (fun J => (hb J).1)
  have h₂ := norm_integral_le_of_norm_le_const (μ := F.lettersZ) (C := (F.dstar:ℝ)+1)
    (ae_of_all _ fun J => (Real.norm_of_nonneg (hb J).1).le.trans (hb J).2)
  rw [Real.norm_of_nonneg h₁,probReal_univ,mul_one] at h₂
  exact abs_le.mpr ⟨by linarith [(hb I).1],by linarith [(hb I).2]⟩

theorem score_meas {k : ℕ} (hk : 1 ≤ k) (θ : Option (Fin k → Fin F.p) → ℝ) (i : ℤ) :
    Measurable (F.score θ i) :=
  Finset.measurable_fun_sum _ fun o _ => measurable_const.mul (F.Yvec_meas hk i o)

theorem score_mean {k : ℕ} (hk : 1 ≤ k) (θ : Option (Fin k → Fin F.p) → ℝ) (i : ℤ) :
    (∫ I, F.score θ i I ∂F.lettersZ) = 0 := by
  unfold score
  rw [integral_finsetSum _ (fun o _ => ((F.Yvec_mgf hk i o).integrable).const_mul _)]
  simp only [integral_const_mul,F.Yvec_mean hk,mul_zero,sum_const_zero]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
