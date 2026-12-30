/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MiddleBoundary

/-!
# Test integrals on reversed samples
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

theorem reversedWindow_integral {n : ℕ} (f : (Fin n → Fin F.p) → ℝ) :
    (∫ I, f (F.reversedWindow n I) ∂F.lettersZ) = ((F.p:ℝ)^n)⁻¹ * ∑ w, f w := by
  have hm : Measurable (F.reversedWindow n) := by unfold reversedWindow; fun_prop
  rw [← integral_map hm.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    F.reversedWindow_law 0, show F.middleWord 0 n = (fun J i => J i.val) by
      funext J i; simp [middleWord],
    integral_fintype Integrable.of_finite,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [measureReal_def,Measure.map_apply (F.measurable_restrict n) (measurableSet_singleton w),
    F.letters_restrict_eq,ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_natCast,smul_eq_mul]

/-- Bound the error in the test integral from the deleted windows. -/
theorem middle_integral {k : ℕ} (hk : 1 ≤ k) (hv : 0 < F.v) {n : ℕ} (hn : 0 < n)
    (Δ : ℝ) (φ : Height → EuclideanSpace ℝ (Option (Fin k → Fin F.p)) → ℝ)
    (hf : ∀ y x, φ y x ∈ Set.Icc (0:ℝ) 1) (hl : ∀ y, LipschitzWith 1 (φ y)) (y : Height) :
    F.middleMean Δ n φ y -
      (∫ x, φ y ((Real.sqrt F.v * Real.sqrt n / Real.sqrt Δ) • x)
        ∂F.lettersZ.map (F.scaledPrefix (F.scaleD k) n)) ≤
      (Fintype.card (Option (Fin k → Fin F.p)) : ℝ) * k / Real.sqrt Δ := by
  have hφ := (hl y).continuous.measurable
  let f := fun w : Fin n → Fin F.p => φ y ((Real.sqrt Δ)⁻¹ • F.middleMark k w)
  let a := Real.sqrt F.v * Real.sqrt n / Real.sqrt Δ
  let s := F.scaledPrefix (F.scaleD k) n
  have hm := F.scaledPrefix_meas hk (F.scaleD k) n
  have hb (x) : ‖φ y x‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (hf y x).1]; exact (hf y x).2
  have h1 : Integrable (fun I => f (F.reversedWindow n I)) F.lettersZ :=
    Integrable.of_bound ((measurable_of_finite f).comp
      (show Measurable (F.reversedWindow n) by unfold reversedWindow; fun_prop)).aestronglyMeasurable
        1 (ae_of_all _ fun _ => hb _)
  have h2 : Integrable (fun I => φ y (a • s I)) F.lettersZ :=
    Integrable.of_bound (by apply Measurable.aestronglyMeasurable; exact hφ.comp (show Measurable (fun I => a • s I) by unfold s; fun_prop))
      1 (ae_of_all _ fun _ => hb _)
  rw [show F.middleMean Δ n φ y = ∫ I, f (F.reversedWindow n I) ∂F.lettersZ from
    (F.reversedWindow_integral f).symm,integral_map (f := fun x => φ y ((Real.sqrt F.v * Real.sqrt n / Real.sqrt Δ) • x)) hm.aemeasurable
      (by apply Measurable.aestronglyMeasurable; exact hφ.comp (show Measurable (fun x : EuclideanSpace ℝ (Option (Fin k → Fin F.p)) => a • x) by fun_prop)),
    ← integral_sub h1 h2]
  refine le_trans (integral_mono (h1.sub h2) (integrable_const
    ((Fintype.card (Option (Fin k → Fin F.p)) : ℝ) * k / Real.sqrt Δ)) fun I => ?_) (by simp)
  refine (le_abs_self _).trans ?_
  have he := (hl y).dist_le_mul ((Real.sqrt Δ)⁻¹ • F.middleMark k (F.reversedWindow n I)) (a • s I)
  rw [Real.dist_eq,NNReal.coe_one,one_mul] at he
  exact he.trans (F.middle_scaled hk hv hn Δ I)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
