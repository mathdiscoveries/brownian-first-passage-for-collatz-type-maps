/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Hoeffding
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Skip

/-!
# Uniform window laws and the centered coordinates of Lemma 2(a)
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped NNReal ENNReal

theorem iIndepFun_lettersZ :
    iIndepFun (fun i (I : ℤ → Fin F.p) => I i) F.lettersZ := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), Measure.map_id']
  unfold lettersZ
  congr 1
  funext i
  exact ((measurePreserving_eval_infinitePi
    (fun _ => uniformOn (Set.univ : Set (Fin F.p))) i).map_eq).symm

/-- Read the length-k word starting at the integer index i. -/
def windowZ (k : ℕ) (i : ℤ) (I : ℤ → Fin F.p) : Fin k → Fin F.p :=
  fun l => I (i + l.val)

theorem windowZ_measurable (k : ℕ) (i : ℤ) : Measurable (F.windowZ k i) :=
  by unfold windowZ; fun_prop

theorem windowZ_law (k : ℕ) (i : ℤ) :
    IdentDistrib (F.windowZ k i) (fun (J : ℕ → Fin F.p) (l : Fin k) => J l)
      F.lettersZ F.letters := by
  refine ⟨(F.windowZ_measurable k i).aemeasurable, (F.measurable_restrict k).aemeasurable, ?_⟩
  have h := F.iIndepFun_lettersZ.precomp (g := fun l : Fin k => i + (l.val : ℤ))
    (by intro a b hab; exact Fin.ext (by dsimp at hab; omega))
  have h' := F.iIndepFun_letters.precomp (g := fun l : Fin k => l.val) Fin.val_injective
  refine (h.map_fun_eq_pi_map (by intro l; exact (measurable_pi_apply _).aemeasurable)).trans ?_
  refine Eq.trans ?_ (h'.map_fun_eq_pi_map
    (by intro l; exact (measurable_pi_apply _).aemeasurable)).symm
  congr 1
  funext l
  unfold letters lettersZ
  exact (measurePreserving_eval_infinitePi _ _).map_eq.trans
    (measurePreserving_eval_infinitePi (fun _ : ℕ => uniformOn (Set.univ : Set (Fin F.p))) l.val).map_eq.symm

/-- Uncentered coordinate, used for the common Hoeffding bound. -/
noncomputable def rawWindow {k : ℕ} (hk : 1 ≤ k) (o : Option (Fin k → Fin F.p))
    (u : Fin k → Fin F.p) : ℝ :=
  match o with
  | none => F.d (u ⟨0, hk⟩)
  | some w => if u = w then 1 else 0

theorem Yvec_center {k : ℕ} (hk : 1 ≤ k) (i : ℤ) (I : ℤ → Fin F.p)
    (o : Option (Fin k → Fin F.p)) :
    F.Yvec k i I o = F.rawWindow hk o (F.windowZ k i I) -
      ∫ J, F.rawWindow hk o (F.windowZ k i J) ∂F.lettersZ := by
  change _ = _ - ∫ J, (F.rawWindow hk o ∘ F.windowZ k i) J ∂F.lettersZ
  rw [((F.windowZ_law k i).comp (measurable_of_finite (F.rawWindow hk o))).integral_eq]
  cases o with
  | none =>
    simpa [rawWindow, windowZ, Function.comp_def, Yvec] using
      congrArg (fun x => (F.d (I i) : ℝ) - x) F.integral_d_letters.symm
  | some w =>
    let E := (fun (J : ℕ → Fin F.p) (l : Fin k) => J l) ⁻¹' {w}
    have hE : MeasurableSet E := F.measurable_restrict k (measurableSet_singleton _)
    have heq : F.rawWindow hk (some w) ∘ (fun (J : ℕ → Fin F.p) (l : Fin k) => J l) =
        E.indicator (fun _ => (1 : ℝ)) := by
      funext J
      simp [rawWindow, E, Set.indicator]
    rw [heq, integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
    have he : F.letters.real E = ((F.p : ℝ)^k)⁻¹ := by
      rw [measureReal_def, F.letters_restrict_preimage k w]
      simp
    rw [he]
    simp only [Yvec, rawWindow, show F.windowZ k i I = w ↔
      ∀ l : Fin k, I (i + l.val) = w l from funext_iff]

theorem Yvec_mgf {k : ℕ} (hk : 1 ≤ k) (i : ℤ) (o : Option (Fin k → Fin F.p)) :
    HasSubgaussianMGF (fun I => F.Yvec k i I o)
      ((‖(F.dstar : ℝ) + 1‖₊ / 2) ^ 2) F.lettersZ := by
  simp_rw [F.Yvec_center hk]
  have hb : ∀ u, F.rawWindow hk o u ∈ Set.Icc 0 ((F.dstar : ℝ) + 1) := by
    intro u
    cases o with
    | none =>
      exact ⟨(F.d_mem_Icc _).1, (F.d_mem_Icc _).2.trans (by linarith)⟩
    | some w =>
      simp only [rawWindow]
      split <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) F.dstar]
  simpa only [sub_zero] using hasSubgaussianMGF_of_mem_Icc (μ := F.lettersZ)
    (X := fun J => F.rawWindow hk o (F.windowZ k i J))
    ((measurable_of_finite (F.rawWindow hk o)).comp (F.windowZ_measurable k i)).aemeasurable
    (ae_of_all _ fun I => hb (F.windowZ k i I))

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
