/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainPassage

/-!
# Truncation of a bounded test at the local passage window
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Marked version of the passage truncation for the entire height band. -/
theorem marked_truncation {R Δ K : ℝ} (hv : 0 < F.v) (hR : 1 ≤ Real.exp R)
    (hΔ : 0 < Δ) (hw : Real.sqrt Δ * Real.log Δ * (2*F.v) ≤ Δ)
    {k : ℕ} (δ : ℝ) (m : ℕ)
    (φ : Height → EuclideanSpace ℝ (Option (Fin k → Fin F.p)) → ℝ)
    (hφ : ∀ y x, |φ y x| ≤ 1) :
    let Y := Real.exp (R-Δ)
    |(∫ x, φ (F.hit Y x) ((Real.sqrt Δ)⁻¹ • F.Vk k (Real.exp R) x Y) ∂shell (Real.exp R)) -
      ∑ n ∈ F.timeBand Δ, ∑ w : Fin n → Fin F.p, ∑ y ∈ F.heightBand Y Set.univ,
        F.fullTest δ Δ n m (fun y => φ (.height y)) (F.extendWord w) y *
          F.passageMass (Real.exp R) Y n w y| ≤
      (shell (Real.exp R)).real {x | ¬ F.LocalPassage 1 K R Δ x} := by
  intro Y
  let X := Real.exp R
  have := isProbabilityMeasure_shell hR
  let f := fun x => φ (F.hit Y x) ((Real.sqrt Δ)⁻¹ • F.Vk k X x Y)
  have hf : ∀ᵐ x ∂shell X, ‖f x‖ ≤ 1 :=
    Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hφ ..
  have hi := Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable 1 hf
  let g := fun (n : ℕ) (w : Fin n → Fin F.p) =>
    F.fullTest δ Δ n m (fun y => φ (.height y)) (F.extendWord w)
  have hlog : Real.log (X/Y) = Δ := by
    unfold X Y
    rw [← Real.exp_sub,Real.log_exp]
    ring
  have hg (x n y : ℕ) (ht : F.tau Y x = n) (hy : F.hit Y x = .height y) :
      f x = g n (F.reverseCode n x) y := by
    have heq := F.reverse_fullMark ht k m δ X
    rw [hlog] at heq
    simp only [f,g,fullTest,hy,heq]
  rw [F.marked_passage_sum _ _ hi g hg,← Real.norm_eq_abs]
  refine (norm_integral_sub_setIntegral_le hf (Set.to_countable _).measurableSet hi).trans ?_
  rw [mul_one,measureReal_compl (Set.to_countable _).measurableSet,probReal_univ]
  have h := F.passage_truncation (K := K) hv hR hΔ hw Set.univ
  dsimp only at h
  rw [F.passage_sum hR,map_measureReal_apply (measurable_of_countable _)
    MeasurableSet.univ,Set.preimage_univ,probReal_univ] at h
  exact (le_abs_self _).trans h

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
