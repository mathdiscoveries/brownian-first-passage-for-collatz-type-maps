/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MotionIndependent
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Entrance

/-!
# Coupling on a remaining interval of log heights
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- A uniform-error comparison on the remaining logarithmic interval.
Time zero is at height exp R and the source can be slightly above it. -/
def BlockGood (k : ℕ) (y R T E : ℝ) (x : ℕ) (z : Height)
    (G : ℝ → EuclideanSpace ℝ (Option (Fin k → Fin F.p))) : Prop :=
  F.tau y x ≠ ⊤ ∧ F.hit y x = z ∧
    ∀ u : ℝ, 0 ≤ u → u ≤ R →
      ‖F.Vk k (Real.exp T) x (max y (Real.exp (R-u))) - G u‖ ≤ E

/-- The comparison is made in a joint law with a prescribed independent landing. -/
def BlockLaw (k : ℕ) (μ : Measure Height) (y R T E p : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → ℕ)
      (Z : Ω → Height) (G : ℝ → Ω → EuclideanSpace ℝ (Option (Fin k → Fin F.p))),
      IsProbabilityMeasure P ∧ MeasurePreserving N P (shell (Real.exp T)) ∧
      MeasurePreserving Z P μ ∧ MotionData G (motionCov (F.SigmaCov k)) P ∧
      IndepFun Z (fun ω t => G t ω) P ∧
      P.real {ω | ¬ F.BlockGood k y R T E (N ω) (Z ω) (fun t => G t ω)} ≤ p

omit [IsProbabilityMeasure P] in
theorem pull_bad {f : Ω → Ξ} (hf : MeasurePreserving f P Q) {s : Set Ξ} {p : ℝ}
    (h : Q.real s ≤ p) : P.real (f ⁻¹' s) ≤ p := by
  rw [← hf.map_eq] at h
  exact (ENNReal.toReal_mono (by rw [hf.map_eq]; exact measure_ne_top _ _)
    (Measure.le_map_apply hf.measurable.aemeasurable s)).trans h

theorem charge_bad {s : Set Ω} {p q : ℝ} (h : P.real s ≤ p)
    {A : Ω → Prop} (hA : P.real {ω | ω ∉ s ∧ A ω} ≤ q) :
    P.real {ω | A ω} ≤ p + q :=
  (measureReal_mono (show {ω | A ω} ⊆ s ∪ {ω | ω ∉ s ∧ A ω} from
    fun ω ha => or_iff_not_imp_left.mpr fun hs => ⟨hs,ha⟩)).trans
    ((measureReal_union_le _ _).trans (add_le_add h hA))

theorem matched_tail {x x' : ℕ} {y z : ℝ} (hyz : y ≤ z) (he : F.hit z x = F.hit z x')
    (ht : F.tau y x' ≠ ⊤) : F.tau y x ≠ ⊤ ∧ F.hit y x = F.hit y x' := by
  have hh : F.hit y x = F.hit y x' := by rw [← F.hit_comp hyz x,he,F.hit_comp hyz x']
  refine ⟨fun hn => ?_,hh⟩
  rw [F.hit_eq_cemetery hn,hit,ite_eq_right ht] at hh
  contradiction

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
