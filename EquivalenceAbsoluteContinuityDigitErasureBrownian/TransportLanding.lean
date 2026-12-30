/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TransportMetric
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TransportShell

/-!
# Matching the entrance and normalized vector on a source shell
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
variable {Ω E : Type} [MeasurableSpace Ω] [PseudoMetricSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- Coupling step of Lemma 16(b). The target can contain the next integer
source together with the Gaussian. Keep its entire joint law, and charge
the cemetery separately to the source. -/
theorem shell_transport (Q : Measure Ω) [IsProbabilityMeasure Q] {X : ℝ} (hX : 1 ≤ X)
    (y : ℝ) (V : ℕ → E) {B : Ω → Height} {Z : Ω → E}
    (hB : Measurable B) (hZ : Measurable Z) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (ht : ∀ φ : Height → E → ℝ, (∀ h x, φ h x ∈ Set.Icc (0 : ℝ) 1) →
      (∀ h x z, |φ h x - φ h z| ≤ dist x z) →
      (∫ n, φ (F.hit y n) (V n) ∂shell X) ≤ (∫ ω, φ (B ω) (Z ω) ∂Q) + r ^ 2) :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (μ : Measure Ξ) (N : Ξ → ℕ) (T : Ξ → Ω),
      IsProbabilityMeasure μ ∧ MeasurePreserving N μ (shell X) ∧ MeasurePreserving T μ Q ∧
      μ.real {p | F.tau y (N p) = ⊤ ∨ F.hit y (N p) ≠ B (T p) ∨
        r < dist (V (N p)) (Z (T p))} ≤ (shell X).real {n | F.tau y n = ⊤} + r := by
  obtain ⟨I,mI,fI,nI,sI,P,L,hP,hL⟩ := shell_finite_law hX
  have : MeasurableSingletonClass Height := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have := height_countable
  have htest (φ : Height → E → ℝ) (hφ : ∀ h x, φ h x ∈ Set.Icc (0 : ℝ) 1)
      (hl : ∀ h x z, |φ h x - φ h z| ≤ dist x z) :
      (∫ i, φ (F.hit y (L i)) (V (L i)) ∂P) ≤ (∫ ω, φ (B ω) (Z ω) ∂Q) + r ^ 2 := by
    have hm := measurable_of_countable fun n => φ (F.hit y n) (V n)
    exact (hL.hasLaw.integral_comp hm.aestronglyMeasurable).trans_le (ht φ hφ hl)
  obtain ⟨μ,hμ,h1,h2,he⟩ :=
    labelled_transport P Q (F.hit y ∘ L) (V ∘ L) hB hZ hr hr' htest
  have hn : MeasurePreserving (L ∘ Prod.fst) μ (shell X) :=
    hL.comp (show MeasurePreserving Prod.fst μ P from ⟨measurable_fst,h1⟩)
  refine ⟨I × Ω,inferInstance,μ,L ∘ Prod.fst,Prod.snd,hμ,hn,⟨measurable_snd,h2⟩,?_⟩
  have hnull := map_measureReal_apply (μ := μ) hn.measurable
    (s := {n | F.tau y n = ⊤}) MeasurableSet.of_discrete
  rw [hn.map_eq] at hnull
  exact (measureReal_union_le _ _).trans (add_le_add hnull.symm.le he)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
