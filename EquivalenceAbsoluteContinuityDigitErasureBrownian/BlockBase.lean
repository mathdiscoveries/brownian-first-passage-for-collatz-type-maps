/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BlockTerminal
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MotionTail
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.CircleCov

/-!
# Starting the backward coupling at the terminal interval
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- The transport property needed at a single step, with new source exp T. -/
def BlockMatch (k : ℕ) (D T' T r : ℝ) : Prop :=
    let Y := Real.exp (T-D)
    let X := Real.exp T
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {M : Ω → ℕ} {Z : Ω → EuclideanSpace ℝ (Option (Fin k → Fin F.p))},
      MeasurePreserving M P (shell (Real.exp T')) → Measurable Z →
      P.map (fun ω => (M ω,Z ω)) =
        (shell (Real.exp T')).prod (multivariateGaussian 0 (F.SigmaCov k)) →
      ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (Q : Measure Ξ) (N : Ξ → ℕ) (S : Ξ → Ω),
        IsProbabilityMeasure Q ∧ MeasurePreserving N Q (shell X) ∧ MeasurePreserving S Q P ∧
        Q.real {p | F.hit Y (N p) ≠ F.hit Y (M (S p)) ∨
          r < dist ((Real.sqrt D)⁻¹ • F.Vk k X (N p) Y) (Z (S p))} ≤ r

/-- A bound for maximum displacement at arbitrary positive durations. -/
def BlockTail (k : ℕ) (M b : ℝ) : Prop :=
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {X : ℝ → Ω → EuclideanSpace ℝ (Option (Fin k → Fin F.p))},
      MotionData X (motionCov (F.SigmaCov k)) P → ∀ l : ℝ, 0 < l →
      P.real {ω | ∃ t : ℝ, 0 ≤ t ∧ t ≤ l ∧ Real.sqrt l * M < ‖X t ω‖} ≤ b

theorem terminal_law (hv : 0 < F.v) {k : ℕ} (hk : 1 ≤ k)
    {T R y r A p E M b : ℝ} (hR : 0 < R) (ht : R ≤ T) (hy : 1 ≤ y)
    (hy' : y ≤ Real.exp R) (hr : 0 < r) (hr' : r ≤ 1)
    (μ : Measure Height) [IsProbabilityMeasure μ]
    (htv : tvSup ((shell (Real.exp T)).map (F.hit y)) μ ≤ r^2)
    (hp : (shell (Real.exp T)).real {x | F.tau y x = ⊤ ∨ A < ((F.tau y x).toNat : ℝ)} ≤ p)
    (hb : F.BlockTail k M b)
    (hE : Fintype.card (Option (Fin k → Fin F.p)) * (A+1+T/F.v) + Real.sqrt R * M ≤ E) :
    F.BlockLaw k μ y R T E (p+(p+r)+b) := by
  obtain ⟨Ω,m,P,N,Z,hP,hn,hz,he⟩ := F.terminal_transport (hR.le.trans ht) hr hr' μ htv hp
  obtain ⟨Ξ,n,Q,G,hQ,hg⟩ := motion_exists (F.sigma_posSemidef hk)
  refine ⟨Ω × Ξ,inferInstance,P.prod Q,N ∘ Prod.fst,Z ∘ Prod.fst,(fun t => G t ∘ Prod.snd),
    inferInstance,hn.comp measurePreserving_fst,hz.comp measurePreserving_fst,
    hg.pull measurePreserving_snd,indepFun_prod₀ hz.measurable.aemeasurable
      (show AEMeasurable (fun ω t => G t ω) Q from (Measurable.of_eval hg.meas).aemeasurable),?_⟩
  apply charge_bad (pull_bad measurePreserving_fst he)
  refine (measureReal_mono ?_).trans (pull_bad measurePreserving_snd (hb Q hg R hR))
  rintro ⟨ω,ξ⟩ ⟨hw,hf⟩
  by_contra h
  simp only [Set.mem_preimage,Set.mem_ofPred_eq,not_or,not_lt,ne_eq,not_not] at hw
  apply hf
  refine ⟨hw.1,hw.2.2,?_⟩
  intro u hu huR
  have ha : max y (Real.exp (R-u)) ≤ Real.exp T :=
    max_le (hy'.trans (Real.exp_le_exp.mpr ht)) (Real.exp_le_exp.mpr (by linarith))
  have hc : ‖G u ξ‖ ≤ Real.sqrt R * M := le_of_not_gt fun h' => h ⟨u,hu,huR,h'⟩
  exact (norm_sub_le ..).trans ((add_le_add
    (F.terminal_size hv hy (le_max_left ..) ha hw.1 hw.2.1 k) hc).trans hE)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
