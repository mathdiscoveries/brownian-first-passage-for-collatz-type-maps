/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PathGaussian
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Law of the countable observations of a Brownian path
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
open scoped ProbabilityTheory
variable {Ω Ω' ι : Type} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {G : unitInterval → Ω → EuclideanSpace ℝ ι}
  {H : unitInterval → Ω' → EuclideanSpace ℝ ι}
  {S : Matrix ι ι ℝ}

/-- Record scalar coordinates at a countable dense set of times. -/
noncomputable def pathSample (g : unitInterval → EuclideanSpace ℝ ι) (a : ℕ × ι) : ℝ :=
  g (TopologicalSpace.denseSeq unitInterval a.1) a.2

omit [Fintype ι] in
theorem measurable_pathSample :
    Measurable (pathSample (ι := ι)) := by
  unfold pathSample
  fun_prop

omit [IsProbabilityMeasure P] in
theorem gaussian_pathSample (hg : IsBrownianCov G S P) :
    IsGaussianProcess (fun a ω => pathSample (fun t => G t ω) a) P :=
  (hg.gaussian.comp_right (fun a : ℕ × ι => TopologicalSpace.denseSeq unitInterval a.1)).comp_left
    (fun a => PiLp.proj 2 (fun _ => ℝ) a.2)

theorem pathSample_law (hg : IsBrownianCov G S P) (hh : IsBrownianCov H S Q) :
    IdentDistrib (fun ω => pathSample (fun t => G t ω))
      (fun ω => pathSample (fun t => H t ω)) P Q := by
  have hx := gaussian_pathSample hg
  have hy := gaussian_pathSample hh
  have hX : AEMeasurable (fun ω => pathSample (fun t => G t ω)) P :=
    .of_eval fun i => hx.aemeasurable i
  have hY : AEMeasurable (fun ω => pathSample (fun t => H t ω)) Q :=
    .of_eval fun i => hy.aemeasurable i
  refine ⟨hX,hY,?_⟩
  have he (I) := gaussian_restrict_eq hx hy (fun a => (hg.mean _ _).trans (hh.mean _ _).symm)
    (fun a b => by
      rw [covariance_eq_sub (hx.hasGaussianLaw_eval a).memLp_two (hx.hasGaussianLaw_eval b).memLp_two,
        covariance_eq_sub (hy.hasGaussianLaw_eval a).memLp_two (hy.hasGaussianLaw_eval b).memLp_two]
      simp only [pathSample,Pi.mul_apply]
      rw [hg.mean,hh.mean,hg.cov,hh.cov,zero_mul,zero_mul]) I
  have h := isProjectiveLimit_map hX
  simp_rw [he] at h
  exact h.unique (isProjectiveLimit_map hY)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
