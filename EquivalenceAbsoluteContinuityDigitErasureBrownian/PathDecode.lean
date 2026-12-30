/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PathSample
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Recovering continuous paths from dense observations
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
open TopologicalSpace
variable {Ω Ω' ι : Type} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {G : unitInterval → Ω → EuclideanSpace ℝ ι}
  {H : unitInterval → Ω' → EuclideanSpace ℝ ι}
  {S : Matrix ι ι ℝ}

theorem path_embedding : MeasurableEmbedding
    (fun g : C(unitInterval, EuclideanSpace ℝ ι) => pathSample g) := by
  apply Continuous.measurableEmbedding
  · unfold pathSample
    fun_prop
  intro g h he
  apply DFunLike.ext'
  exact (denseRange_denseSeq unitInterval).equalizer g.continuous h.continuous
    (funext fun n => by ext i; exact congrFun he (n,i))

/-- Reconstruct a continuous path from the sampled scalar coordinates.
The value off the image of the embedding is immaterial. -/
noncomputable def decodePath (g : unitInterval → EuclideanSpace ℝ ι) :
    C(unitInterval, EuclideanSpace ℝ ι) :=
  path_embedding.invFun (pathSample g)

theorem measurable_decodePath : Measurable (decodePath (ι := ι)) :=
  path_embedding.measurable_invFun.comp measurable_pathSample

theorem decodePath_eq {g : unitInterval → EuclideanSpace ℝ ι} (hg : Continuous g) :
    ⇑(decodePath g) = g := by
  exact congrArg DFunLike.coe (path_embedding.leftInverse_invFun
    (⟨g,hg⟩ : C(unitInterval, EuclideanSpace ℝ ι)))

theorem decoded_law (hg : IsBrownianCov G S P) (hh : IsBrownianCov H S Q) :
    IdentDistrib (fun ω => decodePath (fun t => G t ω))
      (fun ω => decodePath (fun t => H t ω)) P Q :=
  (pathSample_law hg hh).comp path_embedding.measurable_invFun

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
