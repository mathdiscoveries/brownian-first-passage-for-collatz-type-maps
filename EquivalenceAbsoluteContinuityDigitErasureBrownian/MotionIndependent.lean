/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MotionJoin

/-!
# Independence of the landing after concatenation
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
open scoped NNReal ProbabilityTheory
variable {ι Ω Ξ : Type} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {X : ℝ → Ω → EuclideanSpace ℝ ι} {Y : ℝ → Ξ → EuclideanSpace ℝ ι}
  {C D : ℝ → ℝ → ι → ι → ℝ} {S : Matrix ι ι ℝ}

omit [Fintype ι] in
theorem independent_extend {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {U : Ω → A} {V : Ω → B} (hu : Measurable U) (hv : Measurable V)
    (h : IndepFun U V P) (Q : Measure Ξ) [IsProbabilityMeasure Q] :
    IndepFun (U ∘ Prod.fst) (Prod.map V (id : Ξ → Ξ)) (P.prod Q) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hu.comp measurable_fst).aemeasurable
      (hv.prodMap measurable_id).aemeasurable, ← Measure.map_map hu measurable_fst,
    (measurePreserving_fst (μ := P) (ν := Q)).map_eq,
    ← Measure.map_prod_map _ _ hv measurable_id, Measure.map_id]
  have e := measurePreserving_prodAssoc (P.map U) (P.map V) Q
  rw [← e.map_eq, ← h.map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable,
    ← Measure.map_id (μ := Q), Measure.map_prod_map _ _ (hu.prodMk hv) measurable_id,
    Measure.map_map e.measurable ((hu.prodMk hv).prodMap measurable_id)]
  rw [Measure.map_id]
  rfl

theorem independent_pull {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {U : Ω → A} {V : Ω → B} {f : Ξ → Ω} (hu : Measurable U) (hv : Measurable V)
    (h : IndepFun U V P) (hf : MeasurePreserving f Q P) :
    IndepFun (U ∘ f) (V ∘ f) Q := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hu.comp hf.measurable).aemeasurable
    (hv.comp hf.measurable).aemeasurable, ← Measure.map_map hu hf.measurable,
    ← Measure.map_map hv hf.measurable,hf.map_eq,
    ← h.map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable]
  exact ((Measure.map_map (hu.prodMk hv) hf.measurable).symm.trans
    (congrArg (Measure.map (fun ω => (U ω,V ω))) hf.map_eq))

theorem independent_join {Z : Ω → Height} (hz : Measurable Z)
    (h : MotionData X C P) (g : MotionData Y D Q)
    (hi : IndepFun Z (fun ω t => X t ω) P) (l : ℝ) :
    IndepFun (Z ∘ Prod.fst) (fun ω t => motionJoin l X Y t ω) (P.prod Q) := by
  let f := fun (z : (ℝ → EuclideanSpace ℝ ι) × Ξ) (t : ℝ) =>
    z.1 (max 0 (t-l)) + Y (min t l) z.2
  have hm : Measurable f := Measurable.of_eval fun t =>
    ((measurable_pi_apply (max 0 (t-l))).comp measurable_fst).add ((g.meas (min t l)).comp measurable_snd)
  exact (independent_extend hz (Measurable.of_eval h.meas) hi Q).comp measurable_id hm

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
