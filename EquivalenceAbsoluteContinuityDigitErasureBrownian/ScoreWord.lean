/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ScoreMoment
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ScoreSplit

/-!
# Finite realization of the projected scores
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Finite prefix of the two-sided letters, padded on the right. -/
def scoreWord (m : ℕ) (I : ℤ → Fin F.p) (j : Fin (2*m+1)) := I j.val

theorem scoreWord_preserving (m : ℕ) :
    MeasurePreserving (F.scoreWord m) F.lettersZ (F.circleLaw m) :=
  ⟨by unfold scoreWord; fun_prop,rfl⟩

/-- Scores on the finite sample space for the recurrence. -/
noncomputable def wordScore {k : ℕ} (θ : Option (Fin k → Fin F.p) → ℝ)
    (n i : ℕ) (u : Fin (2*(n+k)+1) → Fin F.p) :=
  F.score θ i (F.circleRead (n+k) 0 u)

theorem wordScore_read {k : ℕ} (hk : 1 ≤ k) (θ : Option (Fin k → Fin F.p) → ℝ)
    {n i : ℕ} (hi : i < n) (I : ℤ → Fin F.p) :
    F.wordScore θ n i (F.scoreWord (n+k) I) = F.score θ i I := by
  apply F.score_local hk
  intro j hj
  have h := mem_Ico.mp hj
  simp only [circleRead, cyclicIndex,zero_add,scoreWord,Int.emod_eq_of_lt
    (by omega : 0 ≤ j) (by omega : j < 2*(((n+k:ℕ):ℤ))+1),Int.toNat_of_nonneg
      (by omega : 0 ≤ j)]

theorem scoreWord_indep {m : ℕ} (f g : (Fin (2*m+1) → Fin F.p) → ℝ)
    (h : IndepFun (fun I => f (F.scoreWord m I)) (fun I => g (F.scoreWord m I)) F.lettersZ) :
    IndepFun f g (F.circleLaw m) := by
  have hm := (F.scoreWord_preserving m).measurable
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aemeasurable, ← (F.scoreWord_preserving m).map_eq,
    Measure.map_map (measurable_of_finite _) hm, Measure.map_map (measurable_of_finite _) hm,
    Measure.map_map (measurable_of_finite _) hm]
  exact h.map_prod_eq_prod_map_map ((measurable_of_finite f).comp hm).aemeasurable
    ((measurable_of_finite g).comp hm).aemeasurable

theorem scoreWord_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {m : ℕ} (f : (Fin (2*m+1) → Fin F.p) → E) :
    (∫ u, f u ∂F.circleLaw m) = ∫ I, f (F.scoreWord m I) ∂F.lettersZ := by
  rw [← (F.scoreWord_preserving m).map_eq]
  exact integral_map (F.scoreWord_preserving m).measurable.aemeasurable
    (measurable_of_finite _).aestronglyMeasurable

theorem wordScore_pair {k : ℕ} (hk : 1 ≤ k) (θ : Option (Fin k → Fin F.p) → ℝ)
    {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (∫ u, F.wordScore θ n i u * F.wordScore θ n j u ∂F.circleLaw (n+k)) =
      F.lagMoment θ ((j:ℤ)-i) := by
  rw [F.scoreWord_integral]
  simp only [F.wordScore_read hk θ hi,F.wordScore_read hk θ hj,F.lagMoment_origin θ hk]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
