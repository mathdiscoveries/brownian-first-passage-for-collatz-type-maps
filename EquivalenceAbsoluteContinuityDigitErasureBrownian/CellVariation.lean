/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ErasureSteps

/-!
# Event total variation controls sums on marked residue grids
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
local notation:max "𝓔" q:max => AdicCompletion.eval (Ideal.span {((q : ℕ) : ℤ)}) ℤ

/-- For R2 split a finite family of disjoint cells by the sign of the change in mass. -/
theorem disjoint_mass_le {α ι : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (I : Finset ι) (C : ι → Set α)
    (hC : ∀ i, MeasurableSet (C i)) (hd : Set.PairwiseDisjoint (↑I) C) :
    ∑ i ∈ I, |P.real (C i) - Q.real (C i)| ≤ 2 * tvSup P Q := by
  classical
  let D := fun i => P.real (C i) - Q.real (C i)
  have hs : ∀ J : Finset ι, J ⊆ I → |∑ i ∈ J, D i| ≤ tvSup P Q := by
    intro J hJ
    have hj : Set.PairwiseDisjoint (↑J) C := fun _ ha _ hb h => hd (hJ ha) (hJ hb) h
    unfold D
    rw [sum_sub_distrib, ← measureReal_biUnion_finset hj (fun i _ => hC i)
      (fun _ _ => measure_ne_top P _), ← measureReal_biUnion_finset hj (fun i _ => hC i)
      (fun _ _ => measure_ne_top Q _)]
    exact le_tvSup P Q (MeasurableSet.biUnion J.countable_toSet fun i _ => hC i)
  let A := fun i => 0 ≤ D i
  change ∑ i ∈ I, |D i| ≤ _
  rw [← sum_filter_add_sum_filter_not I A, two_mul]
  apply add_le_add
  · refine le_trans (le_of_eq (sum_congr rfl fun i hi => abs_of_nonneg
      (show 0 ≤ D i from (mem_filter.mp hi).2))) ?_
    exact (le_abs_self _).trans (hs _ (filter_subset ..))
  · have h : ∑ i ∈ I.filter (fun i => ¬ A i), |D i| =
        -(∑ i ∈ I.filter (fun i => ¬ A i), D i) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i hi => abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2)
    rw [h]
    exact (neg_le_abs _).trans (hs _ (filter_subset ..))

/-- A finite grid of marked cells, with the factor two for event total variation. -/
theorem sum_cells_le_markedTV (hq : 0 < F.q) (k : ℕ) (δ : ℝ) (n m L : ℕ)
    (S : Finset (Marks F.p k)) :
    ∑ μ ∈ S, ∑ y ∈ range (F.q ^ L),
      |(F.markedLaw k δ n m).real ({μ} ×ˢ cyl F.q L (𝓔 F.q L (y : QAdic F.q))) -
       (F.refreshedLaw k δ n m).real ({μ} ×ˢ cyl F.q L (𝓔 F.q L (y : QAdic F.q)))| ≤
    2 * F.markedTV k δ n m := by
  classical
  have : DiscreteMeasurableSpace (Marks F.p k) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have := F.isProbabilityMeasure_erasureSpace hq
  have : IsProbabilityMeasure (F.markedLaw k δ n m) := by unfold markedLaw; infer_instance
  have : IsProbabilityMeasure (F.refreshedLaw k δ n m) := by unfold refreshedLaw; infer_instance
  let C : Marks F.p k × ℕ → Set (Marks F.p k × QAdic F.q) :=
    fun z => {z.1} ×ˢ cyl F.q L (𝓔 F.q L (z.2 : QAdic F.q))
  have h := disjoint_mass_le (F.markedLaw k δ n m) (F.refreshedLaw k δ n m)
    (S ×ˢ range (F.q ^ L)) C (fun z => (measurableSet_singleton _).prod (measurableSet_cyl _ _))
  rw [sum_product] at h
  apply h
  rintro ⟨μ,z⟩ ha ⟨ν,w⟩ hb hne
  rw [Function.onFun, Set.disjoint_left]
  rintro ⟨a,x⟩ ⟨ha1,ha2⟩ ⟨hb1,hb2⟩
  have e1 : a = μ := ha1
  have e2 : a = ν := hb1
  have e3 : 𝓔 F.q L x = 𝓔 F.q L (z : QAdic F.q) := ha2
  have e4 : 𝓔 F.q L x = 𝓔 F.q L (w : QAdic F.q) := hb2
  exact hne (Prod.ext (e1.symm.trans e2) (natCast_eq_of_eval_eq
    (mem_range.mp (mem_product.mp ha).2) (mem_range.mp (mem_product.mp hb).2)
    (e3.symm.trans e4)))

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
