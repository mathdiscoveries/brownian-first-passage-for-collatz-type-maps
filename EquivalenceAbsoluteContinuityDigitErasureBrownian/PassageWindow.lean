/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.LocalPassage
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.InverseWeight

/-!
# Restricting the height marginal to the passage window
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Positive times in the local passage window. -/
noncomputable def timeBand (Δ : ℝ) : Finset ℕ :=
  (range (⌊Δ/F.v + Real.sqrt Δ * Real.log Δ⌋₊ + 1)).filter
    fun n => 1 ≤ n ∧ |(n:ℝ) - Δ/F.v| ≤ Real.sqrt Δ * Real.log Δ

open Classical in
/-- The part of the landing band selected by an event of heights. -/
noncomputable def heightBand (Y : ℝ) (A : Set Height) : Finset ℕ :=
  (range (⌊Y⌋₊ + 1)).filter
    fun y => Y / (2 * F.p) ≤ (y:ℝ) ∧ (y:ℝ) ≤ Y ∧ Height.height y ∈ A

theorem mem_timeBand {n : ℕ} {Δ : ℝ} :
    n ∈ F.timeBand Δ ↔ 1 ≤ n ∧ |(n:ℝ) - Δ/F.v| ≤ Real.sqrt Δ * Real.log Δ := by
  rw [timeBand,mem_filter]
  exact and_iff_right_of_imp fun h => mem_range.mpr (Nat.lt_succ_of_le
    (Nat.le_floor (by linarith [(abs_le.mp h.2).2])))

theorem mem_heightBand {y : ℕ} {Y : ℝ} {A : Set Height} :
    y ∈ F.heightBand Y A ↔ Y / (2 * F.p) ≤ (y:ℝ) ∧ (y:ℝ) ≤ Y ∧ Height.height y ∈ A := by
  classical
  rw [heightBand,mem_filter]
  exact and_iff_right_of_imp fun h => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h.2.1))

/-- Collapse the disjoint sums before charging the probability of a bad passage. -/
theorem passage_sum {X : ℝ} (hX : 1 ≤ X) (Y : ℝ) (I S : Finset ℕ) :
    (∑ n ∈ I, ∑ w : Fin n → Fin F.p, ∑ y ∈ S, F.passageMass X Y n w y) =
      (shell X).real {x | ∃ n ∈ I, F.tau Y x = n ∧ ∃ y ∈ S, F.hit Y x = .height y} := by
  have := isProbabilityMeasure_shell hX
  let E (n : ℕ) := {x | F.tau Y x = n ∧ ∃ y ∈ S, F.hit Y x = .height y}
  have hd : Set.PairwiseDisjoint (↑I) E := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hi hj => hij (by exact_mod_cast hi.1.symm.trans hj.1)
  rw [show {x | ∃ n ∈ I, F.tau Y x = n ∧ ∃ y ∈ S, F.hit Y x = .height y} =
      ⋃ n ∈ I, E n by ext; simp only [Set.mem_iUnion,E,Set.mem_ofPred_eq,exists_prop],
    measureReal_biUnion_finset hd (fun _ _ => (Set.to_countable _).measurableSet)]
  refine sum_congr rfl fun n _ => ?_
  let G (w : Fin n → Fin F.p) := {x | x ∈ E n ∧ F.reverseCode n x = w}
  have hg : Set.PairwiseDisjoint (↑(univ : Finset (Fin n → Fin F.p))) G := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hi hj => hij (hi.2.symm.trans hj.2)
  conv_rhs =>
    rw [show E n = ⋃ w ∈ univ, G w by ext; simp [G],
      measureReal_biUnion_finset hg (fun _ _ => (Set.to_countable _).measurableSet)]
  refine sum_congr rfl fun w _ => ?_
  let H (y : ℕ) := {x | F.tau Y x = n ∧ F.hit Y x = .height y ∧ F.reverseCode n x = w}
  have hh : Set.PairwiseDisjoint (↑S) H := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hi hj => hij (Height.height.inj (hi.2.1.symm.trans hj.2.1))
  change ∑ y ∈ S, (shell X).real (H y) = _
  rw [← measureReal_biUnion_finset hh (fun _ _ => (Set.to_countable _).measurableSet)]
  congr 1
  ext
  simp only [Set.mem_iUnion,Set.mem_ofPred_eq,G,E,H]
  grind

/-- Truncation in the first line of the proof of Lemma 15, for a height event. -/
theorem passage_truncation {R Δ K : ℝ} (hv : 0 < F.v) (hR : 1 ≤ Real.exp R)
    (hΔ : 0 < Δ) (hw : Real.sqrt Δ * Real.log Δ * (2*F.v) ≤ Δ)
    (A : Set Height) :
    let Y := Real.exp (R-Δ)
    |((shell (Real.exp R)).map (F.hit Y)).real A -
      ∑ n ∈ F.timeBand Δ, ∑ w : Fin n → Fin F.p, ∑ y ∈ F.heightBand Y A,
        F.passageMass (Real.exp R) Y n w y| ≤
      (shell (Real.exp R)).real {x | ¬ F.LocalPassage 1 K R Δ x} := by
  let Y := Real.exp (R-Δ)
  have := isProbabilityMeasure_shell hR
  dsimp only
  rw [F.passage_sum hR,Measure.real,Measure.map_apply (measurable_of_countable _)
    MeasurableSpace.measurableSet_top]
  let E := F.hit Y ⁻¹' A
  let G := {x | ∃ n ∈ F.timeBand Δ, F.tau Y x = n ∧
    ∃ y ∈ F.heightBand Y A, F.hit Y x = .height y}
  let B := {x | ¬ F.LocalPassage 1 K R Δ x}
  have h1 : G ⊆ E := by
    rintro x ⟨n,_,_,y,hy,h⟩
    change F.hit Y x ∈ A
    rw [h]
    exact (F.mem_heightBand.mp hy).2.2
  have h2 : E ⊆ G ∪ B := by
    intro x hx
    by_cases hp : F.LocalPassage 1 K R Δ x
    · obtain ⟨n,hn,hy,hy',ht,_⟩ := hp Y le_rfl (Real.exp_le_exp.mpr (by linarith))
      rw [show Real.log (Real.exp R / Y) = Δ by
        unfold Y; rw [← Real.exp_sub,Real.log_exp]; ring] at ht
      have hn1 : 1 ≤ n := by
        by_contra! h
        rw [show n = 0 by omega,Nat.cast_zero,zero_sub,abs_neg,
          abs_of_pos (div_pos hΔ hv)] at ht
        nlinarith [(div_le_iff₀ hv).mp ht]
      have he : F.hit Y x = .height (F.T^[n] x) := by simp [hit,hn]
      exact Or.inl ⟨n,F.mem_timeBand.mpr ⟨hn1,ht⟩,hn,_,F.mem_heightBand.mpr
        ⟨hy,hy',he ▸ (show F.hit Y x ∈ A from hx)⟩,he⟩
    exact Or.inr hp
  let μ := shell (Real.exp R)
  change |μ.real E - μ.real G| ≤ μ.real B
  rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono h1))]
  exact sub_le_iff_le_add'.mpr ((measureReal_mono h2).trans (measureReal_union_le _ _))
end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
