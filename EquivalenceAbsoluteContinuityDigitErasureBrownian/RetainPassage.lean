/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainSum

/-!
# Integrating a test on the passage partition
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Recover the forward word counts exactly from the inverse code. -/
theorem reverse_mark {x n : ℕ} {Y : ℝ} (ht : F.tau Y x = n)
    (k m : ℕ) (δ : ℝ) (w : Fin k → Fin F.p) :
    (F.marks k δ n m (F.extendWord (F.reverseCode n x))).counts w = F.wordCount k Y x w := by
  change listWordCount k (F.forwardString n (F.extendWord (F.reverseCode n x))) w = _
  unfold listWordCount wordCount
  rw [ht, ENat.toNat_natCast,F.forwardString_length]
  congr 1
  ext a
  simp only [mem_filter]
  refine and_congr_right fun _ => and_congr_right fun ha => forall_congr' fun i => ?_
  have hi : a+i.val < n := by omega
  rw [F.forwardString_getElem?,ite_eq_left hi,← (F.reverseCode_eq_iff n x _).mp rfl _ hi]
  simp

theorem reverse_fullMark {x n : ℕ} {Y : ℝ} (ht : F.tau Y x = n)
    (k m : ℕ) (δ X : ℝ) :
    F.fullMark (Real.log (X/Y)) n (F.marks k δ n m (F.extendWord (F.reverseCode n x))) =
      F.Vk k X x Y := by
  ext o
  cases o <;> simp [fullMark,Vk,ht,F.reverse_mark ht]

/-- Integrate a bounded passage statistic by partitioning at the
time, inverse code and landing height. -/
theorem marked_passage_sum {X Y : ℝ} (I S : Finset ℕ)
    {f : ℕ → ℝ} (hf : Integrable f (shell X))
    (g : (n : ℕ) → (Fin n → Fin F.p) → ℕ → ℝ)
    (hg : ∀ x n y : ℕ, F.tau Y x = n → F.hit Y x = .height y → f x = g n (F.reverseCode n x) y) :
    (∑ n ∈ I, ∑ w : Fin n → Fin F.p, ∑ y ∈ S, g n w y * F.passageMass X Y n w y) =
      ∫ x in {x | ∃ n ∈ I, F.tau Y x = n ∧ ∃ y ∈ S, F.hit Y x = .height y}, f x ∂shell X := by
  let E (n : ℕ) := {x | F.tau Y x = n ∧ ∃ y ∈ S, F.hit Y x = .height y}
  have hd : Set.PairwiseDisjoint (↑I) E := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hi hj => hij (by exact_mod_cast hi.1.symm.trans hj.1)
  rw [show {x | ∃ n ∈ I, F.tau Y x = n ∧ ∃ y ∈ S, F.hit Y x = .height y} =
      ⋃ n ∈ I, E n by ext; simp only [Set.mem_iUnion,E,Set.mem_ofPred_eq,exists_prop],
    integral_biUnion_finset _ (fun _ _ => (Set.to_countable _).measurableSet) hd
      (fun _ _ => hf.integrableOn)]
  refine sum_congr rfl fun n _ => ?_
  let G (w : Fin n → Fin F.p) := {x | x ∈ E n ∧ F.reverseCode n x = w}
  have hgd : Set.PairwiseDisjoint (↑(univ : Finset (Fin n → Fin F.p))) G := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hi hj => hij (hi.2.symm.trans hj.2)
  conv_rhs =>
    rw [show E n = ⋃ w ∈ univ, G w by ext; simp [G],
      integral_biUnion_finset _ (fun _ _ => (Set.to_countable _).measurableSet) hgd
      (fun _ _ => hf.integrableOn)]
  refine sum_congr rfl fun w _ => ?_
  let H (y : ℕ) := {x | F.tau Y x = n ∧ F.hit Y x = .height y ∧ F.reverseCode n x = w}
  have hh : Set.PairwiseDisjoint (↑S) H := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hi hj => hij (Height.height.inj (hi.2.1.symm.trans hj.2.1))
  have heq : G w = ⋃ y ∈ S, H y := by
    ext
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq,G,E,H]
    grind
  rw [heq, integral_biUnion_finset S (fun _ _ => (Set.to_countable _).measurableSet) hh
    (fun _ _ => hf.integrableOn)]
  refine sum_congr rfl fun y _ => ?_
  have hcell : Set.EqOn f (fun _ => g n w y) (H y) := by
    rintro x ⟨hx,hy,hw⟩
    exact (hg x n y hx hy).trans (by rw [hw])
  rw [setIntegral_congr_fun (Set.to_countable _).measurableSet hcell,
    setIntegral_const,smul_eq_mul,mul_comm]
  rfl

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
