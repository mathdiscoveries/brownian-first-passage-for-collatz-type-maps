/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WordConcentration

/-!
# Independent blocks within one residue class
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped NNReal

/-- The disjoint windows in one residue class give independent summands. -/
theorem Yvec_indep_sum {k : ℕ} (hk : 1 ≤ k) (z : ℤ) (i : ℕ) (S : Finset ℕ)
    (h : ∀ j ∈ S, i + k ≤ j ∨ j + k ≤ i) (o : Option (Fin k → Fin F.p)) :
    IndepFun (fun I => F.Yvec k (z + i) I o)
      (fun I => ∑ j ∈ S, F.Yvec k (z + j) I o) F.lettersZ := by
  let A (j : ℕ) := Ico (z + j) (z + j + k)
  let B := S.biUnion A
  have hd : Disjoint (A i) B := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp hx'
    have := h j hj
    simp only [A, mem_Ico] at hx hj'
    omega
  let fill (T : Finset ℤ) (a : T → Fin F.p) (l : ℤ) :=
    if hl : l ∈ T then a ⟨l, hl⟩ else F.res 0
  have hfill (j : ℕ) (T : Finset ℤ) (ht : A j ⊆ T) (I : ℤ → Fin F.p) :
      F.Yvec k (z + j) (fill T (fun l => I l)) o = F.Yvec k (z + j) I o := by
    rw [F.Yvec_center hk, F.Yvec_center hk]
    have heq : F.windowZ k (z + j) (fill T (fun l => I l)) = F.windowZ k (z + j) I := by
      funext l
      have hl : z + j + l.val ∈ T := ht (mem_Ico.mpr (by omega))
      simp [windowZ, fill, hl]
    rw [heq]
  have hi := F.iIndepFun_lettersZ.indepFun_finset (A i) B hd (fun _ => measurable_pi_apply _)
  have hh := hi.comp
    (measurable_of_finite (fun a => F.Yvec k (z + i) (fill (A i) a) o))
    (measurable_of_finite (fun a => ∑ j ∈ S, F.Yvec k (z + j) (fill B a) o))
  simp only [Function.comp_def] at hh
  have hB (I : ℤ → Fin F.p) :
      ∑ j ∈ S, F.Yvec k (z + j) (fill B (fun l => I l)) o =
      ∑ j ∈ S, F.Yvec k (z + j) I o := by
    exact sum_congr rfl fun j hj => hfill j B (fun _ hx => mem_biUnion.mpr ⟨j, hj, hx⟩) I
  simpa only [hfill i (A i) (Subset.refl _), hB] using hh

theorem Yvec_sum_mgf {k : ℕ} (hk : 1 ≤ k) (z : ℤ) (S : Finset ℕ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i + k ≤ j ∨ j + k ≤ i)
    (o : Option (Fin k → Fin F.p)) :
    HasSubgaussianMGF (fun I => ∑ i ∈ S, F.Yvec k (z + i) I o)
      (∑ _i ∈ S, (‖(F.dstar : ℝ) + 1‖₊ / 2) ^ 2) F.lettersZ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp_rw [sum_insert hi]
    exact (F.Yvec_mgf hk (z + i) o).add_of_indepFun
      (ih fun j hj l hl => h j (mem_insert_of_mem hj) l (mem_insert_of_mem hl))
      (F.Yvec_indep_sum hk z i S (fun j hj => h i (mem_insert_self ..) j
        (mem_insert_of_mem hj) (by rintro rfl; exact hi hj)) o)

theorem Yvec_sum_separated_tail {k : ℕ} (hk : 1 ≤ k) (z : ℤ) (S : Finset ℕ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i + k ≤ j ∨ j + k ≤ i)
    (o : Option (Fin k → Fin F.p)) {n : ℕ} (hn : S.card ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    F.lettersZ.real {I | r ≤ |∑ i ∈ S, F.Yvec k (z + i) I o|} ≤
      2 * Real.exp (-2 * r ^ 2 / (n * ((F.dstar : ℝ) + 1) ^ 2)) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rcases hr.eq_or_lt with he | he
    · simp [← he]
    · simp [not_le.mpr he]; positivity
  let X (I : ℤ → Fin F.p) := ∑ i ∈ S, F.Yvec k (z + i) I o
  have hs : {I | r ≤ |X I|} ⊆ {I | r ≤ X I} ∪ {I | r ≤ -X I} := by
    intro I hI
    change r ≤ |X I| at hI
    rw [abs_eq_max_neg, le_max_iff] at hI
    exact hI
  have hh := F.Yvec_sum_mgf hk z S h o
  refine (measureReal_mono (μ := F.lettersZ) hs (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hh.measure_ge_le hr) (hh.neg.measure_ge_le hr)).trans ?_))
  rw [← two_mul, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  push_cast
  rw [Real.norm_eq_abs, div_pow, sq_abs]
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  have hcn : (S.card : ℝ) ≤ n := by exact_mod_cast hn
  rw [show 2 * ((S.card : ℝ) * (((F.dstar : ℝ) + 1)^2 / 2^2)) =
    S.card * ((F.dstar : ℝ) + 1)^2 / 2 by ring, div_div_eq_mul_div,
    show -r^2 * 2 = -2 * r^2 by ring]
  rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right hcn (sq_nonneg _))

/-- Pigeonhole step for splitting the windows and later for recovering the norm. -/
theorem exists_large_term {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (r : ℝ) (h : r ≤ ∑ i ∈ s, f i) : ∃ i ∈ s, r / s.card ≤ f i := by
  by_contra! h'
  have hc : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have ht := sum_lt_sum_of_nonempty hs h'
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ r hc.ne'] at ht
  exact ht.not_ge h

theorem residue_separation {k i j : ℕ} (he : i % k = j % k) (hne : i ≠ j) :
    i + k ≤ j ∨ j + k ≤ i := by
  have hi := Nat.mod_add_div i k
  have hj := Nat.mod_add_div j k
  rcases lt_trichotomy (i / k) (j / k) with h | h | h
  · have hh := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hh
    omega
  · rw [h] at hi
    omega
  · have hh := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hh
    omega

theorem Yvec_sum_coordinate_tail {k : ℕ} (hk : 1 ≤ k) (z : ℤ) (n : ℕ)
    (o : Option (Fin k → Fin F.p)) {r : ℝ} (hr : 0 ≤ r) :
    F.lettersZ.real {I | r ≤ |∑ i ∈ range n, F.Yvec k (z + i) I o|} ≤
      k * (2 * Real.exp (-2 * (r / k) ^ 2 / (n * ((F.dstar : ℝ) + 1) ^ 2))) := by
  let S (j : ℕ) := (range n).filter (fun i => i % k = j)
  let E (j : ℕ) := {I | r / k ≤ |∑ i ∈ S j, F.Yvec k (z + i) I o|}
  have hs : {I | r ≤ |∑ i ∈ range n, F.Yvec k (z + i) I o|} ⊆ ⋃ j ∈ range k, E j := by
    intro I hI
    have hsum : ∑ j ∈ range k, ∑ i ∈ S j, F.Yvec k (z + i) I o =
        ∑ i ∈ range n, F.Yvec k (z + i) I o :=
      sum_fiberwise_of_maps_to (g := fun i => i % k)
        (fun i _ => mem_range.mpr (Nat.mod_lt _ hk)) _
    have h1 : r ≤ ∑ j ∈ range k, |∑ i ∈ S j, F.Yvec k (z + i) I o| := by
      refine le_trans ?_ (abs_sum_le_sum_abs ..)
      rwa [hsum]
    obtain ⟨j, hj, he⟩ := exists_large_term _ (nonempty_range_iff.mpr (by omega)) _ r h1
    exact Set.mem_iUnion₂.mpr ⟨j, hj, by simpa only [card_range, E, Set.mem_ofPred_eq] using he⟩
  refine (measureReal_mono (μ := F.lettersZ) hs (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have h1 (j : ℕ) (_ : j ∈ range k) :=
    F.Yvec_sum_separated_tail hk z (S j)
      (fun i hi l hl => residue_separation ((mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm))
      o (n := n) ((card_le_card (filter_subset _ _)).trans_eq (card_range _))
      (r := r / k) (by positivity)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum h1

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
