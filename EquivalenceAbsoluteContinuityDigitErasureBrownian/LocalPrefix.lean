/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WordVector
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RecordDeviation

/-!
# Simultaneous transfer of all prefix estimates in Lemma 12
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Centered counts of all windows starting in a prefix, including windows
whose last letters come after the end of the prefix. -/
noncomputable def prefixVec (k j : ℕ) (I : ℤ → Fin F.p) :
    EuclideanSpace ℝ (Option (Fin k → Fin F.p)) :=
  WithLp.toLp 2 fun o => ∑ i ∈ range j, F.Yvec k (0 + (i : ℤ)) I o

/-- Use the forward itinerary at nonnegative indices. -/
def orbitZ (x : ℕ) (i : ℤ) : Fin F.p := F.res (F.T^[i.toNat] x)

theorem prefixVec_congr {k j n : ℕ} {I J : ℤ → Fin F.p} (hn : j + k ≤ n)
    (h : F.windowZ n 0 I = F.windowZ n 0 J) :
    F.prefixVec k j I = F.prefixVec k j J := by
  have he (i : ℤ) (hi : 0 ≤ i) (hi' : i < n) : I i = J i := by
    have := congrFun h ⟨i.toNat, by omega⟩
    simpa [windowZ, Int.toNat_of_nonneg hi] using this
  unfold prefixVec
  congr 1
  funext o
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  cases o with
  | none => simp only [Yvec, he (0+i) (by omega) (by omega)]
  | some w =>
    have hw (l : Fin k) := he (0+i+l.val) (by omega) (by omega)
    simp only [Yvec, hw]

/-- Transfer an event determined by a single finite word, paying the
coding error only once for the entire event. -/
theorem shell_prefix_transfer (hF : F.Admissible) {X : ℝ} (hX : 2 ≤ X) (n : ℕ)
    (E : Set (ℤ → Fin F.p))
    (hE : ∀ I J, F.windowZ n 0 I = F.windowZ n 0 J → (I ∈ E ↔ J ∈ E)) :
    (shell X).real (F.orbitZ ⁻¹' E) ≤ F.lettersZ.real E + 2 * (F.p : ℝ) ^ n / X := by
  let s := F.windowZ n 0 '' E
  have hs : F.windowZ n 0 ⁻¹' s = E := by
    ext I
    exact ⟨fun ⟨J, hj, he⟩ => (hE J I he).mp hj, fun hi => ⟨I, hi, rfl⟩⟩
  have hp := isProbabilityMeasure_shell (by linarith : 1 ≤ X)
  have hm : Measurable (F.itinerary n) := measurable_from_nat
  have hp' : IsProbabilityMeasure ((shell X).map (F.itinerary n)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hp
  have hu : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n → Fin F.p))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have ht := (le_tvSup ((shell X).map (F.itinerary n)) (uniformOn Set.univ)
    (MeasurableSet.of_discrete (s := s))).trans (F.tvSup_shell_itinerary hF n hX)
  rw [map_measureReal_apply hm MeasurableSet.of_discrete, ← F.letters_map_restrict n,
    ← (F.windowZ_law n 0).map_eq, map_measureReal_apply (F.windowZ_measurable n 0)
      MeasurableSet.of_discrete, hs] at ht
  have he : F.itinerary n = F.windowZ n 0 ∘ F.orbitZ := by
    funext x i
    simp [windowZ, orbitZ, itinerary]
  rw [he, Set.preimage_comp, hs] at ht
  linarith [(abs_le.mp ht).2]

/-- A simultaneous estimate for every prefix of the itinerary. -/
theorem shell_prefix_tail (hF : F.Admissible) {k : ℕ} (hk : 1 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (X r : ℝ), 2 ≤ X → 0 < r →
      (shell X).real {x | ∃ j ≤ n, r ≤ ‖F.prefixVec k j (F.orbitZ x)‖} ≤
      (n + 1 : ℝ) * (C * Real.exp (-c * r ^ 2 / n)) + 2 * (F.p : ℝ) ^ (n+k) / X := by
  obtain ⟨c,C,hc,hC,hh⟩ := F.Yvec_sum_tail hk
  refine ⟨c,C,hc,hC,?_⟩
  intro n X r hX hr
  let E (j : ℕ) := {I | r ≤ ‖F.prefixVec k j I‖}
  have ht := F.shell_prefix_transfer hF hX (n+k) {I | ∃ j ≤ n, I ∈ E j} (by
    intro I J he
    simp only [Set.mem_ofPred_eq, E]
    exact exists_congr fun j => and_congr_right fun hj => by
      rw [F.prefixVec_congr (j := j) (k := k) (by omega) he])
  refine ht.trans (add_le_add_left ?_ _)
  have heq : {I | ∃ j ≤ n, I ∈ E j} = ⋃ j ∈ range (n+1), E j := by
    ext I; simp
  rw [heq]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hu (j : ℕ) (hj : j ∈ range (n+1)) :
      F.lettersZ.real (E j) ≤ C * Real.exp (-c * r ^ 2 / n) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · have he : E 0 = ∅ := by
        ext I
        have hzero : F.prefixVec k 0 I = 0 := by ext o; simp [prefixVec]
        simp [E, hzero, not_le.mpr hr]
      rw [he, measureReal_empty]; positivity
    have hle : (j : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    refine (hh 0 j r hr.le).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hC.le)
    rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle
  simpa only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using sum_le_sum hu

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
