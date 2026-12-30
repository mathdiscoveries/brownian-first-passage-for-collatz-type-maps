/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.GoodStarts

/-!
# Locating a deep start and conditioning on its first occurrence
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open Classical in
/-- Charge shallow bad starts to their triangles. Each triangle can account for at
most w + 1 such starts, including when its intersection with the time window is disconnected. -/
theorem find_deep (hF : F.Admissible) {ε : ℝ} {K lam : ℕ} {c : ℤ}
    (hε : 2 * ε * (F.p : ℝ) ^ K * (F.q : ℝ) ^ K < 1) (hc : ¬ (F.q : ℤ) ∣ c)
    {h : ℕ} (hh : 0 < h) (hKh : h ≤ K) (hKd : h * F.dstar ≤ K)
    (J : ℕ → Fin F.p) {a b w : ℕ} (hlt : F.expSum (h * b) J < lam)
    (hlen : (((Ico a b).filter (F.GoodAt ε lam c h J)).card + 1) * (w + 2) < b - a) :
    ∃ i ∈ Ico a b, F.expSum (h * i) J < lam ∧
      F.badPair ε lam c (F.expSum (h * i) J) (h * i + h) ∧
      w ≤ F.topH (F.triAt ε lam c h J i) - (h * i + h) := by
  have hab : a ≤ b := by omega
  let g := F.GoodAt ε lam c h J
  let f := F.triAt ε lam c h J
  let S := (Ico a b).filter fun i => ¬ g i
  have hlow : ∀ i ∈ Ico a b, F.expSum (h * i) J < lam := fun i hi =>
    lt_of_le_of_lt (F.expSum_le_of_le (Nat.mul_le_mul_left _ (mem_Ico.mp hi).2.le) J) hlt
  have hbad : ∀ i ∈ S, F.badPair ε lam c (F.expSum (h * i) J) (h * i + h) := by
    intro i hi
    obtain ⟨hi', hn⟩ := mem_filter.mp hi
    exact of_not_not fun hno => hn ⟨hlow _ hi', hno⟩
  have ht : (S.image f).card ≤ ((Ico a b).filter g).card + 1 := by
    have H := card_image_bad_le g f a (b - a)
    rw [Nat.add_sub_of_le hab] at H
    apply H
    intro l hl1 hl2 hg1 hg2
    have hb1 := hbad l (mem_filter.mpr ⟨mem_Ico.mpr (by omega), hg1⟩)
    have hb2 := hbad (l+1) (mem_filter.mpr ⟨mem_Ico.mpr (by omega), hg2⟩)
    have e : h * (l + 1) = h * l + h := by ring
    have hmono := F.expSum_le_of_le (show h * l ≤ h * (l + 1) by omega) J
    have hadd := F.expSum_add_le (h * l) h J
    rw [← e] at hadd
    exact F.badN_eq_of_near hF hε (F.triAt_spec hb1) (F.triAt_spec hb2) hmono
      (by nlinarith) (hlow _ (mem_Ico.mpr (by omega))).le (by omega) (by omega)
  by_contra hn
  have hsize : S.card ≤ (w + 1) * (S.image f).card := by
    refine card_le_mul_card_image_of_maps_to (f := f) (fun i hi => mem_image_of_mem f hi)
      (w + 1) ?_
    intro N _
    apply card_le_of_forall_le_add
    intro i hi j hj hij
    obtain ⟨hi, hiN⟩ := mem_filter.mp hi
    obtain ⟨hj, hjN⟩ := mem_filter.mp hj
    have hl := hlow i (mem_filter.mp hi).1
    have hd : ¬ w ≤ F.topH (f i) - (h * i + h) :=
      fun he => hn ⟨i, (mem_filter.mp hi).1, hl, hbad i hi, he⟩
    have hb := F.triAt_spec (hbad j hj)
    have hs : h * j + h ≤ F.topH (f j) :=
      (F.pow_topH_lt (F.badN_ne_zero hc (hlow j (mem_filter.mp hj).1) hb) hb).2
    rw [hiN] at hd
    rw [hjN] at hs
    by_contra! hji
    nlinarith [show F.topH N ≤ h * i + h + w by omega,
      Nat.mul_le_mul_left h hji]
  have hsum : ((Ico a b).filter g).card + S.card = b - a := by
    simpa only [Nat.card_Ico] using card_filter_add_card_filter_not (s := Ico a b) g
  change (((Ico a b).filter g).card + 1) * (w + 2) < b - a at hlen
  nlinarith [Nat.mul_le_mul_left (w+1) ht]

/-- Partition by the first eligible grid index, before reading any letters of its trial. -/
theorem first_trial_le {a b h : ℕ} (A G : Set (ℕ → Fin F.p)) (P : ℕ → (ℕ → Fin F.p) → Prop)
    (hA : ∀ J J', (∀ x < h * a, J x = J' x) → (J ∈ A ↔ J' ∈ A))
    (hG : ∀ J J', (∀ x < h * b, J x = J' x) → (J ∈ G ↔ J' ∈ G))
    (hP : ∀ i ∈ Ico a b, ∀ J J', (∀ x < h * i, J x = J' x) → (P i J ↔ P i J'))
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hbound : ∀ i ∈ Ico a b, ∀ w, P i w →
      F.letters.real {J | catTrial (h * i) w J ∈ G} ≤ θ) :
    F.letters.real (A ∩ G ∩ {J | ∃ i ∈ Ico a b, P i J}) ≤ θ * F.letters.real A := by
  classical
  let T := fun i => {J | J ∈ A ∧ P i J ∧ ∀ j ∈ Ico a i, ¬ P j J}
  have ht : ∀ i ∈ Ico a b, ∀ J J', (∀ x < h * i, J x = J' x) →
      (J ∈ T i ↔ J' ∈ T i) := by
    intro i hi J J' he
    obtain ⟨hai, hib⟩ := mem_Ico.mp hi
    have hh : ∀ j ≤ i, ∀ x < h * j, J x = J' x :=
      fun j hj x hx => he x (lt_of_lt_of_le hx (Nat.mul_le_mul_left h hj))
    simp only [T, Set.mem_ofPred_eq, hA J J' (hh a hai), hP i hi J J' he]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j =>
      forall_congr' fun hj => not_congr (hP j ?_ J J' (hh j (mem_Ico.mp hj).2.le))
    exact mem_Ico.mpr (by have := mem_Ico.mp hj; omega)
  have hd : Set.PairwiseDisjoint (↑(Ico a b)) T := by
    intro i hi j hj hij
    refine Set.disjoint_left.mpr fun J h1 h2 => ?_
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact h2.2.2 i (mem_Ico.mpr ⟨(mem_Ico.mp hi).1, hl⟩) h1.2.1
    · exact h1.2.2 j (mem_Ico.mpr ⟨(mem_Ico.mp hj).1, hl⟩) h2.2.1
  have hm : ∀ i ∈ Ico a b, MeasurableSet (T i) :=
    fun i hi => F.measurableSet_of_dep _ _ (ht i hi)
  have hb : ∀ i ∈ Ico a b, F.letters.real (T i ∩ G) ≤ θ * F.letters.real (T i) := by
    intro i hi
    refine F.letters_real_inter_le (h * i) (h * b) _ _ (ht i hi)
      (fun J J' he => hG J J' fun x hx => he x (by omega)) θ fun u hu => ?_
    exact hbound i hi _ hu.2.1
  have hs : (⋃ i ∈ Ico a b, T i) ⊆ A := by
    intro J hJ
    obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp hJ
    exact hi.1
  refine le_trans (measureReal_mono (μ := F.letters) (s₂ := ⋃ i ∈ Ico a b, T i ∩ G) ?_ (measure_ne_top _ _)) ((measureReal_biUnion_finset_le (Ico a b) (fun i => T i ∩ G)).trans
    ((sum_le_sum hb).trans ?_))
  · rintro J ⟨⟨hJA, hJG⟩, hJ⟩
    let S := (Ico a b).filter fun i => P i J
    have hS : S.Nonempty := by
      obtain ⟨i, hi, hpi⟩ := hJ
      exact ⟨i, mem_filter.mpr ⟨hi, hpi⟩⟩
    have hm' := mem_filter.mp (S.min'_mem hS)
    refine Set.mem_iUnion₂.mpr ⟨S.min' hS, hm'.1, ⟨hJA, hm'.2, ?_⟩, hJG⟩
    intro j hj hpj
    have hlt := (mem_Ico.mp hj).2
    exact (not_le.mpr hlt) (S.min'_le j (mem_filter.mpr
      ⟨mem_Ico.mpr ⟨(mem_Ico.mp hj).1, lt_trans hlt (mem_Ico.mp hm'.1).2⟩, hpj⟩))
  · rw [← mul_sum, ← measureReal_biUnion_finset hd hm]
    exact mul_le_mul_of_nonneg_left (measureReal_mono hs) hθ

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
