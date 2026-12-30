/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainRenewal

/-!
# Three segments of the inverse word
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Read the retained letters just after the prefix used by the
residue weight. -/
def middleWord (a l : ℕ) (J : ℕ → Fin F.p) : Fin l → Fin F.p :=
  fun i => J (a+i.val)

/-- Factor the integrand for a prefix, a retained word and a tail. -/
theorem retain_join (X Y : ℝ) (m y : ℕ) {d a : ℕ} (hd : d ≤ a)
    (l c : ℕ) (J : ℕ → Fin F.p) (w : Fin l → Fin F.p) (U : ℕ → Fin F.p)
    (g : (Fin l → Fin F.p) → ℕ → ℝ) :
    let Z := joinSeq a J (joinSeq l (F.extendWord w) U)
    F.frontTest X Y (a+(l+c)) d (fun V => g (F.middleWord a l V)) Z y *
      ((F.p:ℝ)^(a+(l+c)))⁻¹ * residueDensity F.q m y (F.offset a Z) / y =
    F.prefixWeight Y m d a y J * (((F.p:ℝ)^l)⁻¹ * (g w y * (((F.p:ℝ)^c)⁻¹ *
      shellWeight (F.idealDecrease (a+l) (joinSeq a J (F.extendWord w)) +
        F.idealDecrease c U - Real.log (X/Y) - Real.log (Y/y))))) := by
  intro Z
  have hh : (∀ i, 1 ≤ i → i ≤ d → Real.log (Y/y) < F.idealDecrease i Z) ↔
      (∀ i, 1 ≤ i → i ≤ d → Real.log (Y/y) < F.idealDecrease i J) := by
    refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi => ?_
    rw [idealDecrease,idealDecrease,show F.expSum i Z = F.expSum i J from
      F.expSum_joinSeq_le (hi.trans hd) _ _]
  have hw : F.middleWord a l Z = w := by
    funext i
    simp [middleWord,Z,joinSeq,extendWord,i.isLt]
  have he : F.idealDecrease (a+(l+c)) Z =
      F.idealDecrease (a+l) (joinSeq a J (F.extendWord w)) + F.idealDecrease c U := by
    simp only [Z,idealDecrease,F.expSum_joinSeq,Nat.cast_add]
    ring
  have ho : F.offset a Z = F.offset a J :=
    F.offset_congr fun i hi => by simp [Z,joinSeq,hi]
  simp only [frontTest,prefixWeight,hh,hw,he,ho,pow_add,mul_inv]
  split <;> ring

/-- Disintegrate the inverse word sum at two deterministic cut points.
The middle test can still depend on the landing height. -/
theorem bandForm_retain (X Y : ℝ) (m : ℕ) (S : Finset ℕ) {d a l n : ℕ}
    (hd : d ≤ a) (hn : a+l ≤ n) (g : (Fin l → Fin F.p) → ℕ → ℝ) :
    F.bandForm S n (F.frontTest X Y n d (fun V => g (F.middleWord a l V)))
        (fun _ => m) (F.offset a) =
      ∑ u : Fin a → Fin F.p, ∑ y ∈ S, F.prefixWeight Y m d a y (F.extendWord u) *
        (((F.p:ℝ)^l)⁻¹ * ∑ w : Fin l → Fin F.p, g w y *
          F.shellSlice (Real.log (X/Y)) (Real.log (Y/y)) (a+l) n
            (joinSeq a (F.extendWord u) (F.extendWord w))) := by
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_assoc] at hc
  subst n
  let f := fun J => ∑ y ∈ S, F.frontTest X Y (a+(l+c)) d
    (fun V => g (F.middleWord a l V)) J y * ((F.p:ℝ)^(a+(l+c)))⁻¹ *
    residueDensity F.q m y (F.offset a J) / y
  have hf (J U : ℕ → Fin F.p) (he : ∀ i < a+(l+c), J i = U i) : f J = f U := by
    refine sum_congr rfl fun y _ => ?_
    have hh (i) (hi : i ≤ a+(l+c)) : F.idealDecrease i J = F.idealDecrease i U := by
      rw [idealDecrease,idealDecrease,F.expSum_congr he i hi]
    have hw : F.middleWord a l J = F.middleWord a l U := by
      funext i
      exact he _ (by omega)
    have ho := F.offset_congr (n := a) (J := J) (J' := U) fun i hi => he i (by omega)
    have h : (∀ i, 1 ≤ i → i ≤ d → Real.log (Y/y) < F.idealDecrease i J) ↔
        (∀ i, 1 ≤ i → i ≤ d → Real.log (Y/y) < F.idealDecrease i U) := by
      refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi => ?_
      rw [hh i (by omega)]
    simp only [frontTest,h,hh _ le_rfl,ho,hw]
  change (∑ w : Fin (a+(l+c)) → Fin F.p, f (F.extendWord w)) = _
  rw [F.sum_words_split a (l+c) f hf]
  refine sum_congr rfl fun u _ => ?_
  have hu (J U : ℕ → Fin F.p) (h : ∀ i < l+c, J i = U i) :
      f (joinSeq a (F.extendWord u) J) = f (joinSeq a (F.extendWord u) U) := by
    apply hf
    intro i hi
    unfold joinSeq
    split
    · rfl
    exact h _ (by omega)
  rw [F.sum_words_split l c (fun V => f (joinSeq a (F.extendWord u) V)) hu]
  unfold f
  simp only [mul_sum]
  conv_lhs =>
    arg 2
    ext w
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun w _ => ?_
  rw [shellSlice,show a+(l+c)-(a+l) = c by omega]
  simp only [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  exact F.retain_join X Y m y hd l c (F.extendWord u) w (F.extendWord z) g

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
