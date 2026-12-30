/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.OneDigit
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Hoeffding
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Swap
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Cells

/-!
# Steps (1a) and (1b) of Lemma 7: short and long words

* `Table.oneDigitTV_le_two_mul`: for `q > 0` and `ℓ ≥ 1`, `Table.oneDigitTV k n ℓ ≤ 2 P(S_n ≥ ℓ)`
  (only the words with `S_n ≥ ℓ` count).
* `Table.oneDigitTV_add_le`: for `q > 0` and `ℓ ≥ 1`,
  `Table.oneDigitTV k (n₀ + m) ℓ ≤ Table.oneDigitTV k n₀ ℓ + 2 P(S_{n₀} < ℓ)`: once `S_{n₀} ≥ ℓ`, the
  first `ℓ` digits of `B_{n₀+m}` are those of `B_{n₀}`, and the marks of the whole word are a function
  of the marks of its first `n₀` letters and of the remaining letters
  (`Table.marks_concat_congr`).
* `Table.oneDigitBound_of_middleRangeBound`: for an admissible table `F`, with Hoeffding's inequality for `P(S_n ≥ ℓ)`
  (`n ≤ (1 − η) ℓ / μ`) and for `P(S_{n₀} < ℓ)` (`n₀ = ⌈2 ℓ / μ⌉`), the bound of
  `Table.MiddleRangeBound k` on the middle range gives `Table.OneDigitBound k`.
-/

@[expose] public section

open MeasureTheory Finset

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

section WordCounts

/-- Step (1b) of Lemma 7: prepending a letter adds exactly the window starting at the front. -/
theorem listWordCount_cons_eq {p : ℕ} (k : ℕ) (x : Fin p) (L : List (Fin p))
    (w : Fin k → Fin p) :
    listWordCount k (x :: L) w = listWordCount k L w +
      if k ≤ L.length + 1 ∧ ∀ i : Fin k, (x :: L)[(i : ℕ)]? = some (w i) then 1 else 0 := by
  unfold listWordCount
  rw [Finset.card_filter, Finset.card_filter, List.length_cons, Finset.sum_range_succ']
  congr 1
  · refine Finset.sum_congr rfl fun a _ => if_congr ?_ rfl rfl
    refine and_congr (by omega) (forall_congr' fun i => ?_)
    rw [show a + 1 + (i : ℕ) = a + (i : ℕ) + 1 by omega, List.getElem?_cons_succ]
  · exact if_congr (by simp only [zero_add]) rfl rfl

/-- Step (1b) of Lemma 7: the first `k` symbols of `A ++ B` see `B` only through its first `k`
symbols. -/
theorem take_append_congr_of_take {α : Type*} (k : ℕ) (A : List α) {B B' : List α}
    (h : B.take k = B'.take k) : (A ++ B).take k = (A ++ B').take k := by
  rw [List.take_append, List.take_append]
  congr 1
  have h' := congrArg (List.take (k - A.length)) h
  simpa [List.take_take, Nat.sub_le] using h'

/-- Step (1b) of Lemma 7: the window counts of `A ++ B` see `B` only through its length, its
window counts and its first `k` symbols. -/
theorem listWordCount_prepend_congr {p : ℕ} (k : ℕ) (A : List (Fin p)) {B B' : List (Fin p)}
    (hlen : B.length = B'.length) (hc : listWordCount k B = listWordCount k B')
    (ht : B.take k = B'.take k) : listWordCount k (A ++ B) = listWordCount k (A ++ B') := by
  induction A with
  | nil => simpa using hc
  | cons x A ih =>
    funext w
    rw [List.cons_append, List.cons_append, listWordCount_cons_eq, listWordCount_cons_eq, ih]
    congr 1
    have htk := take_append_congr_of_take k (x :: A) ht
    rw [List.cons_append, List.cons_append] at htk
    refine if_congr (and_congr (by simp [hlen]) (forall_congr' fun i => ?_)) rfl rfl
    have e : ∀ l : List (Fin p), l[(i : ℕ)]? = (l.take k)[(i : ℕ)]? := fun l => by
      rw [List.getElem?_take, ite_eq_left i.2]
    rw [e (x :: (A ++ B)), e (x :: (A ++ B')), htk]

end WordCounts

section ClassRep

local notation:max "𝓔" q:max => AdicCompletion.eval (Ideal.span {((q : ℕ) : ℤ)}) ℤ

variable {q : ℕ}

/-- Step 1 of Lemma 7: every class modulo `q^ℓ` has a representative in `[0, q^ℓ)`. -/
theorem exists_classRep_lt (hq : 0 < q) (ℓ : ℕ) (x : QAdic q) :
    ∃ v : ℕ, v < q ^ ℓ ∧ 𝓔 q ℓ x = Submodule.Quotient.mk (v : ℤ) := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (𝓔 q ℓ x)
  have h0 : (0 : ℤ) < (q : ℤ) ^ ℓ := by positivity
  refine ⟨(a % (q : ℤ) ^ ℓ).toNat, ?_, ?_⟩
  · have h1 := Int.emod_lt_of_pos a h0
    have h2 := Int.emod_nonneg a h0.ne'
    have : ((a % (q : ℤ) ^ ℓ).toNat : ℤ) < ((q ^ ℓ : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h2]; push_cast; exact h1
    exact_mod_cast this
  · rw [← ha, mk_eq_mk_iff, Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')]
    exact (Int.mod_modEq a _).dvd

/-- Step 1 of Lemma 7: the representative in `[0, q^ℓ)` of the class of `x` modulo `q^ℓ`; the
masses `Table.digitMass` are indexed by it. -/
noncomputable def classRep (q ℓ : ℕ) (x : QAdic q) : ℕ := by
  classical
  exact if h : ∃ v : ℕ, v < q ^ ℓ ∧ 𝓔 q ℓ x = Submodule.Quotient.mk (v : ℤ) then h.choose
    else 0

/-- Step 1 of Lemma 7: the representative lies in `[0, q^ℓ)` and has the class of `x`. -/
theorem classRep_spec (hq : 0 < q) (ℓ : ℕ) (x : QAdic q) :
    classRep q ℓ x < q ^ ℓ ∧ 𝓔 q ℓ x = Submodule.Quotient.mk (classRep q ℓ x : ℤ) := by
  have h := exists_classRep_lt hq ℓ x
  unfold classRep
  rw [dite_eq_left h]
  exact h.choose_spec

/-- Step 1 of Lemma 7: the class of `x` is `v` exactly when `v` is its representative. -/
theorem eval_eq_mk_iff_classRep (hq : 0 < q) {ℓ v : ℕ} (hv : v < q ^ ℓ) (x : QAdic q) :
    𝓔 q ℓ x = Submodule.Quotient.mk (v : ℤ) ↔ classRep q ℓ x = v := by
  obtain ⟨hlt, heq⟩ := classRep_spec hq ℓ x
  constructor
  · intro h
    refine natCast_eq_of_eval_eq hlt hv ?_
    rw [eval_natCast, eval_natCast, ← heq]
    exact h
  · rintro rfl
    exact heq

/-- Step (1b) of Lemma 7: equal classes have equal representatives. -/
theorem classRep_congr (hq : 0 < q) {ℓ : ℕ} {x y : QAdic q} (h : 𝓔 q ℓ x = 𝓔 q ℓ y) :
    classRep q ℓ x = classRep q ℓ y :=
  (eval_eq_mk_iff_classRep hq (classRep_spec hq ℓ y).1 x).1 (h.trans (classRep_spec hq ℓ y).2)

end ClassRep

section Sums

/-- Step 1 of Lemma 7: the signed weight that a word whose class is `u` gives to
`ν(μ, v) − (1/q) Σ_j ν(μ, (v mod q^{ℓ-1}) + j q^{ℓ-1})`. -/
noncomputable def topDigitWeight (q ℓ u v : ℕ) : ℝ :=
  (if u = v then 1 else 0) - (if u % q ^ (ℓ - 1) = v % q ^ (ℓ - 1) then 1 else 0) / q

/-- Step 1 of Lemma 7: a sum over `[0, a b)` as a double sum over the digit blocks. -/
theorem sum_range_mul_eq_sum_blocks (a b : ℕ) (f : ℕ → ℝ) :
    ∑ v ∈ range (a * b), f v = ∑ i ∈ range b, ∑ j ∈ range a, f (j + a * i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [add_comm]

/-- Step 1 of Lemma 7: among `r + j Q`, `j < q`, exactly the one with the same top digit as `u`
equals `u`, when `u`'s low part is `r`. -/
theorem sum_range_ite_eq_add_mul {Q q u r : ℕ} (hQ : 0 < Q) (hr : r < Q) (hu : u < Q * q) :
    ∑ j ∈ range q, (if u = r + j * Q then (1 : ℝ) else 0) = if u % Q = r then 1 else 0 := by
  have key : ∀ j, u = r + j * Q ↔ (j = u / Q ∧ u % Q = r) := by
    intro j
    constructor
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt hr, zero_add]
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    · rintro ⟨rfl, h⟩
      rw [← h]
      exact (Nat.mod_add_div' u Q).symm
  by_cases hc : u % Q = r
  · rw [ite_eq_left hc, Finset.sum_eq_single (u / Q)]
    · rw [ite_eq_left ((key _).2 ⟨rfl, hc⟩)]
    · intro j _ hj
      rw [ite_eq_right fun h => hj ((key j).1 h).1]
    · intro h
      exact absurd (Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul hQ).2 (by linarith))) h
  · rw [ite_eq_right hc]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hc ((key j).1 h).2

/-- Step (1a) of Lemma 7: a word gives total weight at most `2` over all classes `v`. -/
theorem sum_abs_topDigitWeight_le {q ℓ : ℕ} (hq : 0 < q) (hℓ : 1 ≤ ℓ) (u : ℕ) :
    ∑ v ∈ range (q ^ ℓ), |topDigitWeight q ℓ u v| ≤ 2 := by
  set Q := q ^ (ℓ - 1)
  have hQ : 0 < Q := by positivity
  have hqQ : q ^ ℓ = Q * q := by
    simp only [Q]; rw [← pow_succ]; congr 1; omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  calc ∑ v ∈ range (q ^ ℓ), |topDigitWeight q ℓ u v|
      ≤ ∑ v ∈ range (q ^ ℓ), ((if u = v then (1 : ℝ) else 0) +
          (if u % Q = v % Q then (1 : ℝ) else 0) / q) := by
        refine Finset.sum_le_sum fun v _ => ?_
        unfold topDigitWeight
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_of_nonneg (by split_ifs <;> norm_num), abs_of_nonneg (by positivity)]
    _ = (∑ v ∈ range (q ^ ℓ), if u = v then (1 : ℝ) else 0) +
          (∑ v ∈ range (q ^ ℓ), if u % Q = v % Q then (1 : ℝ) else 0) / q := by
        rw [Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ 1 + (q : ℝ) / q := by
        gcongr
        · rw [Finset.sum_ite_eq]; split_ifs <;> norm_num
        · rw [hqQ, sum_range_mul_eq_sum_blocks]
          have : ∀ i ∈ range q, (∑ j ∈ range Q, if u % Q = (j + Q * i) % Q then (1 : ℝ) else 0)
              = 1 := by
            intro i _
            have e : ∀ j ∈ range Q, (if u % Q = (j + Q * i) % Q then (1 : ℝ) else 0) =
                if u % Q = j then 1 else 0 := by
              intro j hj
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.1 hj)]
            rw [Finset.sum_congr rfl e, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2
              (Nat.mod_lt _ hQ))]
          rw [Finset.sum_congr rfl this]
          simp
    _ = 2 := by rw [div_self hq'.ne']; norm_num

/-- Steps (1a) and (1b) of Lemma 7: the triangle inequality summed over the marks and classes;
each word with `P` counts once, through its own marks. -/
theorem sum_sum_abs_sum_ite_le {W K : Type*} [Fintype W] [DecidableEq K] (M : W → K)
    (S : Finset K) (P : W → Prop) [DecidablePred P] (c : W → ℕ) (N : ℕ) (φ : ℕ → ℕ → ℝ) :
    ∑ μ ∈ S, ∑ v ∈ range N, |∑ w, if M w = μ ∧ P w then φ (c w) v else 0| ≤
      ∑ w, if P w then ∑ v ∈ range N, |φ (c w) v| else 0 := by
  calc _ ≤ ∑ μ ∈ S, ∑ v ∈ range N, ∑ w, if M w = μ ∧ P w then |φ (c w) v| else 0 := by
        refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun v _ => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
    _ = ∑ w, ∑ μ ∈ S, ∑ v ∈ range N, if M w = μ ∧ P w then |φ (c w) v| else 0 := by
        rw [show (∑ μ ∈ S, ∑ v ∈ range N, ∑ w, if M w = μ ∧ P w then |φ (c w) v| else 0) =
            ∑ μ ∈ S, ∑ w, ∑ v ∈ range N, if M w = μ ∧ P w then |φ (c w) v| else 0 from
          Finset.sum_congr rfl fun μ _ => Finset.sum_comm]
        exact Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun w _ => ?_
        have e : ∀ μ ∈ S, (∑ v ∈ range N, if M w = μ ∧ P w then |φ (c w) v| else 0) =
            if M w = μ then (if P w then ∑ v ∈ range N, |φ (c w) v| else 0) else 0 := by
          intro μ _
          by_cases h1 : M w = μ <;> by_cases h2 : P w <;> simp [h1, h2]
        rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]
        split_ifs <;> first | exact le_rfl | positivity

/-- Step (1b) of Lemma 7: grouping the words of the first part by their marks. -/
theorem sum_ite_fiber_eq {W K₀ : Type*} [Fintype W] [DecidableEq K₀] (M₀ : W → K₀)
    (S₀ : Finset K₀) (hS : ∀ w, M₀ w ∈ S₀) (C : K₀ → Prop) [DecidablePred C] (P : W → Prop)
    [DecidablePred P] (f : W → ℝ) :
    ∑ w, (if C (M₀ w) ∧ P w then f w else 0) =
      ∑ μ₁ ∈ S₀, if C μ₁ then ∑ w, (if M₀ w = μ₁ ∧ P w then f w else 0) else 0 := by
  have e : ∀ μ₁ ∈ S₀, (if C μ₁ then ∑ w, (if M₀ w = μ₁ ∧ P w then f w else 0) else 0) =
      ∑ w, if M₀ w = μ₁ then (if C μ₁ ∧ P w then f w else 0) else 0 := by
    intro μ₁ _
    by_cases hC : C μ₁
    · rw [ite_eq_left hC]
      exact Finset.sum_congr rfl fun w _ => by
        by_cases h1 : M₀ w = μ₁ <;> by_cases h2 : P w <;> simp [h1, h2, hC]
    · rw [ite_eq_right hC]
      exact (Finset.sum_eq_zero fun w _ => by simp [hC]).symm
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (hS w)]

/-- Step (1b) of Lemma 7: summing a fibred family over the marks of the whole word loses
nothing but the triangle inequality. -/
theorem sum_sum_abs_fiber_le {K K₀ : Type*} [DecidableEq K] (S : Finset K) (S₀ : Finset K₀)
    (g : K₀ → K) (X : K₀ → ℕ → ℝ) (N : ℕ) :
    ∑ μ ∈ S, ∑ v ∈ range N, |∑ μ₁ ∈ S₀, if g μ₁ = μ then X μ₁ v else 0| ≤
      ∑ μ₁ ∈ S₀, ∑ v ∈ range N, |X μ₁ v| := by
  calc _ ≤ ∑ μ ∈ S, ∑ v ∈ range N, ∑ μ₁ ∈ S₀, if g μ₁ = μ then |X μ₁ v| else 0 := by
        refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun v _ => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
    _ = ∑ μ₁ ∈ S₀, ∑ v ∈ range N, ∑ μ ∈ S, if g μ₁ = μ then |X μ₁ v| else 0 := by
        rw [Finset.sum_comm]
        rw [show (∑ v ∈ range N, ∑ μ ∈ S, ∑ μ₁ ∈ S₀, if g μ₁ = μ then |X μ₁ v| else 0) =
            ∑ v ∈ range N, ∑ μ₁ ∈ S₀, ∑ μ ∈ S, if g μ₁ = μ then |X μ₁ v| else 0 from
          Finset.sum_congr rfl fun v _ => Finset.sum_comm]
        rw [Finset.sum_comm]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun μ₁ _ => Finset.sum_le_sum fun v _ => ?_
        rw [Finset.sum_ite_eq]
        split_ifs <;> first | exact le_rfl | positivity

end Sums

namespace Table

variable (F : Table)

/-- Step 1 of Lemma 7: the class of `B_n` modulo `q^ℓ` of a word of length `n`. -/
noncomputable def wordClass (n ℓ : ℕ) (w : Fin n → Fin F.p) : ℕ :=
  classRep F.q ℓ (F.offset n (F.extendWord w))

open Classical in
/-- Step 1 of Lemma 7: `p^n (ν(μ, v) − (1/q) Σ_j ν(μ, (v mod q^{ℓ-1}) + j q^{ℓ-1}))` as a sum of
signed weights over the words. -/
noncomputable def oneDigitInner (k n ℓ : ℕ) (μ : Marks F.p k) (v : ℕ) : ℝ :=
  ∑ w : Fin n → Fin F.p, if F.marks k 0 n 1 (F.extendWord w) = μ ∧
    ℓ ≤ F.expSum n (F.extendWord w) then topDigitWeight F.q ℓ (F.wordClass n ℓ w) v else 0

open Classical in
/-- Step 1 of Lemma 7: `ν(μ, v)` as a sum over the words, for `v < q^ℓ`. -/
theorem digitMass_eq_sum_wordClass (hq : 0 < F.q) {k n ℓ : ℕ} (μ : Marks F.p k) {v : ℕ}
    (hv : v < F.q ^ ℓ) :
    F.digitMass k n ℓ μ v = (∑ w : Fin n → Fin F.p, if F.marks k 0 n 1 (F.extendWord w) = μ ∧
      ℓ ≤ F.expSum n (F.extendWord w) then (if F.wordClass n ℓ w = v then (1 : ℝ) else 0)
        else 0) / (F.p : ℝ) ^ n := by
  classical
  unfold digitMass
  rw [Finset.card_filter]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  have e := eval_eq_mk_iff_classRep hq hv (F.offset n (F.extendWord w))
  unfold wordClass
  by_cases h1 : F.marks k 0 n 1 (F.extendWord w) = μ <;>
    by_cases h2 : ℓ ≤ F.expSum n (F.extendWord w) <;>
    by_cases h3 : classRep F.q ℓ (F.offset n (F.extendWord w)) = v <;> simp_all

/-- Step 1 of Lemma 7: the difference between `ν(μ, v)` and its average over the top digit. -/
theorem digitMass_sub_avg_eq (hq : 0 < F.q) {k n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (μ : Marks F.p k)
    {v : ℕ} (hv : v < F.q ^ ℓ) :
    F.digitMass k n ℓ μ v - (∑ j ∈ range F.q,
        F.digitMass k n ℓ μ (v % F.q ^ (ℓ - 1) + j * F.q ^ (ℓ - 1))) / F.q =
      F.oneDigitInner k n ℓ μ v / (F.p : ℝ) ^ n := by
  classical
  set Q := F.q ^ (ℓ - 1) with hQdef
  have hQ : 0 < Q := by positivity
  have hqQ : F.q ^ ℓ = Q * F.q := by
    simp only [Q]; rw [← pow_succ]; congr 1; omega
  have hr : v % Q < Q := Nat.mod_lt _ hQ
  have hjlt : ∀ j ∈ range F.q, v % Q + j * Q < F.q ^ ℓ := by
    intro j hj
    have := Finset.mem_range.1 hj
    rw [hqQ]
    nlinarith
  rw [Finset.sum_congr rfl fun j hj => F.digitMass_eq_sum_wordClass hq μ (hjlt j hj),
    F.digitMass_eq_sum_wordClass hq μ hv, ← Finset.sum_div, Finset.sum_comm]
  have e : ∀ w : Fin n → Fin F.p, (∑ j ∈ range F.q, if F.marks k 0 n 1 (F.extendWord w) = μ ∧
      ℓ ≤ F.expSum n (F.extendWord w) then
        (if F.wordClass n ℓ w = v % Q + j * Q then (1 : ℝ) else 0) else 0) =
      if F.marks k 0 n 1 (F.extendWord w) = μ ∧ ℓ ≤ F.expSum n (F.extendWord w) then
        (if F.wordClass n ℓ w % Q = v % Q then (1 : ℝ) else 0) else 0 := by
    intro w
    by_cases hc : F.marks k 0 n 1 (F.extendWord w) = μ ∧ ℓ ≤ F.expSum n (F.extendWord w)
    · have hlt : F.wordClass n ℓ w < Q * F.q := by
        rw [← hqQ]; exact (classRep_spec hq ℓ _).1
      simp only [ite_eq_left hc]
      rw [sum_range_ite_eq_add_mul hQ hr hlt]
    · simp only [ite_eq_right hc, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun w _ => e w]
  have hinner : F.oneDigitInner k n ℓ μ v = (∑ w : Fin n → Fin F.p,
      if F.marks k 0 n 1 (F.extendWord w) = μ ∧ ℓ ≤ F.expSum n (F.extendWord w) then
        (if F.wordClass n ℓ w = v then (1 : ℝ) else 0) else 0) - (∑ w : Fin n → Fin F.p,
      if F.marks k 0 n 1 (F.extendWord w) = μ ∧ ℓ ≤ F.expSum n (F.extendWord w) then
        (if F.wordClass n ℓ w % Q = v % Q then (1 : ℝ) else 0) else 0) / F.q := by
    unfold oneDigitInner topDigitWeight
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  rw [hinner]
  ring

open Classical in
/-- Step 1 of Lemma 7: `Table.oneDigitTV k n ℓ` (that is, `2 Θ_ℓ(n)`) as a sum of the absolute signed
weights. -/
theorem oneDigitTV_eq_sum (hq : 0 < F.q) (k n ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    F.oneDigitTV k n ℓ = (∑ μ ∈ univ.image (fun w : Fin n → Fin F.p =>
      F.marks k 0 n 1 (F.extendWord w)), ∑ v ∈ range (F.q ^ ℓ),
        |F.oneDigitInner k n ℓ μ v|) / (F.p : ℝ) ^ n := by
  unfold oneDigitTV
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [F.digitMass_sub_avg_eq hq hℓ μ (Finset.mem_range.1 hv), abs_div,
    abs_of_pos (pow_pos F.p_pos_real n)]

/-- Steps (1a) and (1b) of Lemma 7: a probability of the first `n` letters is a word count. -/
theorem letters_real_eq_card_words (n : ℕ) (P : (Fin n → Fin F.p) → Prop) [DecidablePred P] :
    F.letters.real {J | P (fun i : Fin n => J i)} =
      ((univ.filter P).card : ℝ) / (F.p : ℝ) ^ n := by
  have hmeas : MeasurableSet {J : ℕ → Fin F.p | P (fun i : Fin n => J i)} :=
    F.measurable_restrict n (MeasurableSet.of_discrete (s := {w | P w}))
  rw [← integral_indicator_one hmeas]
  have e : ∀ J, Set.indicator {J : ℕ → Fin F.p | P (fun i : Fin n => J i)} 1 J =
      (fun w => if P w then (1 : ℝ) else 0) (fun i : Fin n => J i) := fun J => by
    simp [Set.indicator]
  have h := F.integral_comp_restrict n (fun w => if P w then (1 : ℝ) else 0)
  rw [integral_congr_ae (Filter.Eventually.of_forall e)]
  beta_reduce at h ⊢
  rw [h, Finset.sum_boole, smul_eq_mul, inv_mul_eq_div]

/-- Step (1a) of Lemma 7: only the words with `S_n ≥ ℓ` contribute, each at most `2`. -/
theorem oneDigitTV_le_two_mul (hq : 0 < F.q) (k n ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    F.oneDigitTV k n ℓ ≤ 2 * F.letters.real {J | ℓ ≤ F.expSum n J} := by
  classical
  have hp : (0 : ℝ) < (F.p : ℝ) ^ n := pow_pos F.p_pos_real n
  have hset : {J : ℕ → Fin F.p | ℓ ≤ F.expSum n J} =
      {J | ℓ ≤ F.expSum n (F.extendWord (fun i : Fin n => J i))} := by
    ext J
    simp only [Set.mem_ofPred_eq]
    rw [F.expSum_congr (fun i hi => F.extendWord_restrict J i hi) n le_rfl]
  have hc := F.letters_real_eq_card_words n (fun w => ℓ ≤ F.expSum n (F.extendWord w))
  beta_reduce at hc
  rw [F.oneDigitTV_eq_sum hq k n ℓ hℓ, hset, hc, div_le_iff₀ hp,
    mul_div_assoc', div_mul_cancel₀ _ hp.ne']
  unfold oneDigitInner
  refine (sum_sum_abs_sum_ite_le _ _ _ _ _ _).trans ?_
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  split_ifs
  · simpa using sum_abs_topDigitWeight_le hq hℓ _
  · simp

/-- Step (1b) of Lemma 7: the marks `M⁰` of the first `n₀ + m` letters are a function of the
marks `M⁰` of the first `n₀` letters and of the letters at positions `n₀, …, n₀ + m − 1`. -/
theorem marks_concat_congr (k n₀ m : ℕ) {J J' : ℕ → Fin F.p}
    (hJ : ∀ i, n₀ ≤ i → i < n₀ + m → J i = J' i)
    (h : F.marks k 0 n₀ 1 J = F.marks k 0 n₀ 1 J') :
    F.marks k 0 (n₀ + m) 1 J = F.marks k 0 (n₀ + m) 1 J' := by
  have hS := congrArg Marks.expSum h
  have hc := congrArg Marks.counts h
  have hf := congrArg Marks.firstK h
  have hl := congrArg Marks.lastK h
  simp only [marks] at hS hc hf hl
  have hsplit : ∀ J : ℕ → Fin F.p, F.forwardString (n₀ + m) J =
      (List.ofFn fun i : Fin m => J (n₀ + i)).reverse ++ F.forwardString n₀ J := by
    intro J
    unfold forwardString
    rw [List.ofFn_add, List.reverse_append]
    rfl
  have hA : (List.ofFn fun i : Fin m => J (n₀ + i)) = (List.ofFn fun i : Fin m => J' (n₀ + i)) :=
    List.ofFn_inj.mpr (funext fun i => hJ _ (by omega) (by omega))
  have hlen : ∀ J : ℕ → Fin F.p, (F.forwardString n₀ J).length = n₀ := fun J => by
    simp [forwardString]
  have hpre : ∀ J : ℕ → Fin F.p,
      (List.ofFn fun i : Fin (min (n₀ + m) ⌊(0 : ℝ) * ((1 : ℕ) : ℝ)⌋₊) => J i) = [] := fun J =>
    List.eq_nil_of_length_eq_zero (by simp)
  unfold marks
  rw [hsplit J, hsplit J', hA, hpre J, hpre J']
  have hE : F.expSum (n₀ + m) J = F.expSum (n₀ + m) J' := by
    unfold expSum at hS ⊢
    rw [Finset.sum_range_add, Finset.sum_range_add, hS]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by
      rw [hJ _ (by omega) (by have := Finset.mem_range.1 hi; omega)]
  rw [hE, listWordCount_prepend_congr k _ ((hlen J).trans (hlen J').symm) hc hf,
    take_append_congr_of_take k _ hf]
  congr 1
  rw [List.drop_append, List.drop_append, List.length_reverse, List.length_ofFn,
    show n₀ + m - k - m = n₀ - k by omega]
  congr 1

/-- Step (1b) of Lemma 7: the marks of the whole word as a function of the marks of its first
`n₀` letters and of the remaining word. -/
noncomputable def marksExtend (k n₀ m : ℕ) (μ₁ : Marks F.p k) (w₂ : Fin m → Fin F.p) :
    Marks F.p k := by
  classical
  exact if h : ∃ w₁ : Fin n₀ → Fin F.p, F.marks k 0 n₀ 1 (F.extendWord w₁) = μ₁ then
    F.marks k 0 (n₀ + m) 1 (F.extendWord (Fin.append h.choose w₂)) else μ₁

/-- Step (1b) of Lemma 7: the first `n₀` letters of `w₁ ++ w₂` are those of `w₁`. -/
theorem extendWord_append_of_lt {n₀ m : ℕ} (w₁ : Fin n₀ → Fin F.p) (w₂ : Fin m → Fin F.p)
    {i : ℕ} (hi : i < n₀) : F.extendWord (Fin.append w₁ w₂) i = F.extendWord w₁ i := by
  unfold extendWord
  rw [dite_eq_left (by omega : i < n₀ + m), dite_eq_left hi]
  exact Fin.append_left w₁ w₂ ⟨i, hi⟩

/-- Step (1b) of Lemma 7: the letters of `w₁ ++ w₂` after position `n₀` are those of `w₂`. -/
theorem extendWord_append_of_ge {n₀ m : ℕ} (w₁ : Fin n₀ → Fin F.p) (w₂ : Fin m → Fin F.p)
    {i : ℕ} (hi : n₀ ≤ i) (hi' : i < n₀ + m) :
    F.extendWord (Fin.append w₁ w₂) i = w₂ ⟨i - n₀, by omega⟩ := by
  unfold extendWord
  rw [dite_eq_left hi']
  have : (⟨i, hi'⟩ : Fin (n₀ + m)) = Fin.natAdd n₀ ⟨i - n₀, by omega⟩ := Fin.ext (by simp; omega)
  rw [this, Fin.append_right]

/-- Step (1b) of Lemma 7: `Table.marksExtend` computes the marks of `w₁ ++ w₂` from those of
`w₁`; this is where `Table.marks_concat_congr` is used. -/
theorem marks_append_eq_marksExtend (k n₀ m : ℕ) (w₁ : Fin n₀ → Fin F.p)
    (w₂ : Fin m → Fin F.p) :
    F.marks k 0 (n₀ + m) 1 (F.extendWord (Fin.append w₁ w₂)) =
      F.marksExtend k n₀ m (F.marks k 0 n₀ 1 (F.extendWord w₁)) w₂ := by
  classical
  have hex : ∃ w : Fin n₀ → Fin F.p, F.marks k 0 n₀ 1 (F.extendWord w) =
      F.marks k 0 n₀ 1 (F.extendWord w₁) := ⟨w₁, rfl⟩
  unfold marksExtend
  rw [dite_eq_left hex]
  refine F.marks_concat_congr k n₀ m (fun i hi hi' => ?_) ?_
  · rw [F.extendWord_append_of_ge _ _ hi hi', F.extendWord_append_of_ge _ _ hi hi']
  · rw [F.marks_congr k 0 1 (fun i hi => F.extendWord_append_of_lt w₁ w₂ hi),
      F.marks_congr k 0 1 (fun i hi => F.extendWord_append_of_lt hex.choose w₂ hi)]
    exact hex.choose_spec.symm

open Classical in
/-- Step (1b) of Lemma 7: the inner sums for `n₀ + m` letters split into those for the first `n₀`
letters, fibred by `Table.marksExtend`, and the part of the words with `S_{n₀} < ℓ ≤ S_{n₀+m}`. -/
theorem oneDigitInner_add_eq (hq : 0 < F.q) (k n₀ m ℓ : ℕ) (μ : Marks F.p k) (v : ℕ) :
    F.oneDigitInner k (n₀ + m) ℓ μ v =
      ∑ w₂ : Fin m → Fin F.p, ∑ μ₁ ∈ univ.image (fun w : Fin n₀ → Fin F.p =>
        F.marks k 0 n₀ 1 (F.extendWord w)),
          (if F.marksExtend k n₀ m μ₁ w₂ = μ then F.oneDigitInner k n₀ ℓ μ₁ v else 0) +
      ∑ w : Fin (n₀ + m) → Fin F.p, if F.marks k 0 (n₀ + m) 1 (F.extendWord w) = μ ∧
        (¬ ℓ ≤ F.expSum n₀ (F.extendWord w) ∧ ℓ ≤ F.expSum (n₀ + m) (F.extendWord w)) then
          topDigitWeight F.q ℓ (F.wordClass (n₀ + m) ℓ w) v else 0 := by
  have hsplit : F.oneDigitInner k (n₀ + m) ℓ μ v =
      (∑ w : Fin (n₀ + m) → Fin F.p, if F.marks k 0 (n₀ + m) 1 (F.extendWord w) = μ ∧
        ℓ ≤ F.expSum n₀ (F.extendWord w) then
          topDigitWeight F.q ℓ (F.wordClass (n₀ + m) ℓ w) v else 0) +
      ∑ w : Fin (n₀ + m) → Fin F.p, if F.marks k 0 (n₀ + m) 1 (F.extendWord w) = μ ∧
        (¬ ℓ ≤ F.expSum n₀ (F.extendWord w) ∧ ℓ ≤ F.expSum (n₀ + m) (F.extendWord w)) then
          topDigitWeight F.q ℓ (F.wordClass (n₀ + m) ℓ w) v else 0 := by
    unfold oneDigitInner
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hmono : F.expSum n₀ (F.extendWord w) ≤ F.expSum (n₀ + m) (F.extendWord w) :=
      F.expSum_mono _ (Nat.le_add_right n₀ m)
    by_cases h2 : ℓ ≤ F.expSum n₀ (F.extendWord w)
    · have h3 : ℓ ≤ F.expSum (n₀ + m) (F.extendWord w) := h2.trans hmono
      simp [h2, h3]
    · simp [h2]
  rw [hsplit]
  congr 1
  rw [← (Fintype.sum_equiv (Fin.appendEquiv n₀ m) _ _ (fun x => rfl)), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun w₂ _ => ?_
  have e : ∀ w₁ : Fin n₀ → Fin F.p,
      (if F.marks k 0 (n₀ + m) 1 (F.extendWord ((Fin.appendEquiv n₀ m) (w₁, w₂))) = μ ∧
        ℓ ≤ F.expSum n₀ (F.extendWord ((Fin.appendEquiv n₀ m) (w₁, w₂))) then
          topDigitWeight F.q ℓ (F.wordClass (n₀ + m) ℓ ((Fin.appendEquiv n₀ m) (w₁, w₂))) v
        else 0) =
      if F.marksExtend k n₀ m (F.marks k 0 n₀ 1 (F.extendWord w₁)) w₂ = μ ∧
        ℓ ≤ F.expSum n₀ (F.extendWord w₁) then topDigitWeight F.q ℓ (F.wordClass n₀ ℓ w₁) v
        else 0 := by
    intro w₁
    change (if F.marks k 0 (n₀ + m) 1 (F.extendWord (Fin.append w₁ w₂)) = μ ∧
        ℓ ≤ F.expSum n₀ (F.extendWord (Fin.append w₁ w₂)) then
          topDigitWeight F.q ℓ (F.wordClass (n₀ + m) ℓ (Fin.append w₁ w₂)) v else 0) = _
    have hlt : ∀ i < n₀, F.extendWord (Fin.append w₁ w₂) i = F.extendWord w₁ i :=
      fun i hi => F.extendWord_append_of_lt w₁ w₂ hi
    have hS : F.expSum n₀ (F.extendWord (Fin.append w₁ w₂)) = F.expSum n₀ (F.extendWord w₁) :=
      F.expSum_congr hlt n₀ le_rfl
    rw [F.marks_append_eq_marksExtend, hS]
    by_cases hc : F.marksExtend k n₀ m (F.marks k 0 n₀ 1 (F.extendWord w₁)) w₂ = μ ∧
        ℓ ≤ F.expSum n₀ (F.extendWord w₁)
    · rw [ite_eq_left hc, ite_eq_left hc]
      congr 1
      unfold wordClass
      refine classRep_congr hq ?_
      rw [F.eval_offset_eq _ (hS ▸ hc.2) (Nat.le_add_right n₀ m), F.offset_congr hlt]
    · rw [ite_eq_right hc, ite_eq_right hc]
  refine (Finset.sum_congr rfl fun w₁ _ => e w₁).trans ?_
  exact sum_ite_fiber_eq (fun w₁ : Fin n₀ → Fin F.p => F.marks k 0 n₀ 1 (F.extendWord w₁)) _
    (fun w => Finset.mem_image_of_mem
      (fun w₁ : Fin n₀ → Fin F.p => F.marks k 0 n₀ 1 (F.extendWord w₁)) (Finset.mem_univ w))
    (fun μ₁ => F.marksExtend k n₀ m μ₁ w₂ = μ) (fun w₁ => ℓ ≤ F.expSum n₀ (F.extendWord w₁))
    (fun w₁ => topDigitWeight F.q ℓ (F.wordClass n₀ ℓ w₁) v)

open Classical in
/-- Step (1b) of Lemma 7:
`Table.oneDigitTV k (n₀ + m) ℓ ≤ Table.oneDigitTV k n₀ ℓ + 2 P(S_{n₀} < ℓ)`. -/
theorem oneDigitTV_add_le (hq : 0 < F.q) (k n₀ m ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    F.oneDigitTV k (n₀ + m) ℓ ≤
      F.oneDigitTV k n₀ ℓ + 2 * F.letters.real {J | F.expSum n₀ J < ℓ} := by
  have hp0 : (0 : ℝ) < (F.p : ℝ) ^ n₀ := pow_pos F.p_pos_real _
  have hpm : (0 : ℝ) < (F.p : ℝ) ^ m := pow_pos F.p_pos_real _
  set S := univ.image (fun w : Fin (n₀ + m) → Fin F.p => F.marks k 0 (n₀ + m) 1 (F.extendWord w))
  set S₀ := univ.image (fun w : Fin n₀ → Fin F.p => F.marks k 0 n₀ 1 (F.extendWord w))
  set N := F.q ^ ℓ
  set T₀ := ∑ μ₁ ∈ S₀, ∑ v ∈ range N, |F.oneDigitInner k n₀ ℓ μ₁ v|
  set Bad := (univ.filter fun w : Fin (n₀ + m) → Fin F.p => F.expSum n₀ (F.extendWord w) < ℓ).card
    with hBad
  have hmain : ∑ μ ∈ S, ∑ v ∈ range N, |F.oneDigitInner k (n₀ + m) ℓ μ v| ≤
      (F.p : ℝ) ^ m * T₀ + 2 * Bad := by
    simp_rw [F.oneDigitInner_add_eq hq k n₀ m ℓ]
    calc _ ≤ ∑ μ ∈ S, ∑ v ∈ range N, ((∑ w₂ : Fin m → Fin F.p, |∑ μ₁ ∈ S₀,
            (if F.marksExtend k n₀ m μ₁ w₂ = μ then F.oneDigitInner k n₀ ℓ μ₁ v else 0)|) +
          |∑ w : Fin (n₀ + m) → Fin F.p, if F.marks k 0 (n₀ + m) 1 (F.extendWord w) = μ ∧
            (¬ ℓ ≤ F.expSum n₀ (F.extendWord w) ∧ ℓ ≤ F.expSum (n₀ + m) (F.extendWord w)) then
              topDigitWeight F.q ℓ (F.wordClass (n₀ + m) ℓ w) v else 0|) := by
          refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun v _ => ?_
          exact (abs_add_le _ _).trans (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)
      _ = ∑ w₂ : Fin m → Fin F.p, ∑ μ ∈ S, ∑ v ∈ range N, |∑ μ₁ ∈ S₀,
            (if F.marksExtend k n₀ m μ₁ w₂ = μ then F.oneDigitInner k n₀ ℓ μ₁ v else 0)| +
          ∑ μ ∈ S, ∑ v ∈ range N,
          |∑ w : Fin (n₀ + m) → Fin F.p, if F.marks k 0 (n₀ + m) 1 (F.extendWord w) = μ ∧
            (¬ ℓ ≤ F.expSum n₀ (F.extendWord w) ∧ ℓ ≤ F.expSum (n₀ + m) (F.extendWord w)) then
              topDigitWeight F.q ℓ (F.wordClass (n₀ + m) ℓ w) v else 0| := by
          simp only [Finset.sum_add_distrib]
          congr 1
          rw [show (∑ μ ∈ S, ∑ v ∈ range N, ∑ w₂ : Fin m → Fin F.p, |∑ μ₁ ∈ S₀,
              (if F.marksExtend k n₀ m μ₁ w₂ = μ then F.oneDigitInner k n₀ ℓ μ₁ v else 0)|) =
              ∑ μ ∈ S, ∑ w₂ : Fin m → Fin F.p, ∑ v ∈ range N, |∑ μ₁ ∈ S₀,
              (if F.marksExtend k n₀ m μ₁ w₂ = μ then F.oneDigitInner k n₀ ℓ μ₁ v else 0)| from
            Finset.sum_congr rfl fun μ _ => Finset.sum_comm]
          exact Finset.sum_comm
      _ ≤ ∑ _w₂ : Fin m → Fin F.p, T₀ + ∑ w : Fin (n₀ + m) → Fin F.p,
            if (¬ ℓ ≤ F.expSum n₀ (F.extendWord w) ∧ ℓ ≤ F.expSum (n₀ + m) (F.extendWord w)) then
              ∑ v ∈ range N, |topDigitWeight F.q ℓ (F.wordClass (n₀ + m) ℓ w) v| else 0 := by
          gcongr with w₂
          · exact sum_sum_abs_fiber_le S S₀ (fun μ₁ => F.marksExtend k n₀ m μ₁ w₂)
              (F.oneDigitInner k n₀ ℓ) N
          · exact sum_sum_abs_sum_ite_le _ _ _ _ _ _
      _ ≤ (F.p : ℝ) ^ m * T₀ + 2 * Bad := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
          gcongr
          rw [hBad, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun w _ => ?_
          by_cases h1 : ℓ ≤ F.expSum n₀ (F.extendWord w)
          · have h1' : ¬ F.expSum n₀ (F.extendWord w) < ℓ := by omega
            simp [h1, h1']
          · have h1' : F.expSum n₀ (F.extendWord w) < ℓ := by omega
            simp only [h1, h1', not_false_eq_true, true_and, ite_true, Nat.cast_one, mul_one]
            split_ifs
            · exact sum_abs_topDigitWeight_le hq hℓ _
            · norm_num
  have hset : {J : ℕ → Fin F.p | F.expSum n₀ J < ℓ} =
      {J | F.expSum n₀ (F.extendWord (fun i : Fin (n₀ + m) => J i)) < ℓ} := by
    ext J
    simp only [Set.mem_ofPred_eq]
    rw [F.expSum_congr (fun i hi => F.extendWord_restrict J i hi) n₀ (Nat.le_add_right n₀ m)]
  have hc := F.letters_real_eq_card_words (n₀ + m)
    (fun w => F.expSum n₀ (F.extendWord w) < ℓ)
  beta_reduce at hc
  rw [F.oneDigitTV_eq_sum hq k (n₀ + m) ℓ hℓ, F.oneDigitTV_eq_sum hq k n₀ ℓ hℓ, hset, hc,
    div_le_iff₀ (pow_pos F.p_pos_real _)]
  refine hmain.trans (le_of_eq ?_)
  rw [pow_add]
  field_simp
  rfl

/-- Steps (1a) and (1b) of Lemma 7: an exponential tail lies below every negative power. -/
theorem exp_neg_mul_le_rpow_neg {c A : ℝ} (hc : 0 < c) (hA : 0 < A) {x : ℝ} (hx : 0 < x) :
    Real.exp (-(c * x)) ≤ (A / c) ^ A * x ^ (-A) := by
  have hy : 0 < c / A * x := by positivity
  have h1 : Real.exp (-(c / A * x)) ≤ A / c * x⁻¹ := by
    rw [Real.exp_neg]
    have h2 : c / A * x ≤ Real.exp (c / A * x) := by
      have := Real.add_one_le_exp (c / A * x); linarith
    calc (Real.exp (c / A * x))⁻¹ ≤ (c / A * x)⁻¹ := inv_anti₀ hy h2
      _ = A / c * x⁻¹ := by rw [mul_inv, inv_div]
  have e : Real.exp (-(c * x)) = Real.exp (-(c / A * x)) ^ A := by
    rw [← Real.exp_mul]; congr 1; field_simp
  rw [e, Real.rpow_neg hx.le, ← Real.inv_rpow hx.le, ← Real.mul_rpow (by positivity)
    (by positivity)]
  exact Real.rpow_le_rpow (Real.exp_pos _).le h1 hA.le

/-- Steps (1a)–(1d) of Lemma 7 assembled: for an admissible table, the bound of
`Table.MiddleRangeBound k` on the middle range `(1 − η) ℓ / μ ≤ n ≤ ⌈2 ℓ / μ⌉` gives
`Table.oneDigitTV k n ℓ ≤ C_A ℓ^{-A}` for all `n ≥ 1` and `ℓ ≥ 2`. Below the range (step (1a))
`Table.oneDigitTV k n ℓ ≤ 2 P(S_n ≥ ℓ)`; above it (step (1b))
`Table.oneDigitTV k n ℓ ≤ Table.oneDigitTV k ⌈2 ℓ / μ⌉ ℓ + 2 P(S_{⌈2ℓ/μ⌉} < ℓ)`; both probabilities are exponentially small in
`ℓ` by Hoeffding's inequality. -/
theorem oneDigitBound_of_middleRangeBound (F : Table) (hF : F.Admissible) (k : ℕ)
    (h : F.MiddleRangeBound k) : F.OneDigitBound k := by
  intro A hA
  obtain ⟨η, C₀, hη, hC₀⟩ := h A hA
  have hμ : 0 < F.mu := F.mu_pos hF
  have hq : 0 < F.q := by have := hF.two_le_q; omega
  obtain ⟨j, hj⟩ := F.exists_d_pos hF
  have hD : (0 : ℝ) < F.dstar := by
    have : F.d j ≤ F.dstar := Finset.le_sup (f := F.d) (Finset.mem_univ j)
    exact_mod_cast lt_of_lt_of_le hj this
  set D : ℝ := (F.dstar : ℝ) with hDdef
  set c : ℝ := min (2 * η ^ 2 * F.mu / D ^ 2) (F.mu / D ^ 2) with hcdef
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcD1 : c * D ^ 2 ≤ 2 * η ^ 2 * F.mu := by
    have := min_le_left (2 * η ^ 2 * F.mu / D ^ 2) (F.mu / D ^ 2)
    rwa [← hcdef, le_div_iff₀ (by positivity)] at this
  have hcD2 : c * D ^ 2 ≤ F.mu := by
    have := min_le_right (2 * η ^ 2 * F.mu / D ^ 2) (F.mu / D ^ 2)
    rwa [← hcdef, le_div_iff₀ (by positivity)] at this
  set K : ℝ := (A / c) ^ A with hKdef
  have hK : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  refine ⟨max C₀ 0 + 2 * K, fun n ℓ hn hℓ => ?_⟩
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hpow : 0 < (ℓ : ℝ) ^ (-A) := Real.rpow_pos_of_pos hℓpos _
  have hexp : Real.exp (-(c * ℓ)) ≤ K * (ℓ : ℝ) ^ (-A) := exp_neg_mul_le_rpow_neg hc hA hℓpos
  have hC₀' : C₀ * (ℓ : ℝ) ^ (-A) ≤ max C₀ 0 * (ℓ : ℝ) ^ (-A) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hpow.le
  have hmax0 : 0 ≤ max C₀ 0 * (ℓ : ℝ) ^ (-A) := mul_nonneg (le_max_right _ _) hpow.le
  have hKpow : 0 ≤ K * (ℓ : ℝ) ^ (-A) := mul_nonneg hK hpow.le
  have hgoal : (max C₀ 0 + 2 * K) * (ℓ : ℝ) ^ (-A) =
      max C₀ 0 * (ℓ : ℝ) ^ (-A) + 2 * (K * (ℓ : ℝ) ^ (-A)) := by ring
  rw [hgoal]
  by_cases h1 : (n : ℝ) < (1 - η) * ℓ / F.mu
  · -- step (1a)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [lt_div_iff₀ hμ] at h1
    have hr : η * ℓ ≤ ℓ - F.mu * n := by nlinarith
    have hnl : F.mu * n ≤ ℓ := by nlinarith
    have hP : F.letters.real {J | ℓ ≤ F.expSum n J} ≤ Real.exp (-(c * ℓ)) := by
      have hsub := F.letters_expSum_gt_le n (r := ℓ - F.mu * n) (by nlinarith)
      have e : {J : ℕ → Fin F.p | ℓ ≤ F.expSum n J} =
          {J | F.mu * n + (ℓ - F.mu * n) ≤ (F.expSum n J : ℝ)} := by
        ext J
        simp only [Set.mem_ofPred_eq, add_sub_cancel, Nat.cast_le]
      rw [e]
      refine hsub.trans (Real.exp_le_exp.2 ?_)
      rw [div_le_iff₀ (by positivity)]
      have key : c * ℓ * (n * D ^ 2) ≤ 2 * (ℓ - F.mu * n) ^ 2 := by
        calc c * ℓ * (n * D ^ 2) = (c * D ^ 2) * (ℓ * n) := by ring
          _ ≤ (2 * η ^ 2 * F.mu) * (ℓ * n) := mul_le_mul_of_nonneg_right hcD1 (by positivity)
          _ = 2 * η ^ 2 * ℓ * (F.mu * n) := by ring
          _ ≤ 2 * η ^ 2 * ℓ * ℓ := mul_le_mul_of_nonneg_left hnl (by positivity)
          _ = 2 * (η * ℓ) ^ 2 := by ring
          _ ≤ 2 * (ℓ - F.mu * n) ^ 2 := by gcongr
      linarith
    calc F.oneDigitTV k n ℓ ≤ 2 * F.letters.real {J | ℓ ≤ F.expSum n J} :=
          F.oneDigitTV_le_two_mul hq k n ℓ hℓ1
      _ ≤ max C₀ 0 * (ℓ : ℝ) ^ (-A) + 2 * (K * (ℓ : ℝ) ^ (-A)) := by linarith
  · push Not at h1
    by_cases h2 : n ≤ ⌈2 * (ℓ : ℝ) / F.mu⌉₊
    · linarith [hC₀ ℓ n hℓ h1 h2]
    · -- step (1b)
      push Not at h2
      set n₀ := ⌈2 * (ℓ : ℝ) / F.mu⌉₊ with hn₀
      obtain ⟨m, rfl⟩ : ∃ m, n = n₀ + m := ⟨n - n₀, by omega⟩
      have hn₀r : 2 * (ℓ : ℝ) / F.mu ≤ n₀ := Nat.le_ceil _
      have h2l : 2 * (ℓ : ℝ) ≤ F.mu * n₀ := by
        have := (div_le_iff₀ hμ).1 hn₀r; linarith
      have hn₀pos : (0 : ℝ) < n₀ := lt_of_lt_of_le (by positivity) hn₀r
      have hmid : (1 - η) * (ℓ : ℝ) / F.mu ≤ n₀ := by
        refine le_trans ?_ hn₀r
        gcongr
        linarith
      have hT0 := hC₀ ℓ n₀ hℓ hmid le_rfl
      have hP : F.letters.real {J | F.expSum n₀ J < ℓ} ≤ Real.exp (-(c * ℓ)) := by
        have hsub := F.letters_expSum_lt_le n₀ (r := F.mu * n₀ - ℓ) (by linarith)
        have hss : {J : ℕ → Fin F.p | F.expSum n₀ J < ℓ} ⊆
            {J | (F.expSum n₀ J : ℝ) ≤ F.mu * n₀ - (F.mu * n₀ - ℓ)} := by
          intro J hJ
          simp only [Set.mem_ofPred_eq] at hJ ⊢
          rw [sub_sub_cancel]
          exact_mod_cast hJ.le
        refine (measureReal_mono hss).trans (hsub.trans (Real.exp_le_exp.2 ?_))
        rw [div_le_iff₀ (by positivity)]
        have key : c * ℓ * (n₀ * D ^ 2) ≤ 2 * (F.mu * n₀ - ℓ) ^ 2 := by
          calc c * ℓ * (n₀ * D ^ 2) = (c * D ^ 2) * (ℓ * n₀) := by ring
            _ ≤ F.mu * (ℓ * n₀) := mul_le_mul_of_nonneg_right hcD2 (by positivity)
            _ ≤ 2 * (F.mu * n₀ - ℓ) ^ 2 := by nlinarith
        linarith
      calc F.oneDigitTV k (n₀ + m) ℓ
          ≤ F.oneDigitTV k n₀ ℓ + 2 * F.letters.real {J | F.expSum n₀ J < ℓ} :=
            F.oneDigitTV_add_le hq k n₀ m ℓ hℓ1
        _ ≤ max C₀ 0 * (ℓ : ℝ) ^ (-A) + 2 * (K * (ℓ : ℝ) ^ (-A)) := by linarith

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
