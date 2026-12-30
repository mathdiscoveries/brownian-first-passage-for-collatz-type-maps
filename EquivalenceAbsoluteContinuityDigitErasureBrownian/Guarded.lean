/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ErasureSetup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units

/-!
# Two guarded words and the structure of bad pairs (Lemmas 3 and 4)

Fix `k` and `h = 2k + 2`. The reversed letters `J_{t+1}, …, J_{t+h}` (the values `J t, …,
J (t + h - 1)`) form the block `u = a^{k+1} b a^k` of the forward string when they are
`guardU a b k`, and the block `w = a^k b a^{k+1}` when they are `guardW a b k`. Swapping the two
middle letters (`swapAt J (t + k)`) turns one block into the other.

* `Table.marks_swapAt_eq`: when `t + h ≤ n` and `⌊δ m⌋ ≤ t`, the swap changes no mark (Lemma 3(i)).
* `Table.offset_sub_of_guarded`: for an admissible table and `t + h ≤ n`, it changes `B_n` by `C q^{S_t} p^{-(t+h)}` (Lemma 3(ii)),
  with `C = Table.guardConst a b k ≠ 0` whenever `a ≠ b` (`Table.guardConst_ne_zero`).
* `Table.pow_lt_of_badPair` and `Table.eq_of_badPair_near`: Lemma 4(b), (c).
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology

namespace Table

/-- The reversed letters of the block `u = a^{k+1} b a^k`: `b` at the place `k`, `a` elsewhere. -/
def guardU {p : ℕ} (a b : Fin p) (k : ℕ) (i : Fin (2 * k + 2)) : Fin p :=
  if (i : ℕ) = k then b else a

/-- The reversed letters of the block `w = a^k b a^{k+1}`: `b` at the place `k + 1`, `a`
elsewhere. -/
def guardW {p : ℕ} (a b : Fin p) (k : ℕ) (i : Fin (2 * k + 2)) : Fin p :=
  if (i : ℕ) = k + 1 then b else a

/-- The letters `J` with the letters at the places `s` and `s + 1` exchanged. -/
def swapAt {p : ℕ} (J : ℕ → Fin p) (s : ℕ) : ℕ → Fin p :=
  J ∘ Equiv.swap s (s + 1)

/-- Exchanging the two middle letters of a `u`-block gives a `w`-block. -/
theorem swapAt_guardW {p : ℕ} (a b : Fin p) (k t : ℕ) (J : ℕ → Fin p)
    (hJ : ∀ i : Fin (2 * k + 2), J (t + i) = guardU a b k i) (i : Fin (2 * k + 2)) :
    swapAt J (t + k) (t + i) = guardW a b k i := by
  have hi := i.isLt
  have key : ∀ j : ℕ, (hj : j < 2 * k + 2) → J (t + j) = if j = k then b else a :=
    fun j hj => hJ ⟨j, hj⟩
  unfold swapAt guardW
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h3 <;> first
    | omega
    | (rw [show t + k + 1 = t + (k + 1) by omega, key _ (by omega), ite_eq_right (by omega)])
    | (rw [key _ (by omega), ite_eq_left rfl])
    | (rw [key _ (by omega), ite_eq_right (by omega)])

variable (F : Table)

/-- The forward string has length `n`. -/
theorem forwardString_length (n : ℕ) (J : ℕ → Fin F.p) : (F.forwardString n J).length = n := by
  simp [forwardString]

/-- The `y`-th entry of the forward string `J_n … J_1` is `J_{n-y}`, i.e. `J (n - 1 - y)`. -/
theorem forwardString_getElem? (n : ℕ) (J : ℕ → Fin F.p) (y : ℕ) :
    (F.forwardString n J)[y]? = if y < n then some (J (n - 1 - y)) else none := by
  unfold forwardString
  split_ifs with h
  · rw [List.getElem?_reverse (by simpa using h)]
    simp [List.getElem?_ofFn]
    omega
  · simp; omega

/-- Exchanging the letters at `s` and `s + 1` does not change `S_{s'}` for `s' ≤ s`. -/
theorem expSum_swapAt_of_le (J : ℕ → Fin F.p) {s s' : ℕ} (hs : s' ≤ s) :
    F.expSum s' (swapAt J s) = F.expSum s' J := by
  unfold expSum swapAt
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-- Exchanging the letters at `s` and `s + 1` does not change `S_{s'}` for `s' ≥ s + 2`. -/
theorem expSum_swapAt_of_ge (J : ℕ → Fin F.p) {s s' : ℕ} (hs : s + 2 ≤ s') :
    F.expSum s' (swapAt J s) = F.expSum s' J := by
  unfold expSum swapAt
  refine Equiv.Perm.sum_comp (Equiv.swap s (s + 1)) _ (fun i => F.d (J i)) ?_
  intro i hi
  simp only [Set.mem_ofPred_eq] at hi
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hi (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))

/-- Window counts are unchanged when two adjacent entries `P, P + 1` of a list are exchanged
and the entries at `P + 1 - k, …, P + k` other than `P + 1` all equal `a`: a combinatorial
form of Lemma 3(i). -/
theorem listWordCount_swap {p : ℕ} (k P : ℕ) (l l' : List (Fin p)) (a b : Fin p)
    (hlen : l'.length = l.length) (hk : k ≤ P) (hP : P + k + 1 ≤ l.length)
    (hf' : ∀ y, l'[y]? = l[Equiv.swap P (P + 1) y]?)
    (ha : ∀ y, P + 1 - k ≤ y → y ≤ P + k → y ≠ P + 1 → l[y]? = some a)
    (hb : l[P + 1]? = some b) :
    listWordCount k l' = listWordCount k l := by
  funext w
  unfold listWordCount
  rw [hlen]
  set len := l.length
  let σ : ℕ → ℕ := fun x =>
    if P + 1 - k ≤ x ∧ x ≤ P + 1 then (if x = P + 1 - k then P + 1 else x - 1) else x
  let τ : ℕ → ℕ := fun y =>
    if P + 1 - k ≤ y ∧ y ≤ P + 1 then (if y = P + 1 then P + 1 - k else y + 1) else y
  have hστ : ∀ y, σ (τ y) = y := by
    intro y; simp only [σ, τ]; split_ifs <;> omega
  have hτσ : ∀ x, τ (σ x) = x := by
    intro x; simp only [σ, τ]; split_ifs <;> omega
  have hσle : ∀ x, x + k ≤ len → σ x + k ≤ len := by
    intro x hx; simp only [σ]; split_ifs <;> omega
  have hτle : ∀ x, x + k ≤ len → τ x + k ≤ len := by
    intro x hx; simp only [τ]; split_ifs <;> omega
  -- the entries of `l'` near the block
  have hfa : ∀ y, P + 1 - k ≤ y → y ≤ P + k →
      l[y]? = some (if y = P + 1 then b else a) := by
    intro y h1 h2; split_ifs with h
    · rw [h, hb]
    · exact ha y h1 h2 h
  have hfa' : ∀ y, 1 ≤ k → P + 1 - k ≤ y → y ≤ P + k →
      l'[y]? = some (if y = P then b else a) := by
    intro y hk1 h1 h2
    rw [hf', Equiv.swap_apply_def]
    split_ifs <;> first
      | omega
      | rw [ha P (by omega) (by omega) (by omega)]
      | rw [ha y h1 h2 (by omega)]
  have hwin : ∀ x (i : ℕ), i < k → l[x + i]? = l'[σ x + i]? := by
    intro x i hi
    simp only [σ]
    split_ifs with h1 h2
    · rw [hfa _ (by omega) (by omega), hfa' _ (by omega) (by omega) (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [hfa _ (by omega) (by omega), hfa' _ (by omega) (by omega) (by omega)]
      congr 2
      exact propext (by omega)
    · rw [hf', Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  symm
  refine Finset.card_nbij' σ τ ?_ ?_ (fun x _ => hτσ x) (fun y _ => hστ y)
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx ⊢
    refine ⟨by have := hσle x hx.2.1; omega, hσle x hx.2.1, fun i => ?_⟩
    rw [← hwin x i i.isLt]
    exact hx.2.2 i
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hy ⊢
    refine ⟨by have := hτle y hy.2.1; omega, hτle y hy.2.1, fun i => ?_⟩
    rw [hwin (τ y) i i.isLt, hστ]
    exact hy.2.2 i

/-- **Lemma 3(i).** If the reversed letters `J t, …, J (t + 2k + 1)` form the block
`guardU a b k` (the forward word `a^{k+1} b a^k`), `t + 2k + 2 ≤ n` and the prefix length
`⌊δ m⌋` is at most `t`, then exchanging the two middle letters of the block changes none of the
marks `M_{n,k,m}`. -/
theorem marks_swapAt_eq (k : ℕ) (δ : ℝ) (n m t : ℕ) (J : ℕ → Fin F.p) (a b : Fin F.p)
    (hJ : ∀ i : Fin (2 * k + 2), J (t + i) = guardU a b k i) (hn : t + (2 * k + 2) ≤ n)
    (hδ : ⌊δ * m⌋₊ ≤ t) :
    F.marks k δ n m (swapAt J (t + k)) = F.marks k δ n m J := by
  have key : ∀ j : ℕ, j < 2 * k + 2 → J (t + j) = if j = k then b else a :=
    fun j hj => hJ ⟨j, hj⟩
  set s := t + k
  set P := n - 2 - s
  have hrel : ∀ y, (F.forwardString n (swapAt J s))[y]? =
      (F.forwardString n J)[Equiv.swap P (P + 1) y]? := by
    intro y
    rw [forwardString_getElem?, forwardString_getElem?]
    simp only [swapAt, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> first | rfl | omega | (congr 2; omega)
  have hfa : ∀ y, P + 1 - k ≤ y → y ≤ P + k → y ≠ P + 1 →
      (F.forwardString n J)[y]? = some a := by
    intro y h1 h2 h3
    rw [forwardString_getElem?, ite_eq_left (by omega),
      show n - 1 - y = t + (n - 1 - y - t) by omega, key _ (by omega), ite_eq_right (by omega)]
  have hfb : (F.forwardString n J)[P + 1]? = some b := by
    rw [forwardString_getElem?, ite_eq_left (by omega), show n - 1 - (P + 1) = t + k by omega,
      key _ (by omega), ite_eq_left rfl]
  have hcount : listWordCount k (F.forwardString n (swapAt J s)) =
      listWordCount k (F.forwardString n J) :=
    listWordCount_swap k P _ _ a b (by simp [forwardString_length]) (by omega)
      (by rw [forwardString_length]; omega) hrel hfa hfb
  have htake : (F.forwardString n (swapAt J s)).take k = (F.forwardString n J).take k := by
    apply List.ext_getElem?
    intro y
    rw [List.getElem?_take, List.getElem?_take]
    split_ifs with h
    · rw [hrel, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    · rfl
  have hdrop : (F.forwardString n (swapAt J s)).drop (n - k) =
      (F.forwardString n J).drop (n - k) := by
    apply List.ext_getElem?
    intro y
    rw [List.getElem?_drop, List.getElem?_drop, hrel,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have hpre : (List.ofFn fun i : Fin (min n ⌊δ * m⌋₊) => swapAt J s i) =
      List.ofFn fun i : Fin (min n ⌊δ * m⌋₊) => J i := by
    congr 1
    funext i
    have := i.isLt
    simp only [swapAt, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  unfold marks
  rw [F.expSum_swapAt_of_ge J (show s + 2 ≤ n by omega), hcount, htake, hdrop, hpre]

/-- The constant `C = p^k q^{k d_a} ((q^{d_b} − p) r_a − (q^{d_a} − p) r_b)` of Lemma 3(ii). -/
def guardConst (a b : Fin F.p) (k : ℕ) : ℤ :=
  (F.p : ℤ) ^ k * (F.q : ℤ) ^ (k * F.d a) *
    (((F.q : ℤ) ^ F.d b - F.p) * F.r a - ((F.q : ℤ) ^ F.d a - F.p) * F.r b)

/-- **Lemma 3(ii), `C ≠ 0`.** For an admissible table and letters `a ≠ b` the constant
`guardConst a b k` is nonzero: modulo `p` its last factor is `q^{d_a + d_b} (b − a) ≢ 0`. -/
theorem guardConst_ne_zero (hF : F.Admissible) {a b : Fin F.p} (hab : a ≠ b) (k : ℕ) :
    F.guardConst a b k ≠ 0 := by
  have hq0 : (F.q : ℤ) ≠ 0 := by have := hF.two_le_q; positivity
  have hp0 : (F.p : ℤ) ≠ 0 := by have := F.hp; positivity
  unfold guardConst
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp0) (pow_ne_zero _ hq0)) ?_
  intro hE
  have hc : ∀ j : Fin F.p, ((F.r j : ℤ) : ZMod F.p) =
      -((F.q : ZMod F.p) ^ F.d j * (j.val : ZMod F.p)) := by
    intro j
    have h := (ZMod.intCast_eq_intCast_iff _ _ F.p).mpr (hF.cong j)
    push_cast at h
    linear_combination h
  have hE' := congrArg (fun z : ℤ => (z : ZMod F.p)) hE
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_zero,
    hc, ZMod.natCast_self] at hE'
  have hu : IsUnit ((F.q : ZMod F.p) ^ (F.d a + F.d b)) :=
    ((ZMod.isUnit_iff_coprime F.q F.p).mpr hF.coprime.symm).pow _
  have hba : (b.val : ZMod F.p) - (a.val : ZMod F.p) = 0 := by
    have : (F.q : ZMod F.p) ^ (F.d a + F.d b) * ((b.val : ZMod F.p) - a.val) = 0 := by
      linear_combination hE'
    exact (hu.mul_right_eq_zero).mp this
  have := (ZMod.natCast_eq_natCast_iff' b.val a.val F.p).mp (sub_eq_zero.mp hba)
  rw [Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt a.isLt] at this
  exact hab (Fin.ext this.symm)

/-- `S_{s+1} = S_s + d_{J_{s+1}}`. -/
theorem expSum_succ (J : ℕ → Fin F.p) (s : ℕ) :
    F.expSum (s + 1) J = F.expSum s J + F.d (J s) := by
  unfold expSum; rw [Finset.sum_range_succ]

/-- Exchanging the letters `J s = b` and `J (s + 1) = a` changes `B_n` (`n ≥ s + 2`) by
`q^{S_s} p^{-(s+2)} ((q^{d_b} − p) r_a − (q^{d_a} − p) r_b)`. -/
theorem offset_sub_swapAt (hF : F.Admissible) (J : ℕ → Fin F.p) {a b : Fin F.p} {s n : ℕ}
    (hn : s + 2 ≤ n) (hb : J s = b) (ha : J (s + 1) = a) :
    F.offset n J - F.offset n (swapAt J s) =
      (F.q : QAdic F.q) ^ F.expSum s J * Ring.inverse (F.p : QAdic F.q) ^ (s + 2) *
        ((((F.q : ℤ) ^ F.d b - F.p) * F.r a - ((F.q : ℤ) ^ F.d a - F.p) * F.r b : ℤ) :
          QAdic F.q) := by
  have hu : (F.p : QAdic F.q) * Ring.inverse (F.p : QAdic F.q) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_natCast_p F hF)
  set u := Ring.inverse (F.p : QAdic F.q)
  have hJ's : swapAt J s s = a := by simp [swapAt, ha]
  have hJ's1 : swapAt J s (s + 1) = b := by simp [swapAt, hb]
  unfold offset
  rw [← Finset.sum_range_add_sum_Ico _ hn, ← Finset.sum_range_add_sum_Ico _ hn]
  have hIco : ∑ i ∈ Finset.Ico (s + 2) n, (F.q : QAdic F.q) ^ F.expSum i (swapAt J s) *
      u ^ (i + 1) * (F.r (swapAt J s i) : QAdic F.q) =
      ∑ i ∈ Finset.Ico (s + 2) n, (F.q : QAdic F.q) ^ F.expSum i J * u ^ (i + 1) *
        (F.r (J i) : QAdic F.q) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    rw [F.expSum_swapAt_of_ge J hi.1]
    simp only [swapAt, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have hlow : ∑ i ∈ Finset.range s, (F.q : QAdic F.q) ^ F.expSum i (swapAt J s) *
      u ^ (i + 1) * (F.r (swapAt J s i) : QAdic F.q) =
      ∑ i ∈ Finset.range s, (F.q : QAdic F.q) ^ F.expSum i J * u ^ (i + 1) *
        (F.r (J i) : QAdic F.q) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [F.expSum_swapAt_of_le J hi.le]
    simp only [swapAt, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  rw [hIco, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, hlow, F.expSum_succ J s, F.expSum_succ (swapAt J s) s,
    F.expSum_swapAt_of_le J le_rfl, hJ's, hJ's1, hb, ha]
  push_cast
  linear_combination (-((F.q : QAdic F.q) ^ F.expSum s J * u ^ (s + 1) *
    ((F.r b : QAdic F.q) - F.r a))) * hu

/-- **Lemma 3(ii).** If the reversed letters `J t, …, J (t + 2k + 1)` form the block
`guardU a b k` and `t + 2k + 2 ≤ n`, exchanging the two middle letters of the block (which
gives the block `guardW a b k`) changes `B_n` by `C q^{S_t} p^{-(t + 2k + 2)}`, where
`C = guardConst a b k`. -/
theorem offset_sub_of_guarded (hF : F.Admissible) (k n t : ℕ) (J : ℕ → Fin F.p)
    (a b : Fin F.p) (hJ : ∀ i : Fin (2 * k + 2), J (t + i) = guardU a b k i)
    (hn : t + (2 * k + 2) ≤ n) :
    F.offset n J - F.offset n (swapAt J (t + k)) =
      (F.guardConst a b k : QAdic F.q) * (F.q : QAdic F.q) ^ F.expSum t J *
        Ring.inverse (F.p : QAdic F.q) ^ (t + (2 * k + 2)) := by
  have key : ∀ j : ℕ, j < 2 * k + 2 → J (t + j) = if j = k then b else a :=
    fun j hj => hJ ⟨j, hj⟩
  have hu : (F.p : QAdic F.q) * Ring.inverse (F.p : QAdic F.q) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_natCast_p F hF)
  set u := Ring.inverse (F.p : QAdic F.q)
  have hS : F.expSum (t + k) J = F.expSum t J + k * F.d a := by
    unfold expSum
    rw [Finset.sum_range_add]
    congr 1
    rw [Finset.sum_congr rfl fun i hi => by
      rw [key i (by rw [Finset.mem_range] at hi; omega),
        ite_eq_right (by rw [Finset.mem_range] at hi; omega)]]
    simp
  have hpow : u ^ (t + (2 * k + 2)) * (F.p : QAdic F.q) ^ k = u ^ (t + k + 2) := by
    rw [show t + (2 * k + 2) = (t + k + 2) + k by omega, pow_add, mul_assoc, ← mul_pow,
      mul_comm u, hu, one_pow, mul_one]
  rw [F.offset_sub_swapAt hF J (show t + k + 2 ≤ n by omega)
    (by rw [key k (by omega), ite_eq_left rfl])
    (by rw [show t + k + 1 = t + (k + 1) by omega, key _ (by omega), ite_eq_right (by omega)]),
    hS, ← hpow]
  unfold guardConst
  push_cast
  ring

/-! ## Lemma 4: bad pairs -/

/-- **Lemma 4(b).** If `z ≠ 0` witnesses a bad pair, `|z| < ε q^{λ-i}`, and `p^H ∣ z p^s` with
`H ≥ s`, then `p^{H-s} < ε q^{λ-i}`. -/
theorem pow_lt_of_badPair {ε : ℝ} {lam i s H : ℕ} {z : ℤ} (hz : z ≠ 0)
    (hlt : |(z : ℝ)| < ε * (F.q : ℝ) ^ (lam - i)) (hH : (F.p : ℤ) ^ H ∣ z * (F.p : ℤ) ^ s)
    (hs : s ≤ H) : (F.p : ℝ) ^ (H - s) < ε * (F.q : ℝ) ^ (lam - i) := by
  have hp0 : (F.p : ℤ) ^ s ≠ 0 := pow_ne_zero _ (by have := F.hp; positivity)
  have hdvd : (F.p : ℤ) ^ (H - s) ∣ z := by
    rw [show H = (H - s) + s by omega, pow_add] at hH
    exact (mul_dvd_mul_iff_right hp0).mp hH
  have hle : (F.p : ℤ) ^ (H - s) ≤ |z| :=
    Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs _ _).mpr hdvd)
  have : (F.p : ℝ) ^ (H - s) ≤ |(z : ℝ)| := by exact_mod_cast hle
  linarith

/-- **Lemma 4(c).** Let `2 ε p^K q^K < 1`. If `z` witnesses the bad pair `(i, s)` and `z'` the
bad pair `(i', s')` (that is `z p^s ≡ c (mod q^{λ-i})`, `|z| < ε q^{λ-i}`, and likewise for
`z'`), with `i, i' ≤ λ`, `|i − i'| ≤ K` and `s ≤ s' ≤ s + K`, then `z = p^{s'-s} z'`; so the two
pairs have the same `N = z p^s = z' p^{s'}`. -/
theorem eq_of_badPair_near (hF : F.Admissible) {ε : ℝ} {K lam i i' s s' : ℕ} {c z z' : ℤ}
    (hε : 2 * ε * (F.p : ℝ) ^ K * (F.q : ℝ) ^ K < 1)
    (hz : (F.q : ℤ) ^ (lam - i) ∣ z * (F.p : ℤ) ^ s - c)
    (hz' : (F.q : ℤ) ^ (lam - i') ∣ z' * (F.p : ℤ) ^ s' - c)
    (hlt : |(z : ℝ)| < ε * (F.q : ℝ) ^ (lam - i))
    (hlt' : |(z' : ℝ)| < ε * (F.q : ℝ) ^ (lam - i'))
    (hi : i ≤ lam) (hi' : i' ≤ lam) (hii : i ≤ i' + K) (hii' : i' ≤ i + K)
    (hss : s ≤ s') (hss' : s' ≤ s + K) :
    z = (F.p : ℤ) ^ (s' - s) * z' := by
  set M := lam - max i i'
  have hq1 : (1 : ℝ) ≤ F.q := by have := hF.two_le_q; exact_mod_cast (by omega : 1 ≤ F.q)
  have hp1 : (1 : ℝ) ≤ F.p := by have := F.hp; exact_mod_cast (by omega : 1 ≤ F.p)
  have hdM : (F.q : ℤ) ^ M ∣ (z - (F.p : ℤ) ^ (s' - s) * z') * (F.p : ℤ) ^ s := by
    have h1 : (F.q : ℤ) ^ M ∣ z * (F.p : ℤ) ^ s - c :=
      (pow_dvd_pow _ (by omega)).trans hz
    have h2 : (F.q : ℤ) ^ M ∣ z' * (F.p : ℤ) ^ s' - c :=
      (pow_dvd_pow _ (by omega)).trans hz'
    have he : (F.p : ℤ) ^ s' = (F.p : ℤ) ^ (s' - s) * (F.p : ℤ) ^ s := by
      rw [← pow_add]; congr 1; omega
    have : (z - (F.p : ℤ) ^ (s' - s) * z') * (F.p : ℤ) ^ s =
        (z * (F.p : ℤ) ^ s - c) - (z' * (F.p : ℤ) ^ s' - c) := by
      rw [he]; ring
    rw [this]; exact dvd_sub h1 h2
  have hcop : IsCoprime ((F.q : ℤ) ^ M) ((F.p : ℤ) ^ s) := by
    rw [← Int.natCast_pow, ← Int.natCast_pow, Nat.isCoprime_iff_coprime]
    exact (hF.coprime.symm).pow _ _
  have hd : (F.q : ℤ) ^ M ∣ z - (F.p : ℤ) ^ (s' - s) * z' := hcop.dvd_of_dvd_mul_right hdM
  have hqi : (F.q : ℝ) ^ (lam - i) ≤ (F.q : ℝ) ^ M * (F.q : ℝ) ^ K := by
    rw [← pow_add]; exact pow_le_pow_right₀ hq1 (by omega)
  have hqi' : (F.q : ℝ) ^ (lam - i') ≤ (F.q : ℝ) ^ M * (F.q : ℝ) ^ K := by
    rw [← pow_add]; exact pow_le_pow_right₀ hq1 (by omega)
  have hpK : (F.p : ℝ) ^ (s' - s) ≤ (F.p : ℝ) ^ K := pow_le_pow_right₀ hp1 (by omega)
  have hε0 : 0 ≤ ε := by
    by_contra h
    have : ε * (F.q : ℝ) ^ (lam - i) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith [abs_nonneg (z : ℝ)]
  have hqM : (0 : ℝ) < (F.q : ℝ) ^ M := by positivity
  have hqK : (0 : ℝ) < (F.q : ℝ) ^ K := by positivity
  have hbound : |((z - (F.p : ℤ) ^ (s' - s) * z' : ℤ) : ℝ)| < (F.q : ℝ) ^ M := by
    push_cast
    have h1 : |(z : ℝ)| ≤ ε * ((F.q : ℝ) ^ M * (F.q : ℝ) ^ K) :=
      hlt.le.trans (mul_le_mul_of_nonneg_left hqi hε0)
    have h2 : (F.p : ℝ) ^ (s' - s) * |(z' : ℝ)| ≤
        (F.p : ℝ) ^ K * (ε * ((F.q : ℝ) ^ M * (F.q : ℝ) ^ K)) :=
      mul_le_mul hpK (hlt'.le.trans (mul_le_mul_of_nonneg_left hqi' hε0)) (abs_nonneg _)
        (by positivity)
    have hpK1 : (1 : ℝ) ≤ (F.p : ℝ) ^ K := one_le_pow₀ hp1
    have h3 : |(z : ℝ) - (F.p : ℝ) ^ (s' - s) * z'| ≤
        |(z : ℝ)| + (F.p : ℝ) ^ (s' - s) * |(z' : ℝ)| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (F.p : ℝ) ^ (s' - s))]
    have h4 : ε * ((F.q : ℝ) ^ M * (F.q : ℝ) ^ K) ≤
        (F.p : ℝ) ^ K * (ε * ((F.q : ℝ) ^ M * (F.q : ℝ) ^ K)) :=
      le_mul_of_one_le_left (by positivity) hpK1
    have h5 : 2 * ((F.p : ℝ) ^ K * (ε * ((F.q : ℝ) ^ M * (F.q : ℝ) ^ K))) <
        (F.q : ℝ) ^ M := by
      have := mul_lt_mul_of_pos_right hε hqM
      linarith
    linarith
  have hbound' : |z - (F.p : ℤ) ^ (s' - s) * z'| < (F.q : ℤ) ^ M := by
    have := hbound; push_cast at this ⊢; exact_mod_cast this
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hbound')

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
