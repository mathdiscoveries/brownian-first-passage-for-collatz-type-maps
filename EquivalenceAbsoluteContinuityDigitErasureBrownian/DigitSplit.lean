/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.OneDigit
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Swap
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Hoeffding
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Cells
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Splitting the one-digit discrepancy by the marks on two consecutive blocks
-/
@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
/-! ### Marks of a concatenated word -/

/-- The occurrences of `w` in `X ++ Y` that start in `X` and end in `Y`. -/
def crossWordCount {p : ℕ} (k : ℕ) (X Y : List (Fin p)) (w : Fin k → Fin p) : ℕ :=
  ((range X.length).filter fun a => X.length < a + k ∧ a + k ≤ X.length + Y.length ∧
    ∀ i : Fin k, (X ++ Y)[a + (i : ℕ)]? = some (w i)).card

/-- Step (1c): the word counts of a concatenation are those of the two parts plus the
windows across the cut, which only read the last `k` letters of the first part and the first
`k` letters of the second. -/
theorem listWordCount_append {p : ℕ} {k : ℕ} (hk : 1 ≤ k) (A B : List (Fin p))
    (w : Fin k → Fin p) :
    listWordCount k (A ++ B) w = listWordCount k A w + listWordCount k B w +
      crossWordCount k (A.drop (A.length - k)) (B.take k) w := by
  classical
  unfold listWordCount crossWordCount
  simp only [card_filter, List.length_append, List.length_drop, List.length_take]
  rw [show A.length + B.length + 1 = A.length + (B.length + 1) by omega, sum_range_add,
    sum_range_succ (n := A.length), ite_eq_right (fun h => by omega), add_zero]
  have hB : ∀ x ∈ range (B.length + 1), (if A.length + x + k ≤ A.length + B.length ∧
      ∀ i : Fin k, (A ++ B)[A.length + x + (i : ℕ)]? = some (w i) then 1 else 0) =
      (if x + k ≤ B.length ∧ ∀ i : Fin k, B[x + (i : ℕ)]? = some (w i) then 1 else 0) := by
    intro x _
    have e : (A.length + x + k ≤ A.length + B.length ∧
        ∀ i : Fin k, (A ++ B)[A.length + x + (i : ℕ)]? = some (w i)) ↔
        (x + k ≤ B.length ∧ ∀ i : Fin k, B[x + (i : ℕ)]? = some (w i)) := by
      refine and_congr (by omega) (forall_congr' fun i => ?_)
      rw [List.getElem?_append_right (by omega), show A.length + x + (i : ℕ) - A.length =
        x + i by omega]
    simp only [e]
  have hsum : ∀ x ∈ range A.length, (if x + k ≤ A.length + B.length ∧
      ∀ i : Fin k, (A ++ B)[x + (i : ℕ)]? = some (w i) then 1 else 0) =
      (if x + k ≤ A.length ∧ ∀ i : Fin k, A[x + (i : ℕ)]? = some (w i) then 1 else 0) +
      (if A.length < x + k ∧ x + k ≤ A.length + B.length ∧
        ∀ i : Fin k, (A ++ B)[x + (i : ℕ)]? = some (w i) then 1 else 0) := by
    intro x _
    by_cases hx : x + k ≤ A.length
    · have e : (x + k ≤ A.length + B.length ∧
          ∀ i : Fin k, (A ++ B)[x + (i : ℕ)]? = some (w i)) ↔
          (x + k ≤ A.length ∧ ∀ i : Fin k, A[x + (i : ℕ)]? = some (w i)) := by
        refine and_congr (by omega) (forall_congr' fun i => ?_)
        rw [List.getElem?_append_left (by omega)]
      have hn : ¬ A.length < x + k := by omega
      simp only [e, hn, false_and, ite_false, add_zero]
    · have hlt : A.length < x + k := by omega
      simp only [hx, hlt, false_and, true_and, ite_false, zero_add]
  have hcross : ∑ x ∈ range A.length, (if A.length < x + k ∧ x + k ≤ A.length + B.length ∧
      ∀ i : Fin k, (A ++ B)[x + (i : ℕ)]? = some (w i) then 1 else 0) =
      ∑ x ∈ range (A.length - (A.length - k)),
        (if A.length - (A.length - k) < x + k ∧
          x + k ≤ A.length - (A.length - k) + min k B.length ∧
        ∀ i : Fin k, (A.drop (A.length - k) ++ B.take k)[x + (i : ℕ)]? = some (w i)
          then 1 else 0) := by
    conv_lhs => rw [show A.length = (A.length - k) + (A.length - (A.length - k)) by omega]
    rw [sum_range_add]
    rw [sum_eq_zero (fun x hx => ite_eq_right (fun h => by have := mem_range.mp hx; omega)),
      zero_add]
    refine sum_congr rfl fun x hx => ?_
    have hxt := mem_range.mp hx
    have hent : ∀ j < A.length - (A.length - k) + k,
        (A ++ B)[A.length - k + j]? = (A.drop (A.length - k) ++ B.take k)[j]? := by
      intro j hj
      by_cases hjt : j < A.length - (A.length - k)
      · rw [List.getElem?_append_left (by omega), List.getElem?_append_left
          (by rw [List.length_drop]; omega), List.getElem?_drop]
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right
          (by rw [List.length_drop]; omega), List.length_drop, List.getElem?_take_of_lt
          (by omega)]
        congr 1; omega
    have e : (A.length - k + (A.length - (A.length - k)) < A.length - k + x + k ∧
        A.length - k + x + k ≤ A.length - k + (A.length - (A.length - k)) + B.length ∧
        ∀ i : Fin k, (A ++ B)[A.length - k + x + (i : ℕ)]? = some (w i)) ↔
        (A.length - (A.length - k) < x + k ∧
          x + k ≤ A.length - (A.length - k) + min k B.length ∧
        ∀ i : Fin k, (A.drop (A.length - k) ++ B.take k)[x + (i : ℕ)]? = some (w i)) := by
      refine and_congr (by omega) (and_congr (by omega) (forall_congr' fun i => ?_))
      rw [add_assoc, hent _ (by omega)]
    simp only [e]
  rw [sum_congr rfl hsum, sum_add_distrib, hcross, sum_congr rfl hB]
  ring

/-- The first `k` letters of a concatenation are read off the first `k` letters of each
part; used for the first symbols in `Table.marks_joinSeq`. -/
theorem take_append_take_eq {α : Type*} (A B : List α) (k : ℕ) :
    (A ++ B).take k = (A.take k ++ B.take k).take k := by
  rw [List.take_append, List.take_append, List.take_take, List.length_take, List.take_take]
  have e : k - A.length = min (k - min k A.length) k := by omega
  rw [e, min_self]

/-- Dropping past the end gives the empty list; used for the last symbols in
`Table.marks_joinSeq`. -/
theorem drop_eq_drop_of {α : Type*} (l : List α) {i j : ℕ}
    (h : i = j ∨ (l.length ≤ i ∧ l.length ≤ j)) : l.drop i = l.drop j := by
  rcases h with rfl | ⟨hi, hj⟩
  · rfl
  · rw [List.drop_eq_nil_of_le hi, List.drop_eq_nil_of_le hj]

/-- The concatenation `J₁ J₂` of the first `b` letters of `J₁` with the letters of `J₂`. -/
def joinSeq {p : ℕ} (b : ℕ) (J₁ J₂ : ℕ → Fin p) : ℕ → Fin p :=
  fun i => if i < b then J₁ i else J₂ (i - b)

/-- The marks of a concatenated word as a function of the marks of its two parts (the first
part `m₁` of length `b`, the second `m₂`); the reversed prefix is empty. -/
def combineMarks {p : ℕ} (k : ℕ) (m₁ m₂ : Marks p k) : Marks p k :=
  ⟨m₁.expSum + m₂.expSum,
    fun w => m₂.counts w + m₁.counts w + crossWordCount k m₂.lastK m₁.firstK w,
    (m₂.firstK ++ m₁.firstK).take k,
    (m₂.lastK ++ m₁.lastK).drop (m₂.lastK.length + m₁.lastK.length - k), []⟩

namespace Table

variable (F : Table)

/-- Step (1c): the exponent sum is additive over the cut. -/
theorem expSum_joinSeq (b c : ℕ) (J₁ J₂ : ℕ → Fin F.p) :
    F.expSum (b + c) (joinSeq b J₁ J₂) = F.expSum b J₁ + F.expSum c J₂ := by
  unfold expSum
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => by simp [joinSeq, mem_range.mp hi]
  · exact sum_congr rfl fun i _ => by simp [joinSeq]

theorem expSum_joinSeq_le {b i : ℕ} (hi : i ≤ b) (J₁ J₂ : ℕ → Fin F.p) :
    F.expSum i (joinSeq b J₁ J₂) = F.expSum i J₁ :=
  F.expSum_congr (fun j hj => by simp [joinSeq, show j < b by omega]) i le_rfl

/-- Step (1c): the forward string of `J₁ J₂` is that of `J₂` followed by that of `J₁`. -/
theorem forwardString_joinSeq (b c : ℕ) (J₁ J₂ : ℕ → Fin F.p) :
    F.forwardString (b + c) (joinSeq b J₁ J₂) =
      F.forwardString c J₂ ++ F.forwardString b J₁ := by
  apply List.ext_getElem?
  intro y
  rw [F.forwardString_getElem?]
  by_cases hy : y < c
  · rw [List.getElem?_append_left (by rw [F.forwardString_length]; exact hy),
      F.forwardString_getElem?, ite_eq_left hy, ite_eq_left (by omega)]
    simp only [joinSeq, ite_eq_right (show ¬ b + c - 1 - y < b by omega)]
    congr 2; omega
  · rw [List.getElem?_append_right (by rw [F.forwardString_length]; omega),
      F.forwardString_getElem?, F.forwardString_length]
    by_cases hy' : y < b + c
    · rw [ite_eq_left hy', ite_eq_left (by omega)]
      simp only [joinSeq, ite_eq_left (show b + c - 1 - y < b by omega)]
      congr 2; omega
    · rw [ite_eq_right hy', ite_eq_right (by omega)]

/-- Step (1c): the marks `M⁰` of `J₁ J₂` are recovered from the marks of the two parts. -/
theorem marks_joinSeq {k : ℕ} (hk : 1 ≤ k) (b c : ℕ) (J₁ J₂ : ℕ → Fin F.p) :
    F.marks k 0 (b + c) 1 (joinSeq b J₁ J₂) =
      combineMarks k (F.marks k 0 b 1 J₁) (F.marks k 0 c 1 J₂) := by
  unfold marks combineMarks
  simp only [zero_mul, Nat.floor_zero, Nat.min_zero, List.ofFn_zero]
  rw [F.forwardString_joinSeq, F.expSum_joinSeq]
  set A := F.forwardString c J₂
  set B := F.forwardString b J₁
  have hA : A.length = c := F.forwardString_length c J₂
  have hB : B.length = b := F.forwardString_length b J₁
  congr 1
  · funext w
    rw [listWordCount_append hk, hA]
  · exact take_append_take_eq A B k
  · rw [List.drop_append, List.drop_append, List.drop_drop, List.drop_drop, List.length_drop,
      List.length_drop, hA, hB]
    congr 1 <;> apply drop_eq_drop_of <;> omega

end Table
/-! ### Characters of `ℤ / N` and the one-digit Parseval bound -/

/-- The phase `e(t / N) = exp(2πi t / N)`. -/
noncomputable def unitPhase (N : ℕ) (t : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (N : ℂ))

/-- Step (1d)(γ): phases multiply. -/
theorem unitPhase_add (N : ℕ) (s t : ℤ) :
    unitPhase N (s + t) = unitPhase N s * unitPhase N t := by
  unfold unitPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Step (1d)(γ): an integer phase is trivial. -/
theorem unitPhase_eq_one_of_dvd {N : ℕ} (hN : N ≠ 0) {t : ℤ} (h : (N : ℤ) ∣ t) :
    unitPhase N t = 1 := by
  obtain ⟨m, rfl⟩ := h
  unfold unitPhase
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [show 2 * Real.pi * Complex.I * (((N : ℤ) * m : ℤ) : ℂ) / (N : ℂ) =
    (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp]
  exact Complex.exp_int_mul_two_pi_mul_I m

/-- Step (1d)(γ): the phase depends on `t` modulo `N`. -/
theorem unitPhase_congr {N : ℕ} (hN : N ≠ 0) {s t : ℤ} (h : (N : ℤ) ∣ s - t) :
    unitPhase N s = unitPhase N t := by
  rw [show s = (s - t) + t by ring, unitPhase_add, unitPhase_eq_one_of_dvd hN h, one_mul]

/-- Step (1d)(γ): the phases have modulus one. -/
theorem norm_unitPhase (N : ℕ) (t : ℤ) : ‖unitPhase N t‖ = 1 := by
  unfold unitPhase
  rw [show 2 * Real.pi * Complex.I * (t : ℂ) / (N : ℂ) =
    ((2 * Real.pi * t / N : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Step (1d)(γ): conjugation reverses the phase. -/
theorem conj_unitPhase (N : ℕ) (t : ℤ) :
    (starRingEnd ℂ) (unitPhase N t) = unitPhase N (-t) := by
  unfold unitPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    map_natCast, map_ofNat]
  push_cast
  ring

/-- Step (1d)(γ): scaling the modulus and the phase together. -/
theorem unitPhase_mul_mul {a M : ℕ} (ha : a ≠ 0) (t : ℤ) :
    unitPhase (a * M) (a * t) = unitPhase M t := by
  unfold unitPhase
  congr 1
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  push_cast
  field_simp

/-- Step (1d)(γ): orthogonality, `Σ_{ξ < N} e(ξ t / N) = N · 1[N ∣ t]`. -/
theorem sum_unitPhase {N : ℕ} (hN : 0 < N) (t : ℤ) :
    ∑ ξ ∈ range N, unitPhase N (ξ * t) = if (N : ℤ) ∣ t then (N : ℂ) else 0 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set r := unitPhase N t
  have hpow : ∀ ξ : ℕ, unitPhase N (ξ * t) = r ^ ξ := by
    intro ξ
    unfold r unitPhase
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [hpow]
  split_ifs with h
  · have : r = 1 := unitPhase_eq_one_of_dvd hN.ne' h
    rw [this]
    simp
  · have hr1 : r ≠ 1 := by
      intro h1
      unfold r unitPhase at h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      apply h
      refine ⟨m, ?_⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have : (t : ℂ) = (N : ℂ) * m := by
        have := hm
        field_simp at this
        linear_combination this
      exact_mod_cast this
    have hrN : r ^ N = 1 := by
      rw [← hpow]
      exact unitPhase_eq_one_of_dvd hN.ne' (dvd_mul_right _ _)
    rw [geom_sum_eq hr1, hrN, sub_self, zero_div]

/-- Step (1d)(γ): the orthogonality relation for a weighted family of phases (Parseval). -/
theorem sum_norm_sq_phase {ι : Type*} {N : ℕ} (hN : 0 < N) (X : Finset ι) (c : ι → ℝ)
    (f : ι → ℤ) :
    ∑ ξ ∈ range N, ‖∑ x ∈ X, (c x : ℂ) * unitPhase N (ξ * f x)‖ ^ 2 =
      N * ∑ x ∈ X, ∑ y ∈ X, if (N : ℤ) ∣ f x - f y then c x * c y else 0 := by
  have key : ∀ ξ : ℕ, ((‖∑ x ∈ X, (c x : ℂ) * unitPhase N (ξ * f x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ X, ∑ y ∈ X, ((c x * c y : ℝ) : ℂ) * unitPhase N (ξ * (f x - f y)) := by
    intro ξ
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [map_mul, Complex.conj_ofReal, conj_unitPhase, mul_sub, sub_eq_add_neg,
      unitPhase_add, ← mul_neg]
    push_cast
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [key]
  rw [sum_comm]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum, sum_unitPhase hN]
  split_ifs <;> push_cast <;> ring

/-- The Fourier coefficient `ĝ(ξ) = Σ_{v < N} g(v) e(ξ v / N)`. -/
noncomputable def fourierCoeffN (N : ℕ) (g : ℕ → ℝ) (ξ : ℕ) : ℂ :=
  ∑ v ∈ range N, (g v : ℂ) * unitPhase N (ξ * v)

/-- The average of `g` over the top digit: `(1/q) Σ_{j<q} g((v mod q^{ℓ-1}) + j q^{ℓ-1})`. -/
noncomputable def topAvg (q ℓ : ℕ) (g : ℕ → ℝ) (v : ℕ) : ℝ :=
  (∑ j ∈ range q, g (v % q ^ (ℓ - 1) + j * q ^ (ℓ - 1))) / q

/-- The one-digit defect `Σ_{v < q^ℓ} |g(v) − topAvg g (v)|`. -/
noncomputable def digitDefect (q ℓ : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ v ∈ range (q ^ ℓ), |g v - topAvg q ℓ g v|

/-- Step (1c): the residues modulo `q^ℓ` split as a low part below `q^{ℓ-1}` and a top digit. -/
theorem sum_range_mul_split {M : Type*} [AddCommMonoid M] (a Q : ℕ) (f : ℕ → M) :
    ∑ v ∈ range (a * Q), f v = ∑ j ∈ range a, ∑ r ∈ range Q, f (r + j * Q) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [add_comm]

/-- `q^ℓ = q · q^{ℓ-1}` for `ℓ ≥ 1`. -/
theorem pow_eq_mul_pow_pred {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) : q ^ ℓ = q * q ^ (ℓ - 1) := by
  rw [← pow_succ']; congr 1; omega

/-- Step (1c): the top-digit average preserves sums. -/
theorem sum_topAvg {q ℓ : ℕ} (hq : 0 < q) (hℓ : 1 ≤ ℓ) (g : ℕ → ℝ) :
    ∑ v ∈ range (q ^ ℓ), topAvg q ℓ g v = ∑ v ∈ range (q ^ ℓ), g v := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [pow_eq_mul_pow_pred hℓ, sum_range_mul_split, sum_range_mul_split]
  unfold topAvg
  have hmod : ∀ j, ∀ r ∈ range (q ^ (ℓ - 1)), (r + j * q ^ (ℓ - 1)) % q ^ (ℓ - 1) = r := by
    intro j r hr
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_range.mp hr)]
  rw [sum_congr rfl fun j _ => sum_congr rfl fun r hr => by rw [hmod j r hr]]
  rw [sum_const, card_range, nsmul_eq_mul, ← sum_div, mul_div_assoc', mul_div_cancel_left₀ _ hq',
    sum_comm]

/-- Step (1c): the averaging is linear. -/
theorem topAvg_sum {ι : Type*} (q ℓ : ℕ) (S : Finset ι) (g : ι → ℕ → ℝ) (v : ℕ) :
    topAvg q ℓ (fun u => ∑ i ∈ S, g i u) v = ∑ i ∈ S, topAvg q ℓ (g i) v := by
  unfold topAvg
  rw [sum_comm, sum_div]

/-- Step (1c): the defect is subadditive. -/
theorem digitDefect_sum_le {ι : Type*} (q ℓ : ℕ) (S : Finset ι) (g : ι → ℕ → ℝ) :
    digitDefect q ℓ (fun u => ∑ i ∈ S, g i u) ≤ ∑ i ∈ S, digitDefect q ℓ (g i) := by
  unfold digitDefect
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  rw [topAvg_sum, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

theorem digitDefect_add_le (q ℓ : ℕ) (g h : ℕ → ℝ) :
    digitDefect q ℓ (fun u => g u + h u) ≤ digitDefect q ℓ g + digitDefect q ℓ h := by
  have := digitDefect_sum_le q ℓ (univ : Finset (Fin 2)) (fun i => if i = 0 then g else h)
  simpa [Fin.sum_univ_two] using this

/-- Step (1a)/(1c): the trivial bound, twice the total mass. -/
theorem digitDefect_le_two_mul {q ℓ : ℕ} (hq : 0 < q) (hℓ : 1 ≤ ℓ) (g : ℕ → ℝ)
    (hg : ∀ v, 0 ≤ g v) : digitDefect q ℓ g ≤ 2 * ∑ v ∈ range (q ^ ℓ), g v := by
  unfold digitDefect
  have hA : ∀ v, 0 ≤ topAvg q ℓ g v := fun v =>
    div_nonneg (sum_nonneg fun _ _ => hg _) (Nat.cast_nonneg _)
  calc ∑ v ∈ range (q ^ ℓ), |g v - topAvg q ℓ g v|
      ≤ ∑ v ∈ range (q ^ ℓ), (g v + topAvg q ℓ g v) := sum_le_sum fun v _ => by
        rw [abs_le]; constructor <;> linarith [hg v, hA v]
    _ = 2 * ∑ v ∈ range (q ^ ℓ), g v := by rw [sum_add_distrib, sum_topAvg hq hℓ]; ring

/-- Step (1d)(γ): the Fourier transform of the top-digit average is `ĝ(ξ) · 1[q ∣ ξ]`. -/
theorem fourierCoeffN_topAvg {q ℓ : ℕ} (hq : 0 < q) (hℓ : 1 ≤ ℓ) (g : ℕ → ℝ) (ξ : ℕ) :
    fourierCoeffN (q ^ ℓ) (topAvg q ℓ g) ξ =
      if (q : ℤ) ∣ ξ then fourierCoeffN (q ^ ℓ) g ξ else 0 := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  set Q := q ^ (ℓ - 1)
  have hQ : Q ≠ 0 := pow_ne_zero _ hq.ne'
  have hN : q ^ ℓ = q * Q := pow_eq_mul_pow_pred hℓ
  unfold fourierCoeffN
  rw [hN, sum_range_mul_split, sum_range_mul_split]
  have hmod : ∀ j, ∀ r ∈ range Q, (r + j * Q) % Q = r := by
    intro j r hr
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_range.mp hr)]
  have hph : ∀ j r : ℕ, unitPhase (q * Q) (ξ * ((r + j * Q : ℕ) : ℤ)) =
      unitPhase (q * Q) (ξ * r) * unitPhase q (j * ξ) := by
    intro j r
    rw [show (ξ : ℤ) * ((r + j * Q : ℕ) : ℤ) = ξ * r + Q * (j * ξ) by push_cast; ring,
      unitPhase_add, mul_comm q Q, unitPhase_mul_mul hQ]
  unfold topAvg
  simp only [hph]
  rw [sum_congr rfl fun j _ => sum_congr rfl fun r hr => by rw [hmod j r hr]]
  have hsumq := sum_unitPhase hq (ξ : ℤ)
  split_ifs with h
  · have h1 : ∀ j : ℕ, unitPhase q (j * ξ) = 1 := fun j =>
      unitPhase_eq_one_of_dvd hq.ne' (Dvd.dvd.mul_left h _)
    simp only [h1, mul_one]
    rw [sum_const, card_range, nsmul_eq_mul, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_mul]
    push_cast
    field_simp
    rw [mul_comm]
  · rw [ite_eq_right h] at hsumq
    rw [sum_comm]
    refine sum_eq_zero fun r _ => ?_
    simp_rw [← mul_assoc]
    rw [← mul_sum, hsumq, mul_zero]

/-- Step (1d)(γ): `Σ_v |g − topAvg g| ≤ (Σ_{q ∤ ξ} |ĝ(ξ)|²)^{1/2}`, by Cauchy–Schwarz, Parseval
and the vanishing of the transform of the defect at `q ∣ ξ`. -/
theorem digitDefect_le_sqrt {q ℓ : ℕ} (hq : 0 < q) (hℓ : 1 ≤ ℓ) (g : ℕ → ℝ) :
    digitDefect q ℓ g ≤ Real.sqrt (∑ ξ ∈ (range (q ^ ℓ)).filter (fun ξ : ℕ => ¬ (q : ℤ) ∣ (ξ : ℤ)),
      ‖fourierCoeffN (q ^ ℓ) g ξ‖ ^ 2) := by
  set N := q ^ ℓ
  have hN : 0 < N := pow_pos hq ℓ
  set D : ℕ → ℝ := fun v => g v - topAvg q ℓ g v
  have hCS : (digitDefect q ℓ g) ^ 2 ≤ N * ∑ v ∈ range N, D v ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := range N) (f := fun v => |D v|)
    simpa [digitDefect, D, sq_abs] using this
  have hPars : (N : ℝ) * ∑ v ∈ range N, D v ^ 2 =
      ∑ ξ ∈ range N, ‖fourierCoeffN N D ξ‖ ^ 2 := by
    unfold fourierCoeffN
    rw [sum_norm_sq_phase hN (range N) D (fun v => (v : ℤ))]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    rw [sum_eq_single x]
    · rw [ite_eq_left (by simp)]; ring
    · intro y hy hyx
      rw [ite_eq_right]
      intro hdvd
      apply hyx
      have hx' := mem_range.mp hx
      have hy' := mem_range.mp hy
      obtain ⟨m, hm⟩ := hdvd
      have : m = 0 := by
        by_contra hm0
        have h1 : (N : ℤ) ≤ |(x : ℤ) - y| := by
          rw [hm, abs_mul]
          have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
          have hN0 : (0 : ℤ) ≤ N := by positivity
          rw [abs_of_nonneg hN0]
          nlinarith
        have : |(x : ℤ) - y| < N := by
          rw [abs_lt]; constructor <;> omega
        omega
      subst this
      omega
    · intro h; exact absurd hx h
  have hD : ∀ ξ, fourierCoeffN N D ξ = if (q : ℤ) ∣ ξ then 0 else fourierCoeffN N g ξ := by
    intro ξ
    have hsub : fourierCoeffN N D ξ = fourierCoeffN N g ξ - fourierCoeffN N (topAvg q ℓ g) ξ := by
      unfold fourierCoeffN
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      simp only [D]
      push_cast
      ring
    rw [hsub, fourierCoeffN_topAvg hq hℓ]
    split_ifs <;> ring
  have hsum : ∑ ξ ∈ range N, ‖fourierCoeffN N D ξ‖ ^ 2 =
      ∑ ξ ∈ (range N).filter (fun ξ : ℕ => ¬ (q : ℤ) ∣ (ξ : ℤ)), ‖fourierCoeffN N g ξ‖ ^ 2 := by
    rw [sum_filter]
    refine sum_congr rfl fun ξ _ => ?_
    rw [hD ξ]
    split_ifs <;> simp
  have h0 : 0 ≤ digitDefect q ℓ g := sum_nonneg fun _ _ => abs_nonneg _
  rw [← abs_of_nonneg h0]
  apply Real.abs_le_sqrt
  rw [← hsum, ← hPars]
  exact hCS

section Fibres

variable {q : ℕ}

/-- The canonical representative in `[0, q^ℓ)` of the level `ℓ` of `x`. -/
noncomputable def levelRep (q ℓ : ℕ) (x : QAdic q) : ℕ :=
  ((Quotient.out (AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ x) : ℤ) % (q : ℤ) ^ ℓ).toNat

theorem levelRep_lt (hq : 0 < q) (ℓ : ℕ) (x : QAdic q) : levelRep q ℓ x < q ^ ℓ :=
  toNat_out_emod_lt hq _

theorem eval_eq_levelRep (hq : 0 < q) (ℓ : ℕ) (x : QAdic q) :
    AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ x =
      Submodule.Quotient.mk ((levelRep q ℓ x : ℕ) : ℤ) :=
  (mk_toNat_out_emod hq _).symm

/-- Two residues below `q^ℓ` with the same class are equal. -/
theorem eq_of_mk_eq_mk {ℓ v v' : ℕ} (hv : v < q ^ ℓ) (hv' : v' < q ^ ℓ)
    (h : (Submodule.Quotient.mk (v : ℤ) :
      ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ ℓ • ⊤ : Submodule ℤ ℤ)) = Submodule.Quotient.mk (v' : ℤ)) :
    v = v' := by
  rw [mk_eq_mk_iff] at h
  have h2 : (v' : ℤ) % (q : ℤ) ^ ℓ = (v : ℤ) % (q : ℤ) ^ ℓ := Int.modEq_iff_dvd.mpr h
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hv'),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hv)] at h2
  exact_mod_cast h2.symm

theorem eval_eq_mk_iff_levelRep (hq : 0 < q) {ℓ v : ℕ} (hv : v < q ^ ℓ) (x : QAdic q) :
    AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ x = Submodule.Quotient.mk (v : ℤ) ↔
      levelRep q ℓ x = v := by
  rw [eval_eq_levelRep hq]
  constructor
  · exact eq_of_mk_eq_mk (levelRep_lt hq ℓ x) hv
  · rintro rfl; rfl

/-- The character as a phase of the representative. -/
theorem charAt_eq_unitPhase (hq : 0 < q) (ℓ : ℕ) (ξ : ℤ) (x : QAdic q) :
    charAt q ℓ ξ x = unitPhase (q ^ ℓ) (ξ * (levelRep q ℓ x : ℤ)) := by
  rw [charAt_eq_of_eval hq ℓ ξ _ (eval_eq_levelRep hq ℓ x)]
  unfold unitPhase
  congr 1
  push_cast
  ring

open scoped Classical in
/-- Step (1c)–(1d): the transform of a counting measure of levels is the sum of the
characters. -/
theorem fourierCoeffN_count (hq : 0 < q) (ℓ : ℕ) {ι : Type*} (X : Finset ι)
    (φ : ι → QAdic q) (w : ℝ) (ξ : ℕ) :
    fourierCoeffN (q ^ ℓ) (fun v => w * ((X.filter fun x =>
      AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ (φ x) =
        Submodule.Quotient.mk (v : ℤ)).card : ℝ)) ξ =
      (w : ℂ) * ∑ x ∈ X, charAt q ℓ ξ (φ x) := by
  classical
  unfold fourierCoeffN
  have hfib : ∀ v ∈ range (q ^ ℓ), (X.filter fun x =>
      AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ (φ x) = Submodule.Quotient.mk (v : ℤ)) =
      X.filter fun x => levelRep q ℓ (φ x) = v := by
    intro v hv
    exact filter_congr fun x _ => eval_eq_mk_iff_levelRep hq (mem_range.mp hv) _
  refine (sum_congr rfl fun (v : ℕ) hv => congrArg (fun s : Finset ι =>
    ((w * (s.card : ℝ) : ℝ) : ℂ) * unitPhase (q ^ ℓ) ((ξ : ℤ) * (v : ℤ))) (hfib v hv)).trans ?_
  simp only [charAt_eq_unitPhase hq, mul_sum]
  rw [← sum_fiberwise_of_maps_to (s := X) (t := range (q ^ ℓ))
    (g := fun x => levelRep q ℓ (φ x)) (fun x _ => mem_range.mpr (levelRep_lt hq ℓ _))]
  refine sum_congr rfl fun v _ => ?_
  rw [card_eq_sum_ones, Nat.cast_sum, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2]
  push_cast
  ring

open scoped Classical in
/-- Step (1d)(α): `Σ_ξ |Σ_x w e(ξ x / q^ℓ)|² ≤ q^ℓ w² |X| M` when every level class meets `X`
in at most `M` points (the max-mass bound feeds in here). -/
theorem sum_norm_sq_charSum_le (hq : 0 < q) (ℓ : ℕ) {ι : Type*} (X : Finset ι)
    (φ : ι → QAdic q) (w : ℝ) (M : ℝ)
    (hM : ∀ x ∈ X, ((X.filter fun y => AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ (φ y) =
      AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ (φ x)).card : ℝ) ≤ M) :
    ∑ ξ ∈ range (q ^ ℓ), ‖∑ x ∈ X, (w : ℂ) * charAt q ℓ ξ (φ x)‖ ^ 2 ≤
      (q ^ ℓ : ℕ) * (w ^ 2 * X.card * M) := by
  classical
  have hN : 0 < q ^ ℓ := pow_pos hq ℓ
  simp only [charAt_eq_unitPhase hq]
  rw [sum_norm_sq_phase hN X (fun _ => w) (fun x => (levelRep q ℓ (φ x) : ℤ))]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc (∑ x ∈ X, ∑ y ∈ X, if ((q ^ ℓ : ℕ) : ℤ) ∣ (levelRep q ℓ (φ x) : ℤ) -
        (levelRep q ℓ (φ y) : ℤ) then w * w else 0)
      ≤ ∑ x ∈ X, w ^ 2 * M := sum_le_sum fun x hx => ?_
    _ = w ^ 2 * X.card * M := by rw [sum_const, nsmul_eq_mul]; ring
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, ← sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hsub : (X.filter fun y => ((q ^ ℓ : ℕ) : ℤ) ∣ (levelRep q ℓ (φ x) : ℤ) -
      (levelRep q ℓ (φ y) : ℤ)) = X.filter fun y =>
      AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ (φ y) =
        AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ (φ x) := by
    refine filter_congr fun y _ => ?_
    rw [eval_eq_levelRep hq ℓ (φ y), eval_eq_levelRep hq ℓ (φ x), mk_eq_mk_iff]
    push_cast
    exact dvd_sub_comm
  rw [hsub]
  exact hM x hx

end Fibres

/-! ### The split of the series and the decoding of the first part -/

/-- Step (1d)(α): an interval of integers meets a residue class modulo `N` in at most
`2M/N + 1` points. -/
theorem card_Icc_filter_dvd_le (M N : ℕ) (hN : 0 < N) (r : ℤ) :
    (((Icc (-(M : ℤ)) M).filter fun P => (N : ℤ) ∣ P - r).card : ℝ) ≤ 2 * M / N + 1 := by
  set T := (Icc (-(M : ℤ)) M).filter fun P => (N : ℤ) ∣ P - r
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hmaps : ∀ P ∈ T, ((P + M) / N).toNat ∈ range (2 * M / N + 1) := by
    intro P hP
    obtain ⟨h1, h2⟩ := mem_Icc.mp (mem_filter.mp hP).1
    rw [mem_range, Nat.lt_succ_iff]
    have h0 : 0 ≤ (P + M) / N := Int.ediv_nonneg (by omega) hN'.le
    have hle : (P + M) / N ≤ ((2 * M : ℕ) : ℤ) / (N : ℤ) :=
      Int.ediv_le_ediv hN' (by push_cast; omega)
    have : (((2 * M / N : ℕ)) : ℤ) = ((2 * M : ℕ) : ℤ) / (N : ℤ) := by push_cast; rfl
    omega
  have hinj : Set.InjOn (fun P : ℤ => ((P + M) / N).toNat) T := by
    intro P hP P' hP' hEq
    obtain ⟨h1, _⟩ := mem_Icc.mp (mem_filter.mp hP).1
    obtain ⟨h1', _⟩ := mem_Icc.mp (mem_filter.mp hP').1
    have hd : (N : ℤ) ∣ P - P' := by
      have := dvd_sub (mem_filter.mp hP).2 (mem_filter.mp hP').2
      simpa using this
    have h0 : 0 ≤ (P + M) / N := Int.ediv_nonneg (by omega) hN'.le
    have h0' : 0 ≤ (P' + M) / N := Int.ediv_nonneg (by omega) hN'.le
    have hq : (P + M) / N = (P' + M) / N := by
      have := hEq
      simp only at this
      omega
    have hm : (P + M) % N = (P' + M) % N :=
      Int.modEq_iff_dvd.mpr (by rw [show P' + M - (P + M) = -(P - P') by ring]; exact hd.neg_right)
    rw [Int.emod_def, Int.emod_def, hq] at hm
    linarith
  have hcard := card_le_card_of_injOn _ hmaps hinj
  rw [card_range] at hcard
  calc (T.card : ℝ) ≤ ((2 * M / N + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * M / N + 1 := by
      push_cast
      have := Nat.cast_div_le (α := ℝ) (m := 2 * M) (n := N)
      push_cast at this
      linarith

namespace Table

variable (F : Table)

/-- Step (1c), the identity (0.1): `B_{b+c}(J₁ J₂) = B_b(J₁) + q^{S_b} p^{-b} B_c(J₂)`. -/
theorem offset_joinSeq (b c : ℕ) (J₁ J₂ : ℕ → Fin F.p) :
    F.offset (b + c) (joinSeq b J₁ J₂) = F.offset b J₁ +
      (F.q : QAdic F.q) ^ F.expSum b J₁ * Ring.inverse (F.p : QAdic F.q) ^ b *
        F.offset c J₂ := by
  unfold offset
  rw [sum_range_add, mul_sum]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [F.expSum_joinSeq_le hi'.le]
    simp [joinSeq, hi']
  · refine sum_congr rfl fun i _ => ?_
    rw [F.expSum_joinSeq]
    simp only [joinSeq, show ¬ b + i < b by omega, ite_false, Nat.add_sub_cancel_left]
    rw [pow_add, show b + i + 1 = b + (i + 1) by ring, pow_add]
    ring

/-- Step (1c): the character of `q^S p^{-b} y` at level `ℓ ≥ S` is a character of `y` at level
`ℓ − S`, with frequency `ξ P₀` (`P₀` an inverse of `p^b` modulo `q^ℓ`). -/
theorem charAt_qpow_inv_mul (hF : F.Admissible) {S ℓ b : ℕ} (hS : S ≤ ℓ) {P₀ : ℤ}
    (hP₀ : (F.q : ℤ) ^ ℓ ∣ (F.p : ℤ) ^ b * P₀ - 1) (ξ : ℤ) (y : QAdic F.q) :
    charAt F.q ℓ ξ ((F.q : QAdic F.q) ^ S * Ring.inverse (F.p : QAdic F.q) ^ b * y) =
      charAt F.q (ℓ - S) (ξ * P₀) y := by
  have hq : 0 < F.q := by have := hF.two_le_q; omega
  obtain ⟨Y, hY⟩ := exists_eval_eq_mk y ℓ
  obtain ⟨m, hm⟩ := hP₀
  set u := Ring.inverse (F.p : QAdic F.q) ^ b
  have hu : (F.p : QAdic F.q) ^ b * u = 1 := by
    rw [← mul_pow, Ring.mul_inverse_cancel _ (F.isUnit_natCast_p hF), one_pow]
  have hm' : (F.p : QAdic F.q) ^ b * (P₀ : QAdic F.q) = 1 + (F.q : QAdic F.q) ^ ℓ * m := by
    have := congrArg (fun z : ℤ => (z : QAdic F.q)) hm
    push_cast at this
    linear_combination this
  have key : (F.q : QAdic F.q) ^ S * u * y =
      (F.q : QAdic F.q) ^ S * ((P₀ : QAdic F.q) * y) +
        (F.q : QAdic F.q) ^ ℓ * (-(F.q : QAdic F.q) ^ S * u * m * y) := by
    linear_combination ((F.q : QAdic F.q) ^ S * (P₀ : QAdic F.q) * y) * hu -
      ((F.q : QAdic F.q) ^ S * u * y) * hm'
  have hPy : AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ ℓ ((P₀ : QAdic F.q) * y) =
      Submodule.Quotient.mk (P₀ * Y) := by
    have hc : (P₀ : QAdic F.q) * y = P₀ • y := by rw [zsmul_eq_mul]
    rw [hc]
    have := (AdicCompletion.eval (Ideal.span {((F.q : ℕ) : ℤ)}) ℤ ℓ).map_smul P₀
      (y : AdicCompletion (Ideal.span {((F.q : ℕ) : ℤ)}) ℤ)
    refine this.trans ?_
    rw [hY ℓ le_rfl, ← Submodule.Quotient.mk_smul]
    rfl
  have hlev : AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ ℓ
      ((F.q : QAdic F.q) ^ S * u * y) = Submodule.Quotient.mk ((F.q : ℤ) ^ S * (P₀ * Y)) := by
    change evalAdd F.q ℓ ((F.q : QAdic F.q) ^ S * u * y) = _
    rw [key, map_add, evalAdd_qpow_mul_eq_zero le_rfl, add_zero]
    exact eval_qpow_mul hPy
  rw [charAt_eq_of_eval hq ℓ ξ _ hlev, charAt_eq_of_eval hq (ℓ - S) (ξ * P₀) Y (hY _ (by omega))]
  congr 1
  have hq0 : (F.q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpow : (F.q : ℂ) ^ ℓ = (F.q : ℂ) ^ S * (F.q : ℂ) ^ (ℓ - S) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  push_cast
  field_simp

/-- The integer `P_b = p^b B_b = Σ_{i<b} q^{S_i} p^{b-1-i} r_{J_i}` of step (1d)(α). -/
def realP (b : ℕ) (J : ℕ → Fin F.p) : ℤ :=
  ∑ i ∈ range b, (F.q : ℤ) ^ F.expSum i J * (F.p : ℤ) ^ (b - 1 - i) * F.r (J i)

theorem realP_succ (b : ℕ) (J : ℕ → Fin F.p) :
    F.realP (b + 1) J = F.p * F.realP b J + (F.q : ℤ) ^ F.expSum b J * F.r (J b) := by
  unfold realP
  rw [sum_range_succ, mul_sum]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show b + 1 - 1 - i = (b - 1 - i) + 1 by omega, pow_succ]
    ring
  · simp

/-- Step (1d)(α): `p^b B_b = P_b` in `ℤ_q`. -/
theorem pow_mul_offset (hF : F.Admissible) (b : ℕ) (J : ℕ → Fin F.p) :
    (F.p : QAdic F.q) ^ b * F.offset b J = (F.realP b J : QAdic F.q) := by
  have hpu : (F.p : QAdic F.q) * Ring.inverse (F.p : QAdic F.q) = 1 :=
    Ring.mul_inverse_cancel _ (F.isUnit_natCast_p hF)
  induction b with
  | zero => simp [offset, realP]
  | succ b ih =>
    rw [F.realP_succ]
    unfold offset at ih ⊢
    rw [sum_range_succ]
    push_cast
    rw [← ih]
    have : (F.p : QAdic F.q) ^ (b + 1) * Ring.inverse (F.p : QAdic F.q) ^ (b + 1) = 1 := by
      rw [← mul_pow, hpu, one_pow]
    linear_combination ((F.q : QAdic F.q) ^ F.expSum b J * (F.r (J b) : QAdic F.q)) * this

/-- Step (1d)(α): the level-`ℓ` class of `B_b` fixes `P_b` modulo `q^ℓ`. -/
theorem dvd_realP_sub (hF : F.Admissible) {b ℓ : ℕ} {J : ℕ → Fin F.p} {Y : ℤ}
    (h : AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ ℓ (F.offset b J) =
      Submodule.Quotient.mk Y) :
    (F.q : ℤ) ^ ℓ ∣ F.realP b J - (F.p : ℤ) ^ b * Y := by
  have h1 : AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ ℓ ((F.realP b J : ℤ) : QAdic F.q) =
      Submodule.Quotient.mk ((F.p : ℤ) ^ b * Y) := by
    rw [← F.pow_mul_offset hF]
    have hc : (F.p : QAdic F.q) ^ b * F.offset b J = ((F.p : ℤ) ^ b) • F.offset b J := by
      rw [zsmul_eq_mul]; push_cast; rfl
    rw [hc]
    have := (AdicCompletion.eval (Ideal.span {((F.q : ℕ) : ℤ)}) ℤ ℓ).map_smul ((F.p : ℤ) ^ b)
      (F.offset b J : AdicCompletion (Ideal.span {((F.q : ℕ) : ℤ)}) ℤ)
    refine this.trans ?_
    rw [h, ← Submodule.Quotient.mk_smul]
    rfl
  rw [eval_intCast, mk_eq_mk_iff] at h1
  exact h1

/-- Step (1d)(α), the decoding: the pair `(S_b, P_b)` determines the first `b` letters
(`P_b ≡ −q^{S_b} J_b (mod p)` gives the last letter, then one peels it off). -/
theorem eq_of_realP_eq (hF : F.Admissible) (b : ℕ) {J J' : ℕ → Fin F.p}
    (hS : F.expSum b J = F.expSum b J') (hP : F.realP b J = F.realP b J') :
    ∀ i < b, J i = J' i := by
  induction b with
  | zero => intro i hi; omega
  | succ b ih =>
    rw [F.realP_succ, F.realP_succ] at hP
    rw [expSum_succ, expSum_succ] at hS
    -- the last letter, modulo p
    have hq1 : (F.q : ℤ) ^ F.expSum b J * (F.q : ℤ) ^ F.d (J b) =
        (F.q : ℤ) ^ F.expSum b J' * (F.q : ℤ) ^ F.d (J' b) := by
      rw [← pow_add, ← pow_add, hS]
    have hcop : IsCoprime ((F.q : ℤ) ^ F.expSum b J * (F.q : ℤ) ^ F.d (J b)) (F.p : ℤ) := by
      rw [← pow_add]
      exact (Nat.isCoprime_iff_coprime.mpr hF.coprime.symm).pow_left
    have hlast : J b = J' b := by
      have e1 : (F.p : ℤ) ∣ (F.q : ℤ) ^ F.d (J b) * (J b).val + F.r (J b) :=
        (Int.ModEq.dvd (hF.cong (J b)).symm).trans (by simp)
      have e2 : (F.p : ℤ) ∣ (F.q : ℤ) ^ F.d (J' b) * (J' b).val + F.r (J' b) :=
        (Int.ModEq.dvd (hF.cong (J' b)).symm).trans (by simp)
      have e3 : (F.p : ℤ) ∣ (F.q : ℤ) ^ F.expSum b J * F.r (J b) -
          (F.q : ℤ) ^ F.expSum b J' * F.r (J' b) :=
        ⟨F.realP b J' - F.realP b J, by linear_combination hP⟩
      have hmod : (F.p : ℤ) ∣ ((F.q : ℤ) ^ F.expSum b J * (F.q : ℤ) ^ F.d (J b)) *
          ((J b).val - (J' b).val : ℤ) := by
        have := dvd_sub (dvd_sub (e1.mul_left ((F.q : ℤ) ^ F.expSum b J))
          (e2.mul_left ((F.q : ℤ) ^ F.expSum b J'))) e3
        convert this using 1
        linear_combination (-((J' b).val : ℤ)) * hq1
      have hdv := hcop.symm.dvd_of_dvd_mul_left hmod
      have h2 : ((J b).val : ℤ) % F.p = ((J' b).val : ℤ) % F.p :=
        (Int.modEq_iff_dvd.mpr hdv).symm
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (J b).isLt),
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (J' b).isLt)] at h2
      exact Fin.ext (by exact_mod_cast h2)
    rw [hlast] at hS hP
    have hSb : F.expSum b J = F.expSum b J' := by omega
    rw [hSb] at hP
    have hp0 : (F.p : ℤ) ≠ 0 := by have := F.hp; positivity
    have hPb : F.realP b J = F.realP b J' := by
      have := add_right_cancel hP
      exact mul_left_cancel₀ hp0 this
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact ih hSb hPb i h
    · rw [h]; exact hlast

end Table

/-! ### Words of length `b + c` as pairs of words -/

/-- At most one pair (marks, class) is taken by each word; used to bound the masses that the
triangle inequality leaves over (steps (1c)–(1d)). -/
theorem sum_sum_card_le {ι β : Type*} [Fintype ι] {q : ℕ} (hq : 0 < q) (ℓ : ℕ)
    (S : Finset β) (P : ι → Prop) (m : ι → β) (x : ι → QAdic q) [DecidablePred P]
    [DecidableEq β] [∀ i v, Decidable (AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ (x i) =
      Submodule.Quotient.mk (v : ℤ))] :
    ∑ μ ∈ S, ∑ v ∈ range (q ^ ℓ), (univ.filter fun i => P i ∧ m i = μ ∧
      AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ (x i) =
        Submodule.Quotient.mk (v : ℤ)).card ≤ (univ.filter P).card := by
  simp only [card_filter]
  rw [sum_comm]
  simp only [sum_comm (s := range (q ^ ℓ))]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases hP : P i
  · rw [ite_eq_left hP]
    calc ∑ μ ∈ S, ∑ v ∈ range (q ^ ℓ), (if P i ∧ m i = μ ∧
          AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ (x i) =
            Submodule.Quotient.mk (v : ℤ) then 1 else 0)
        ≤ ∑ μ ∈ S, (if m i = μ then 1 else 0) := by
          refine sum_le_sum fun μ _ => ?_
          by_cases hm : m i = μ
          · rw [ite_eq_left hm]
            calc ∑ v ∈ range (q ^ ℓ), (if P i ∧ m i = μ ∧
                  AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ (x i) =
                    Submodule.Quotient.mk (v : ℤ) then 1 else 0)
                = ∑ v ∈ range (q ^ ℓ), (if levelRep q ℓ (x i) = v then 1 else 0) :=
                  sum_congr rfl fun v hv => by
                    have he := eval_eq_mk_iff_levelRep hq (mem_range.mp hv) (x i)
                    by_cases hl : levelRep q ℓ (x i) = v
                    · rw [ite_eq_left hl, ite_eq_left ⟨hP, hm, he.mpr hl⟩]
                    · rw [ite_eq_right hl, ite_eq_right fun h => hl (he.mp h.2.2)]
              _ ≤ 1 := by rw [sum_ite_eq]; split_ifs <;> simp
          · rw [ite_eq_right hm]
            exact le_of_eq (sum_eq_zero fun v _ => ite_eq_right fun h => hm h.2.1)
      _ ≤ 1 := by rw [sum_ite_eq]; split_ifs <;> simp
  · rw [ite_eq_right hP]
    exact le_of_eq (sum_eq_zero fun μ _ => sum_eq_zero fun v _ => ite_eq_right fun h => hP h.1)

namespace Table

variable (F : Table)

/-- Step (1c): a word of length `b + c` is the concatenation of its two parts. -/
theorem extendWord_append {b c : ℕ} (w₁ : Fin b → Fin F.p) (w₂ : Fin c → Fin F.p) :
    ∀ i < b + c, F.extendWord (Fin.append w₁ w₂) i =
      joinSeq b (F.extendWord w₁) (F.extendWord w₂) i := by
  intro i hi
  by_cases hib : i < b
  · have e1 : F.extendWord (Fin.append w₁ w₂) i = w₁ ⟨i, hib⟩ := by
      simp only [extendWord, dite_eq_left hi]
      rw [show (⟨i, hi⟩ : Fin (b + c)) = Fin.castAdd c ⟨i, hib⟩ from Fin.ext rfl,
        Fin.append_left]
    have e2 : joinSeq b (F.extendWord w₁) (F.extendWord w₂) i = w₁ ⟨i, hib⟩ := by
      simp [joinSeq, extendWord, hib]
    rw [e1, e2]
  · have hic : i - b < c := by omega
    have e1 : F.extendWord (Fin.append w₁ w₂) i = w₂ ⟨i - b, hic⟩ := by
      simp only [extendWord, dite_eq_left hi]
      rw [show (⟨i, hi⟩ : Fin (b + c)) = Fin.natAdd b ⟨i - b, hic⟩ from
        Fin.ext (by simp; omega), Fin.append_right]
    have e2 : joinSeq b (F.extendWord w₁) (F.extendWord w₂) i = w₂ ⟨i - b, hic⟩ := by
      simp [joinSeq, extendWord, hib, hic]
    rw [e1, e2]

/-- Step (1c): sums over the words of length `b + c` are double sums over the two parts. -/
theorem sum_words_split {M : Type*} [AddCommMonoid M] (b c : ℕ) (g : (ℕ → Fin F.p) → M)
    (hg : ∀ J J', (∀ i < b + c, J i = J' i) → g J = g J') :
    ∑ w : Fin (b + c) → Fin F.p, g (F.extendWord w) =
      ∑ w₁ : Fin b → Fin F.p, ∑ w₂ : Fin c → Fin F.p,
        g (joinSeq b (F.extendWord w₁) (F.extendWord w₂)) := by
  rw [← (Fin.appendEquiv b c).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun w₁ _ => sum_congr rfl fun w₂ _ => ?_
  exact hg _ _ (F.extendWord_append w₁ w₂)

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
