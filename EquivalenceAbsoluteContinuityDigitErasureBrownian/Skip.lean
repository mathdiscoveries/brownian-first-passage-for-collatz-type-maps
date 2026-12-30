/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ErasureConverse
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The grid martingale of Lemma 6

The letters are cut into blocks of `h` consecutive letters. A start `i` is counted while it is
marked (`b i`, a property of the letters before block `i`) and fewer than `m₀` marked starts
have been counted; a counted start is a hit when its block lies in a set `Av`.

* `Table.letterBlock`, `Table.skipCount`, `Table.skipHits`: the blocks, the capped count `g_i`
  and the number of hits `z_N`.
* `Table.integral_of_dep`, `Table.integral_mul_letterBlock`: integrals of functions of finitely
  many letters, and the independence of a block from the letters before it.
* `Table.letters_skip_le_exp`: for nonempty `Av`, the event that at least `m₀` marked starts occur before `N` while at most
  `π₀ m₀ / 2` hits occur has probability at most `exp(-c m₀)`, `c = π₀ (1/2 - e^{-1})`,
  `π₀ = |Av| / p^h`.
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Table

variable (F : Table)

/-- The block `i` of length `h` of the letters: `(J (h i), …, J (h i + h - 1))`. -/
def letterBlock {p : ℕ} (h i : ℕ) (J : ℕ → Fin p) : Fin h → Fin p := fun j => J (h * i + j)

open Classical in
/-- The capped count `g_i` of Lemma 6: `g_0 = 0` and `g_{i+1} = g_i + 1` exactly when the
start `i` is marked (`b i J`) and `g_i < m₀`. -/
noncomputable def skipCount {p : ℕ} (b : ℕ → (ℕ → Fin p) → Prop) (m₀ : ℕ) :
    ℕ → (ℕ → Fin p) → ℕ
  | 0, _ => 0
  | i + 1, J => skipCount b m₀ i J + if b i J ∧ skipCount b m₀ i J < m₀ then 1 else 0

open Classical in
/-- The number `z_N` of Lemma 6: the starts `i < N` that are marked, have `g_i < m₀`, and
whose block lies in `Av`. -/
noncomputable def skipHits {p : ℕ} (h : ℕ) (Av : Finset (Fin h → Fin p))
    (b : ℕ → (ℕ → Fin p) → Prop) (m₀ N : ℕ) (J : ℕ → Fin p) : ℕ :=
  ((range N).filter fun i => b i J ∧ skipCount b m₀ i J < m₀ ∧ letterBlock h i J ∈ Av).card

open Classical in
/-- The capped count is the number of marked starts, capped at `m₀`. -/
theorem skipCount_eq_min {p : ℕ} (b : ℕ → (ℕ → Fin p) → Prop) (m₀ i : ℕ) (J : ℕ → Fin p) :
    skipCount b m₀ i J = min m₀ ((range i).filter fun j => b j J).card := by
  induction i with
  | zero => simp [skipCount]
  | succ i ih =>
    rw [skipCount, ih, range_add_one, filter_insert]
    by_cases hbi : b i J
    · simp only [hbi, ↓reduceIte, true_and]
      rw [card_insert_of_notMem (by simp)]
      split_ifs <;> omega
    · simp only [hbi, ↓reduceIte, false_and, add_zero]

open Classical in
/-- One more start in `z`: the recursion behind the martingale step. -/
theorem skipHits_succ {p : ℕ} (h : ℕ) (Av : Finset (Fin h → Fin p))
    (b : ℕ → (ℕ → Fin p) → Prop) (m₀ i : ℕ) (J : ℕ → Fin p) :
    skipHits h Av b m₀ (i + 1) J = skipHits h Av b m₀ i J +
      if b i J ∧ skipCount b m₀ i J < m₀ ∧ letterBlock h i J ∈ Av then 1 else 0 := by
  unfold skipHits
  rw [range_add_one, filter_insert]
  split_ifs with hc
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- The capped count only reads the letters before block `i`. -/
theorem skipCount_congr {p : ℕ} (h : ℕ) (b : ℕ → (ℕ → Fin p) → Prop)
    (hb : ∀ i J J', (∀ x < h * i, J x = J' x) → (b i J ↔ b i J')) (m₀ : ℕ) :
    ∀ i (J J' : ℕ → Fin p), (∀ x < h * i, J x = J' x) →
      skipCount b m₀ i J = skipCount b m₀ i J' := by
  intro i
  induction i with
  | zero => intro J J' _; rfl
  | succ i ih =>
    intro J J' hJ
    have hJ' : ∀ x < h * i, J x = J' x := fun x hx =>
      hJ x (lt_of_lt_of_le hx (Nat.mul_le_mul_left h (Nat.le_succ i)))
    rw [skipCount, skipCount, ih J J' hJ', hb i J J' hJ']

/-- Membership in a set that only reads the first `n` letters is a measurable event. -/
theorem measurableSet_of_dep (n : ℕ) (E : Set (ℕ → Fin F.p))
    (hE : ∀ J J', (∀ x < n, J x = J' x) → (J ∈ E ↔ J' ∈ E)) : MeasurableSet E := by
  have : E = (fun (J : ℕ → Fin F.p) (i : Fin n) => J i) ⁻¹' {u | F.extendWord u ∈ E} := by
    ext J
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact hE J _ (fun x hx => (F.extendWord_restrict J x hx).symm)
  rw [this]
  exact F.measurable_restrict n (Set.toFinite _).measurableSet

/-- The cylinder of a word of length `n`: used to average functions of the first `n` letters. -/
theorem letters_restrict_preimage (n : ℕ) (u : Fin n → Fin F.p) :
    F.letters ((fun (J : ℕ → Fin F.p) (i : Fin n) => J i) ⁻¹' {u}) =
      ((F.p : ℝ≥0∞) ^ n)⁻¹ := by
  have : (fun (J : ℕ → Fin F.p) (i : Fin n) => J i) ⁻¹' {u} =
      Set.pi (Finset.range n : Set ℕ) fun i => {F.extendWord u i} := by
    ext J
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.coe_range,
      Set.mem_Iio]
    constructor
    · rintro rfl i hi; simp [extendWord, hi]
    · intro h; funext i; have := h i i.2; simpa [extendWord] using this
  rw [this]
  unfold letters
  rw [Measure.infinitePi_pi (μ := fun _ => uniformOn (Set.univ : Set (Fin F.p)))
    (s := Finset.range n) (t := fun i => {F.extendWord u i})
    (fun _ _ => MeasurableSet.of_discrete)]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
  rw [Finset.prod_const, Finset.card_range, ENNReal.inv_pow, one_div]

/-- A function of the first `n` letters as a finite sum over the cylinders. -/
theorem eq_sum_indicator_of_dep (n : ℕ) (G : (ℕ → Fin F.p) → ℝ)
    (hG : ∀ J J', (∀ x < n, J x = J' x) → G J = G J') (J : ℕ → Fin F.p) :
    G J = ∑ u : Fin n → Fin F.p,
      ((fun (J : ℕ → Fin F.p) (i : Fin n) => J i) ⁻¹' {u}).indicator
        (fun _ => G (F.extendWord u)) J := by
  rw [Finset.sum_eq_single (fun i : Fin n => J i)]
  · rw [Set.indicator_of_mem (by simp)]
    exact hG J _ (fun x hx => (F.extendWord_restrict J x hx).symm)
  · intro u _ hu
    rw [Set.indicator_of_notMem]
    exact fun h => hu (Set.mem_singleton_iff.mp h).symm
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Functions of finitely many letters are integrable; used for every step of the martingale. -/
theorem integrable_of_dep (n : ℕ) (G : (ℕ → Fin F.p) → ℝ)
    (hG : ∀ J J', (∀ x < n, J x = J' x) → G J = G J') : Integrable G F.letters := by
  have h := funext (F.eq_sum_indicator_of_dep n G hG)
  rw [h]
  exact integrable_finsetSum _ fun u _ => (integrable_const _).indicator
    (F.measurable_restrict n (measurableSet_singleton u))

/-- The expectation of a function of the first `n` letters is its average over the words of
length `n`. -/
theorem integral_of_dep (n : ℕ) (G : (ℕ → Fin F.p) → ℝ)
    (hG : ∀ J J', (∀ x < n, J x = J' x) → G J = G J') :
    ∫ J, G J ∂F.letters = ∑ u : Fin n → Fin F.p, G (F.extendWord u) * ((F.p : ℝ) ^ n)⁻¹ := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun J =>
    F.eq_sum_indicator_of_dep n G hG J), integral_finsetSum _ fun u _ =>
      (integrable_const _).indicator (F.measurable_restrict n (measurableSet_singleton u))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_indicator_const _ (F.measurable_restrict n (measurableSet_singleton u)),
    measureReal_def, F.letters_restrict_preimage n u, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, smul_eq_mul, mul_comm]

/-- The block `i` is independent of the letters before it and uniform: the step of Lemma 6
where the availability of a block is independent of `𝔊_i`. -/
theorem integral_mul_letterBlock (h i : ℕ) (X : (ℕ → Fin F.p) → ℝ)
    (hX : ∀ J J', (∀ x < h * i, J x = J' x) → X J = X J') (Y : (Fin h → Fin F.p) → ℝ) :
    ∫ J, X J * Y (letterBlock h i J) ∂F.letters =
      (∫ J, X J ∂F.letters) * ∑ w, Y w * ((F.p : ℝ) ^ h)⁻¹ := by
  have hdep : ∀ J J' : ℕ → Fin F.p, (∀ x < h * i + h, J x = J' x) →
      X J * Y (letterBlock h i J) = X J' * Y (letterBlock h i J') := by
    intro J J' hJ
    rw [hX J J' (fun x hx => hJ x (by omega))]
    congr 2
    funext j
    exact hJ _ (by have := j.2; omega)
  rw [F.integral_of_dep (h * i + h) _ hdep, F.integral_of_dep (h * i) X hX,
    ← (Fin.appendEquiv (α := Fin F.p) (h * i) h).sum_comp, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  have h1 : X (F.extendWord ((Fin.appendEquiv (h * i) h) (u, w))) = X (F.extendWord u) := by
    refine hX _ _ fun x hx => ?_
    simp only [extendWord, Fin.appendEquiv_apply, hx, show x < h * i + h by omega,
      ↓reduceDIte]
    exact Fin.append_left u w ⟨x, hx⟩
  have h2 : letterBlock h i (F.extendWord ((Fin.appendEquiv (h * i) h) (u, w))) = w := by
    funext j
    simp only [letterBlock, extendWord, Fin.appendEquiv_apply,
      show h * i + (j : ℕ) < h * i + h by omega, ↓reduceDIte]
    exact Fin.append_right u w j
  rw [h1, h2, pow_add, mul_inv]
  ring

/-- The weight `π₀ = |Av| / p^h`: the probability that a block lies in `Av`. -/
noncomputable def hitWeight {h : ℕ} (Av : Finset (Fin h → Fin F.p)) : ℝ :=
  (Av.card : ℝ) / (F.p : ℝ) ^ h

/-- The factor `1 - π₀ + π₀ e^{-1}`, the mean of `e^{-α_i}` in the martingale of Lemma 6 with
`s = 1`. -/
noncomputable def skipFactor {h : ℕ} (Av : Finset (Fin h → Fin F.p)) : ℝ :=
  1 - F.hitWeight Av + F.hitWeight Av * Real.exp (-1)

theorem hitWeight_pos {h : ℕ} {Av : Finset (Fin h → Fin F.p)} (hAv : Av.Nonempty) :
    0 < F.hitWeight Av := by
  unfold hitWeight
  have := F.p_pos_real
  have : (0 : ℝ) < Av.card := by exact_mod_cast hAv.card_pos
  positivity

theorem hitWeight_le_one {h : ℕ} (Av : Finset (Fin h → Fin F.p)) : F.hitWeight Av ≤ 1 := by
  unfold hitWeight
  have hp : (0 : ℝ) < (F.p : ℝ) ^ h := pow_pos F.p_pos_real h
  rw [div_le_one hp]
  have := Finset.card_le_univ Av
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
  exact_mod_cast this

theorem skipFactor_pos {h : ℕ} {Av : Finset (Fin h → Fin F.p)} (hAv : Av.Nonempty) :
    0 < F.skipFactor Av := by
  unfold skipFactor
  have := F.hitWeight_pos hAv
  have := F.hitWeight_le_one Av
  have := Real.exp_pos (-1)
  nlinarith

/-- The mean of `e^{-α_i}` over a uniform block is `skipFactor`. -/
theorem sum_block_factor {h : ℕ} (Av : Finset (Fin h → Fin F.p)) :
    ∑ w : Fin h → Fin F.p, (if w ∈ Av then Real.exp (-1) else 1) * ((F.p : ℝ) ^ h)⁻¹ =
      F.skipFactor Av := by
  classical
  have hp : (0 : ℝ) < (F.p : ℝ) ^ h := pow_pos F.p_pos_real h
  have hs : ∀ w : Fin h → Fin F.p, (if w ∈ Av then Real.exp (-1) else 1) =
      1 + (Real.exp (-1) - 1) * (if w ∈ Av then 1 else 0) := by
    intro w; split_ifs <;> ring
  rw [← Finset.sum_mul]
  simp_rw [hs]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [nsmul_eq_mul, Nat.cast_pow, mul_one]
  unfold skipFactor hitWeight
  field_simp
  ring_nf

open Classical in
/-- The martingale `M_i = e^{-z_i} (1 - π₀ + π₀ e^{-1})^{-g_i}` of Lemma 6 (with `s = 1`). -/
noncomputable def skipMart {h : ℕ} (Av : Finset (Fin h → Fin F.p))
    (b : ℕ → (ℕ → Fin F.p) → Prop) (m₀ i : ℕ) (J : ℕ → Fin F.p) : ℝ :=
  Real.exp (-(skipHits h Av b m₀ i J : ℝ)) / F.skipFactor Av ^ skipCount b m₀ i J

/-- `z_i` only reads the letters before block `i`. -/
theorem skipHits_congr {p : ℕ} (h : ℕ) (Av : Finset (Fin h → Fin p))
    (b : ℕ → (ℕ → Fin p) → Prop)
    (hb : ∀ i J J', (∀ x < h * i, J x = J' x) → (b i J ↔ b i J')) (m₀ i : ℕ)
    (J J' : ℕ → Fin p) (hJ : ∀ x < h * i, J x = J' x) :
    skipHits h Av b m₀ i J = skipHits h Av b m₀ i J' := by
  classical
  unfold skipHits
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  have hj' : h * (j + 1) ≤ h * i := Nat.mul_le_mul_left h (Finset.mem_range.mp hj)
  rw [Nat.mul_succ] at hj'
  have hagree : ∀ x < h * j, J x = J' x := fun x hx => hJ x (by omega)
  have hblock : letterBlock h j J = letterBlock h j J' := by
    funext k; exact hJ _ (by have := k.2; omega)
  rw [hb j J J' hagree, skipCount_congr h b hb m₀ j J J' hagree, hblock]

theorem skipMart_congr {h : ℕ} (Av : Finset (Fin h → Fin F.p)) (b : ℕ → (ℕ → Fin F.p) → Prop)
    (hb : ∀ i J J', (∀ x < h * i, J x = J' x) → (b i J ↔ b i J')) (m₀ i : ℕ)
    (J J' : ℕ → Fin F.p) (hJ : ∀ x < h * i, J x = J' x) :
    F.skipMart Av b m₀ i J = F.skipMart Av b m₀ i J' := by
  unfold skipMart
  rw [skipHits_congr h Av b hb m₀ i J J' hJ, skipCount_congr h b hb m₀ i J J' hJ]

open Classical in
/-- One step of the martingale: the factor at start `i` is `1` unless the start is counted,
and then `e^{-α_i} / (1 - π₀ + π₀ e^{-1})`. -/
theorem skipMart_succ {h : ℕ} (Av : Finset (Fin h → Fin F.p)) (hAv : Av.Nonempty)
    (b : ℕ → (ℕ → Fin F.p) → Prop) (m₀ i : ℕ) (J : ℕ → Fin F.p) :
    F.skipMart Av b m₀ (i + 1) J =
      F.skipMart Av b m₀ i J * (1 - if b i J ∧ skipCount b m₀ i J < m₀ then 1 else 0) +
      F.skipMart Av b m₀ i J * (if b i J ∧ skipCount b m₀ i J < m₀ then 1 else 0) /
        F.skipFactor Av * (if letterBlock h i J ∈ Av then Real.exp (-1) else 1) := by
  have hφ := (F.skipFactor_pos hAv).ne'
  unfold skipMart
  rw [skipCount, skipHits_succ]
  by_cases hc : b i J ∧ skipCount b m₀ i J < m₀
  · by_cases hav : letterBlock h i J ∈ Av
    · simp only [hc.1, hc.2, hav, true_and, ↓reduceIte]
      push_cast
      rw [pow_succ, neg_add, Real.exp_add]
      field_simp
      ring
    · simp only [hc.1, hc.2, hav, true_and, and_false, ↓reduceIte]
      rw [pow_succ]
      field_simp
      ring_nf
  · have hc'' : ¬ (b i J ∧ skipCount b m₀ i J < m₀ ∧ letterBlock h i J ∈ Av) := fun h =>
      hc ⟨h.1, h.2.1⟩
    simp only [hc, hc'', ↓reduceIte]
    simp

/-- The martingale has mean `1` at every grid time. -/
theorem integral_skipMart {h : ℕ} (Av : Finset (Fin h → Fin F.p)) (hAv : Av.Nonempty)
    (b : ℕ → (ℕ → Fin F.p) → Prop)
    (hb : ∀ i J J', (∀ x < h * i, J x = J' x) → (b i J ↔ b i J')) (m₀ : ℕ) :
    ∀ i, ∫ J, F.skipMart Av b m₀ i J ∂F.letters = 1 := by
  classical
  have hφ := (F.skipFactor_pos hAv).ne'
  intro i
  induction i with
  | zero =>
    simp [skipMart, skipHits, skipCount]
  | succ i ih =>
    set χ : (ℕ → Fin F.p) → ℝ := fun J => if b i J ∧ skipCount b m₀ i J < m₀ then 1 else 0
    have hχ : ∀ J J' : ℕ → Fin F.p, (∀ x < h * i, J x = J' x) → χ J = χ J' := by
      intro J J' hJ
      simp only [χ, hb i J J' hJ, skipCount_congr h b hb m₀ i J J' hJ]
    have hM := F.skipMart_congr Av b hb m₀ i
    have hX1 : ∀ J J' : ℕ → Fin F.p, (∀ x < h * i, J x = J' x) →
        F.skipMart Av b m₀ i J * (1 - χ J) = F.skipMart Av b m₀ i J' * (1 - χ J') :=
      fun J J' hJ => by rw [hM J J' hJ, hχ J J' hJ]
    have hX2 : ∀ J J' : ℕ → Fin F.p, (∀ x < h * i, J x = J' x) →
        F.skipMart Av b m₀ i J * χ J / F.skipFactor Av =
          F.skipMart Av b m₀ i J' * χ J' / F.skipFactor Av :=
      fun J J' hJ => by rw [hM J J' hJ, hχ J J' hJ]
    have hstep : (fun J => F.skipMart Av b m₀ (i + 1) J) = fun J =>
        F.skipMart Av b m₀ i J * (1 - χ J) + F.skipMart Av b m₀ i J * χ J / F.skipFactor Av *
          (fun w => if w ∈ Av then Real.exp (-1) else 1) (letterBlock h i J) :=
      funext fun J => F.skipMart_succ Av hAv b m₀ i J
    have hint1 := F.integrable_of_dep (h * i) _ hX1
    have hint2 := F.integrable_of_dep (h * i + h)
      (fun J => F.skipMart Av b m₀ i J * χ J / F.skipFactor Av *
        (fun w => if w ∈ Av then Real.exp (-1) else 1) (letterBlock h i J)) (by
        intro J J' hJ
        have hJ' : ∀ x < h * i, J x = J' x := fun x hx => hJ x (by omega)
        have hbl : letterBlock h i J = letterBlock h i J' := by
          funext k; exact hJ _ (by have := k.2; omega)
        simp only [hX2 J J' hJ', hbl])
    have hfac := F.integral_mul_letterBlock h i _ hX2
      (fun w => if w ∈ Av then Real.exp (-1) else 1)
    rw [hstep, integral_add hint1 hint2, hfac, F.sum_block_factor Av,
      ← integral_mul_const, ← integral_add hint1
        ((F.integrable_of_dep (h * i) _ hX2).mul_const _)]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun J => ?_)).trans ih
    field_simp
    ring

open Classical in
/-- **The grid martingale bound of Lemma 6.** Cut the letters into blocks of `h` letters, let
`Av` be a nonempty set of blocks, `π₀ = |Av| / p^h`, and let `b i` be a property of the letters
before block `i` (`hb`). For all `N` and `m₀`, the probability that at least `m₀` of the starts
`i < N` satisfy `b` while at most `π₀ m₀ / 2` of the first `m₀` of them are followed by a block
in `Av` is at most `exp(-π₀ (1/2 - e^{-1}) m₀)`. -/
theorem letters_skip_le_exp {h : ℕ} (Av : Finset (Fin h → Fin F.p)) (hAv : Av.Nonempty)
    (b : ℕ → (ℕ → Fin F.p) → Prop)
    (hb : ∀ i J J', (∀ x < h * i, J x = J' x) → (b i J ↔ b i J')) (N m₀ : ℕ) :
    F.letters.real {J | m₀ ≤ ((range N).filter fun i => b i J).card ∧
        (skipHits h Av b m₀ N J : ℝ) ≤ F.hitWeight Av * m₀ / 2} ≤
      Real.exp (-(F.hitWeight Av * (1 / 2 - Real.exp (-1))) * m₀) := by
  classical
  set π₀ := F.hitWeight Av
  set φ := F.skipFactor Av
  set c := π₀ * (1 / 2 - Real.exp (-1))
  have hφ := F.skipFactor_pos hAv
  set E := {J : ℕ → Fin F.p | m₀ ≤ ((range N).filter fun i => b i J).card ∧
    (skipHits h Av b m₀ N J : ℝ) ≤ π₀ * m₀ / 2}
  have hcount : ∀ J J' : ℕ → Fin F.p, (∀ x < h * N, J x = J' x) →
      ((range N).filter fun i => b i J).card = ((range N).filter fun i => b i J').card := by
    intro J J' hJ
    congr 1
    refine Finset.filter_congr fun j hj => hb j J J' fun x hx => hJ x ?_
    have := Nat.mul_le_mul_left h (Finset.mem_range.mp hj).le
    omega
  have hEdep : ∀ J J' : ℕ → Fin F.p, (∀ x < h * N, J x = J' x) → (J ∈ E ↔ J' ∈ E) := by
    intro J J' hJ
    simp only [E, Set.mem_ofPred_eq, hcount J J' hJ, skipHits_congr h Av b hb m₀ N J J' hJ]
  have hEm := F.measurableSet_of_dep (h * N) E hEdep
  have hM := F.skipMart_congr Av b hb m₀ N
  have hMpos : ∀ J, 0 ≤ F.skipMart Av b m₀ N J := fun J => by
    unfold skipMart; positivity
  -- pointwise: `1_E ≤ M_N / e^{c m₀}`
  have hpt : ∀ J, E.indicator (fun _ => (1 : ℝ)) J ≤
      F.skipMart Av b m₀ N J / Real.exp (c * m₀) := by
    intro J
    by_cases hJ : J ∈ E
    · rw [Set.indicator_of_mem hJ, le_div_iff₀ (Real.exp_pos _), one_mul]
      obtain ⟨h1, h2⟩ := hJ
      have hg : skipCount b m₀ N J = m₀ := by rw [skipCount_eq_min]; omega
      unfold skipMart
      rw [hg, le_div_iff₀ (pow_pos hφ _)]
      have hφle : φ ≤ Real.exp (-(π₀ * (1 - Real.exp (-1)))) := by
        have := Real.add_one_le_exp (-(π₀ * (1 - Real.exp (-1))))
        have : φ = -(π₀ * (1 - Real.exp (-1))) + 1 := by simp only [φ, skipFactor]; ring
        linarith
      have hpow : φ ^ m₀ ≤ Real.exp (-(π₀ * (1 - Real.exp (-1)))) ^ m₀ :=
        pow_le_pow_left₀ hφ.le hφle m₀
      rw [← Real.exp_nat_mul] at hpow
      calc Real.exp (c * m₀) * φ ^ m₀
          ≤ Real.exp (c * m₀) * Real.exp (m₀ * -(π₀ * (1 - Real.exp (-1)))) :=
            mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
        _ = Real.exp (-(π₀ * m₀ / 2)) := by rw [← Real.exp_add]; congr 1; simp only [c]; ring
        _ ≤ Real.exp (-(skipHits h Av b m₀ N J : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    · rw [Set.indicator_of_notMem hJ]
      exact div_nonneg (hMpos J) (Real.exp_pos _).le
  have hint : Integrable (fun J => F.skipMart Av b m₀ N J / Real.exp (c * m₀)) F.letters :=
    (F.integrable_of_dep (h * N) _ hM).div_const _
  calc F.letters.real E
      = ∫ J, E.indicator (fun _ => (1 : ℝ)) J ∂F.letters := by
        rw [integral_indicator_const _ hEm, smul_eq_mul, mul_one]
    _ ≤ ∫ J, F.skipMart Av b m₀ N J / Real.exp (c * m₀) ∂F.letters :=
        integral_mono ((integrable_const _).indicator hEm) hint hpt
    _ = Real.exp (-c * m₀) := by
        rw [integral_div, F.integral_skipMart Av hAv b hb m₀ N, one_div, ← Real.exp_neg,
          neg_mul]

/-- The constant `π₀ (1/2 - e^{-1})` of `letters_skip_le_exp` is positive. -/
theorem skip_const_pos {h : ℕ} {Av : Finset (Fin h → Fin F.p)} (hAv : Av.Nonempty) :
    0 < F.hitWeight Av * (1 / 2 - Real.exp (-1)) := by
  have h1 := F.hitWeight_pos hAv
  have h2 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  exact mul_pos h1 (by linarith)

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
