/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Swap
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Skip
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Lemma 6: the marked character bound

`Table.markedCharacterBound_of_manyGoodStarts`: if the conclusion of Lemma 5 holds for the word
length `k` (`Table.ManyGoodStarts F k`), then so does the conclusion of Lemma 6
(`Table.MarkedCharacterBound F k`), for an admissible table.

The proof follows the written one. For a character `ξ` with `q ∤ ξ` the set-up writes
`C ξ = c q^{ℓ-λ}` with `q ∤ c` and `ℓ - λ ≤ |C|` (`C = guardConst a b k`, `a = 0`, `b = 1`).
The swap-averaging bound `Table.norm_integral_marks_char_le` reduces the claim to
`E[cos(π ε)^Z]`; the grid martingale `Table.letters_skip_le_exp` shows that `Z` is large once
`m₀ ≍ log ℓ` good starts occur, and Lemma 5 supplies these starts outside probability
`O(ℓ^{-E})`.
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Finset

/-- The bound `ℓ - λ ≤ C₁` of the set-up for a character: a power `q^j` dividing `C ξ` with
`q ∤ ξ` has `j < |C|`. -/
theorem qpow_dvd_mul_lt_natAbs {q : ℕ} (hq : 2 ≤ q) {C ξ : ℤ} (hC : C ≠ 0)
    (hξ : ¬ (q : ℤ) ∣ ξ) {j : ℕ} (h : (q : ℤ) ^ j ∣ C * ξ) : j < C.natAbs := by
  have hξ0 : ξ ≠ 0 := by rintro rfl; exact hξ (dvd_zero _)
  have hq0 : q ≠ 0 := by omega
  have hCn : C.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hC
  have hξn : ξ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hξ0
  have hdvd : q ^ j ∣ C.natAbs * ξ.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h
    rwa [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] at this
  have hnd : ¬ q ∣ ξ.natAbs := fun hd => hξ (Int.natCast_dvd.mpr hd)
  rw [← Nat.factorization_le_iff_dvd hq0 hξn, Finsupp.le_def] at hnd
  push Not at hnd
  obtain ⟨π, hπ⟩ := hnd
  have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero j hq0) (mul_ne_zero hCn hξn)).mpr hdvd π
  rw [Nat.factorization_pow, Nat.factorization_mul hCn hξn] at h1
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply] at h1
  have h2 := Nat.factorization_lt π hCn
  have hv : 1 ≤ q.factorization π := by omega
  by_contra hj
  push Not at hj
  nlinarith

/-- The set-up for a character in Lemma 6: `C ξ = c q^{ℓ-λ}` with `q ∤ c` and
`ℓ - λ ≤ |C|`. -/
theorem exists_char_setup {q : ℕ} (hq : 2 ≤ q) {C ξ : ℤ} (hC : C ≠ 0)
    (hξ : ¬ (q : ℤ) ∣ ξ) {ℓ : ℕ} (hℓ : C.natAbs ≤ ℓ) :
    ∃ lam : ℕ, ∃ c : ℤ, lam ≤ ℓ ∧ ℓ ≤ lam + C.natAbs ∧ ¬ (q : ℤ) ∣ c ∧
      C * ξ = c * (q : ℤ) ^ (ℓ - lam) := by
  classical
  set v := Nat.findGreatest (fun j => (q : ℤ) ^ j ∣ C * ξ) C.natAbs with hvdef
  have hv : (q : ℤ) ^ v ∣ C * ξ :=
    Nat.findGreatest_spec (P := fun j => (q : ℤ) ^ j ∣ C * ξ) (Nat.zero_le _) (by simp)
  have hvle : v ≤ C.natAbs := Nat.findGreatest_le _
  have hv1 : ¬ (q : ℤ) ^ (v + 1) ∣ C * ξ := by
    intro h
    by_cases hb : v + 1 ≤ C.natAbs
    · exact Nat.findGreatest_is_greatest (P := fun j => (q : ℤ) ^ j ∣ C * ξ)
        (by omega) hb h
    · have := qpow_dvd_mul_lt_natAbs hq hC hξ h; omega
  obtain ⟨c, hc⟩ := hv
  refine ⟨ℓ - v, c, by omega, by omega, ?_, ?_⟩
  · rintro ⟨e, rfl⟩
    exact hv1 ⟨e, by rw [hc, pow_succ]; ring⟩
  · rw [show ℓ - (ℓ - v) = v by omega, hc]; ring

namespace Table

variable (F : Table)

/-- The marks `b_i` of the grid martingale in Lemma 6: the start `t = (2k+2) i` has `S_t < λ`
and `(S_t, t + 2k + 2)` is not a bad pair for `(ε, λ, c)`. -/
def gridGoodStart (k : ℕ) (ε : ℝ) (lam : ℕ) (c : ℤ) (i : ℕ) (J : ℕ → Fin F.p) : Prop :=
  F.expSum ((2 * k + 2) * i) J < lam ∧
    ¬ F.badPair ε lam c (F.expSum ((2 * k + 2) * i) J) ((2 * k + 2) * i + (2 * k + 2))

/-- The marks of the grid martingale read only the letters before their block, as
`letters_skip_le_exp` requires. -/
theorem gridGoodStart_congr (k : ℕ) (ε : ℝ) (lam : ℕ) (c : ℤ) :
    ∀ i J J', (∀ y < (2 * k + 2) * i, J y = J' y) →
      (F.gridGoodStart k ε lam c i J ↔ F.gridGoodStart k ε lam c i J') := by
  intro i J J' hJ
  simp only [gridGoodStart, F.expSum_congr hJ _ le_rfl]

open Classical in
/-- The good starts of Lemma 5 that end by time `n` are marked starts of the grid martingale
below `n / (2k+2)`. -/
theorem goodStartCount_le_card_gridGoodStart (k : ℕ) {ε τ : ℝ} (hτ : 0 < τ) {lam ℓ n : ℕ}
    (hlam : lam ≤ ℓ) (hn : τ * ℓ ≤ n) (c : ℤ) (J : ℕ → Fin F.p) :
    F.goodStartCount k ε τ lam c J ≤
      ((range (n / (2 * k + 2))).filter fun i => F.gridGoodStart k ε lam c i J).card := by
  unfold goodStartCount
  refine card_le_card fun j hj => ?_
  simp only [mem_filter, mem_range] at hj ⊢
  obtain ⟨-, h1, h2, h3⟩ := hj
  refine ⟨?_, h2, h3⟩
  have hl : τ * (lam : ℝ) ≤ τ * ℓ := mul_le_mul_of_nonneg_left (by exact_mod_cast hlam) hτ.le
  have : (2 * k + 2) * j + (2 * k + 2) ≤ n := by exact_mod_cast h1.trans (hl.trans hn)
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
  linarith

/-- The hits of the grid martingale are available good blocks, so they are counted in the
exponent `Z` of the swap-averaging bound. -/
theorem skipHits_le_availGoodCount (a b : Fin F.p) (k : ℕ) (ε : ℝ) (lam : ℕ) (c : ℤ)
    (m₀ n : ℕ) (J : ℕ → Fin F.p) :
    skipHits (2 * k + 2) {guardU a b k, guardW a b k} (F.gridGoodStart k ε lam c) m₀
      (n / (2 * k + 2)) J ≤ F.availGoodCount a b k ε lam c n J := by
  classical
  unfold skipHits availGoodCount
  refine card_le_card fun i hi => ?_
  simp only [mem_filter, mem_range, mem_insert, mem_singleton] at hi ⊢
  obtain ⟨hi, ⟨h1, h2⟩, -, h3⟩ := hi
  refine ⟨hi, ?_, h1, h2⟩
  rcases h3 with h3 | h3
  · exact Or.inl fun x => congrFun h3 x
  · exact Or.inr fun x => congrFun h3 x

/-- The count of Lemma 5 reads only finitely many letters, so its exceptional event is
measurable. -/
theorem measurableSet_goodStartCount_lt (k : ℕ) (ε τ : ℝ) (lam : ℕ) (c : ℤ) (r : ℝ) :
    MeasurableSet {J : ℕ → Fin F.p | (F.goodStartCount k ε τ lam c J : ℝ) < r} := by
  classical
  refine F.measurableSet_of_dep ((2 * k + 2) * (⌊τ * lam⌋₊ + 1)) _ fun J J' hJ => ?_
  have : F.goodStartCount k ε τ lam c J = F.goodStartCount k ε τ lam c J' := by
    unfold goodStartCount
    congr 1
    refine filter_congr fun j hj => ?_
    have : (2 * k + 2) * j ≤ (2 * k + 2) * (⌊τ * lam⌋₊ + 1) :=
      Nat.mul_le_mul_left _ (mem_range.mp hj).le
    rw [F.expSum_congr hJ _ this]
  simp only [Set.mem_ofPred_eq, this]

open Classical in
/-- The exceptional event of the martingale step reads only the letters before `h N`, so it is
measurable. -/
theorem measurableSet_skip_event {h : ℕ} (Av : Finset (Fin h → Fin F.p))
    (b : ℕ → (ℕ → Fin F.p) → Prop)
    (hb : ∀ i J J', (∀ x < h * i, J x = J' x) → (b i J ↔ b i J')) (N m₀ : ℕ) (r : ℝ) :
    MeasurableSet {J : ℕ → Fin F.p | m₀ ≤ ((range N).filter fun i => b i J).card ∧
      (skipHits h Av b m₀ N J : ℝ) ≤ r} := by
  refine F.measurableSet_of_dep (h * N) _ fun J J' hJ => ?_
  have hcount : ((range N).filter fun i => b i J).card =
      ((range N).filter fun i => b i J').card := by
    congr 1
    refine filter_congr fun j hj => hb j J J' fun y hy => hJ y ?_
    have := Nat.mul_le_mul_left h (mem_range.mp hj).le
    omega
  simp only [Set.mem_ofPred_eq, hcount, skipHits_congr h Av b hb m₀ N J J' hJ]

open Classical in
/-- **The probabilistic core of Lemma 6.** Outside the exceptional event of Lemma 5 there are
`m₀` good starts, and outside that of the martingale step at least `π₀ m₀ / 2` of them are
available, so `E[cos(π ε)^Z]` is bounded by the two exceptional probabilities plus
`exp(-L π₀ m₀ / 2)`, `L = -log cos(π ε)`. -/
theorem integral_cos_pow_availGoodCount_le (a b : Fin F.p) (k : ℕ) {ε τ : ℝ} (hτ : 0 < τ)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {lam ℓ n : ℕ} (hlam : lam ≤ ℓ) (hn : τ * ℓ ≤ n)
    (c : ℤ) (m₀ : ℕ) (K₀ : ℝ) (hm₀ : (m₀ : ℝ) ≤ K₀ * Real.log lam) :
    ∫ J, x ^ (F.availGoodCount a b k ε lam c n J) ∂F.letters ≤
      F.letters.real {J | (F.goodStartCount k ε τ lam c J : ℝ) < K₀ * Real.log lam} +
        Real.exp (-(F.hitWeight ({guardU a b k, guardW a b k} :
          Finset (Fin (2 * k + 2) → Fin F.p)) * (1 / 2 - Real.exp (-1))) * m₀) +
        Real.exp (-(-Real.log x) * (F.hitWeight ({guardU a b k, guardW a b k} :
          Finset (Fin (2 * k + 2) → Fin F.p)) * m₀ / 2)) := by
  set Av : Finset (Fin (2 * k + 2) → Fin F.p) := {guardU a b k, guardW a b k}
  have hAv : Av.Nonempty := insert_nonempty _ _
  set π₀ := F.hitWeight Av
  set L := -Real.log x
  have hL : 0 ≤ L := by simp only [L]; linarith [Real.log_nonpos hx0.le hx1]
  set N := n / (2 * k + 2)
  have hb := F.gridGoodStart_congr k ε lam c
  set E1 := {J : ℕ → Fin F.p | (F.goodStartCount k ε τ lam c J : ℝ) < K₀ * Real.log lam}
  set E2 := {J : ℕ → Fin F.p |
    m₀ ≤ ((range N).filter fun i => F.gridGoodStart k ε lam c i J).card ∧
      (skipHits (2 * k + 2) Av (F.gridGoodStart k ε lam c) m₀ N J : ℝ) ≤ π₀ * m₀ / 2}
  have hE1m : MeasurableSet E1 := F.measurableSet_goodStartCount_lt k ε τ lam c _
  have hE2m : MeasurableSet E2 := F.measurableSet_skip_event Av _ hb N m₀ _
  have hP2 : F.letters.real E2 ≤ Real.exp (-(π₀ * (1 / 2 - Real.exp (-1))) * m₀) :=
    F.letters_skip_le_exp Av hAv _ hb N m₀
  have hpt : ∀ J, x ^ (F.availGoodCount a b k ε lam c n J) ≤
      E1.indicator (fun _ => (1 : ℝ)) J + E2.indicator (fun _ => (1 : ℝ)) J +
        Real.exp (-L * (π₀ * m₀ / 2)) := by
    intro J
    have hxZ : x ^ (F.availGoodCount a b k ε lam c n J) ≤ 1 := pow_le_one₀ hx0.le hx1
    have hi1 : 0 ≤ E1.indicator (fun _ => (1 : ℝ)) J :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hi2 : 0 ≤ E2.indicator (fun _ => (1 : ℝ)) J :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hr := (Real.exp_pos (-L * (π₀ * m₀ / 2))).le
    by_cases h1 : J ∈ E1
    · rw [Set.indicator_of_mem h1]; linarith
    by_cases h2 : J ∈ E2
    · rw [Set.indicator_of_mem h2]; linarith
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, zero_add, zero_add]
    simp only [E1, E2, Set.mem_ofPred_eq, not_lt, not_and, not_le] at h1 h2
    have hg := F.goodStartCount_le_card_gridGoodStart k hτ hlam hn c J (ε := ε)
    have hcard : m₀ ≤ ((range N).filter fun i => F.gridGoodStart k ε lam c i J).card := by
      have h3 : (m₀ : ℝ) ≤ F.goodStartCount k ε τ lam c J := hm₀.trans h1
      have h4 : (m₀ : ℝ) ≤
          (((range N).filter fun i => F.gridGoodStart k ε lam c i J).card : ℝ) :=
        h3.trans (by exact_mod_cast hg)
      exact_mod_cast h4
    have hZ : π₀ * m₀ / 2 < F.availGoodCount a b k ε lam c n J :=
      (h2 hcard).trans_le (by exact_mod_cast F.skipHits_le_availGoodCount a b k ε lam c m₀ n J)
    have hxL : x = Real.exp (-L) := by simp only [L, neg_neg, Real.exp_log hx0]
    rw [hxL, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hZ.le hL
    linarith
  have hint : Integrable (fun J => E1.indicator (fun _ => (1 : ℝ)) J +
      E2.indicator (fun _ => (1 : ℝ)) J + Real.exp (-L * (π₀ * m₀ / 2))) F.letters :=
    (((integrable_const _).indicator hE1m).add ((integrable_const _).indicator hE2m)).add
      (integrable_const _)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun J => by positivity) hint
    (Filter.Eventually.of_forall hpt)).trans ?_
  have i1 : Integrable (fun J => E1.indicator (fun _ => (1 : ℝ)) J) F.letters :=
    (integrable_const _).indicator hE1m
  have i2 : Integrable (fun J => E2.indicator (fun _ => (1 : ℝ)) J) F.letters :=
    (integrable_const _).indicator hE2m
  have i12 : Integrable (fun J => E1.indicator (fun _ => (1 : ℝ)) J +
      E2.indicator (fun _ => (1 : ℝ)) J) F.letters := i1.add i2
  rw [integral_add i12 (integrable_const _), integral_add i1 i2,
    integral_indicator_const _ hE1m, integral_indicator_const _ hE2m, integral_const]
  simp only [smul_eq_mul, mul_one, probReal_univ, one_mul]
  linarith

/-- The constants of Lemma 6 turn `exp(-t)` into `ℓ^{-E}` once `t ≥ E log ℓ`. -/
theorem exp_neg_le_rpow_neg {ℓ E t : ℝ} (hℓ : 0 < ℓ) (h : E * Real.log ℓ ≤ t) :
    Real.exp (-t) ≤ ℓ ^ (-E) := by
  rw [Real.rpow_def_of_pos hℓ, Real.exp_le_exp]; linarith

/-- The choice of `K` and `ε` in the set-up of Lemma 6: `K = (2k+2) max(1, d*)` and
`ε = 1 / (4 p^K q^K)`, so that `2 ε p^K q^K < 1` and `0 < cos(π ε) < 1`. -/
theorem lemma6_eps (hF : F.Admissible) (K : ℕ) :
    let ε : ℝ := 1 / (4 * ((F.p : ℝ) ^ K * (F.q : ℝ) ^ K))
    0 < ε ∧ 2 * ε * (F.p : ℝ) ^ K * (F.q : ℝ) ^ K < 1 ∧
      0 < Real.cos (Real.pi * ε) ∧ Real.cos (Real.pi * ε) < 1 := by
  intro ε
  have hp2 := F.hp
  have hq2 := hF.two_le_q
  have hPK : (1 : ℝ) ≤ (F.p : ℝ) ^ K * (F.q : ℝ) ^ K :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ F.p)))
      (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ F.q)))
  have hε0 : 0 < ε := by positivity
  have hε4 : ε ≤ 1 / 4 := by
    simp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨hε0, ?_, Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by
    nlinarith [Real.pi_pos]⟩, ?_⟩
  · have : 2 * ε * (F.p : ℝ) ^ K * (F.q : ℝ) ^ K = 1 / 2 := by
      simp only [ε]; field_simp; ring
    rw [this]; norm_num
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith [Real.pi_pos])
      (by positivity : (0 : ℝ) < Real.pi * ε)
    rwa [Real.cos_zero] at this

/-- The choice `m₀ = ⌈C' log ℓ⌉` and `K₀ = 2C' + 2` of Lemma 6: with `λ ≥ ℓ/2` and `ℓ ≥ 4`
the `K₀ log λ` good starts of Lemma 5 are at least `m₀`. -/
theorem lemma6_m0_le {C' : ℝ} (hC' : 0 < C') {ℓ lam : ℕ} (h4 : 4 ≤ ℓ) (h2 : ℓ ≤ 2 * lam) :
    (⌈C' * Real.log ℓ⌉₊ : ℝ) ≤ (2 * C' + 2) * Real.log lam := by
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hlamR : (ℓ : ℝ) ≤ 2 * lam := by exact_mod_cast h2
  have hlogℓ : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ℓ))
  have hc1 : (⌈C' * Real.log ℓ⌉₊ : ℝ) < C' * Real.log ℓ + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hlog2 := Real.log_two_gt_d9
  have hl4 : 2 * Real.log 2 ≤ Real.log ℓ := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by positivity) (by norm_num; exact_mod_cast h4)
  have hll : Real.log ℓ - Real.log 2 ≤ Real.log lam := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  nlinarith

/-- **Lemma 6 from Lemma 5.** For an admissible table and a word length `k`, the conclusion of
Lemma 5 (`Table.ManyGoodStarts F k`) implies the conclusion of Lemma 6
(`Table.MarkedCharacterBound F k`): for every `E > 0` there are `τ_E ∈ (0, 1/μ)` and `C_E`
with `|E[f(M⁰_{n,k}) e(ξ B_n / q^ℓ)]| ≤ C_E ℓ^{-E}` for all `ℓ ≥ 1`, `n ≥ τ_E ℓ`, `q ∤ ξ` and
`|f| ≤ 1`. -/
theorem markedCharacterBound_of_manyGoodStarts (hF : F.Admissible) (k : ℕ)
    (h : F.ManyGoodStarts k) : F.MarkedCharacterBound k := by
  intro E hE
  have hp2 := F.hp
  have hq2 := hF.two_le_q
  -- the two letters and the constant `C`
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin F.p, a ≠ b :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have hC₀ := F.guardConst_ne_zero hF hab k
  -- `K`, `ε`, the saving `x = cos(π ε)` and `L = -log x`
  obtain ⟨hε0, hεK, hx0, hx1⟩ := F.lemma6_eps hF ((2 * k + 2) * max 1 F.dstar)
  generalize hεdef : (1 / (4 * ((F.p : ℝ) ^ ((2 * k + 2) * max 1 F.dstar) *
    (F.q : ℝ) ^ ((2 * k + 2) * max 1 F.dstar))) : ℝ) = ε at hε0 hεK hx0 hx1
  generalize hxdef : Real.cos (Real.pi * ε) = x at hx0 hx1
  have hL : 0 < -Real.log x := by linarith [Real.log_neg hx0 hx1]
  -- the martingale constants
  set Av : Finset (Fin (2 * k + 2) → Fin F.p) := {guardU a b k, guardW a b k} with hAvdef
  have hπ₀ := F.hitWeight_pos (insert_nonempty _ _ : Av.Nonempty)
  have hcs := F.skip_const_pos (insert_nonempty _ _ : Av.Nonempty)
  set π₀ := F.hitWeight Av with hπ₀def
  set cs := π₀ * (1 / 2 - Real.exp (-1)) with hcsdef
  have hlx : Real.log x ≠ 0 := (Real.log_neg hx0 hx1).ne
  set C' := E / cs + 2 * E / (π₀ * -Real.log x) with hC'def
  have hC'1 : E / cs ≤ C' := le_add_of_nonneg_right (by positivity)
  have hC'2 : 2 * E / (π₀ * -Real.log x) ≤ C' := le_add_of_nonneg_left (by positivity)
  have hC' : 0 < C' := by positivity
  obtain ⟨τ, hτ0, hτμ, lam₀, Cm, hmain⟩ :=
    h _ ε le_rfl hε0 hεK E (2 * C' + 2) hE (by positivity)
  refine ⟨τ, hτ0, hτμ, max (((max (2 * (F.guardConst a b k).natAbs) (max (2 * lam₀) 4) : ℕ) :
    ℝ) ^ E) (2 ^ E * max Cm 0 + 2), fun ℓ n hℓ hn ξ hξ f hf => ?_⟩
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  by_cases hsmall : ℓ < max (2 * (F.guardConst a b k).natAbs) (max (2 * lam₀) 4)
  · -- small `ℓ`: the trivial bound
    have h1 : ‖∫ J, f (F.marks k 0 n 1 J) * charAt F.q ℓ ξ (F.offset n J) ∂F.letters‖ ≤ 1 := by
      have := norm_integral_le_of_norm_le_const (μ := F.letters) (C := 1)
        (f := fun J => f (F.marks k 0 n 1 J) * charAt F.q ℓ ξ (F.offset n J))
        (Filter.Eventually.of_forall fun J => by
          rw [norm_mul, norm_charAt (by omega), mul_one]; exact hf _)
      simpa using this
    refine h1.trans ?_
    have h2 : (1 : ℝ) ≤ ((max (2 * (F.guardConst a b k).natAbs) (max (2 * lam₀) 4) : ℕ) :
        ℝ) ^ E * (ℓ : ℝ) ^ (-E) := by
      rw [Real.rpow_neg hℓpos.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hℓpos.le (by exact_mod_cast hsmall.le) hE.le
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  push Not at hsmall
  have h4 : 4 ≤ ℓ := by omega
  obtain ⟨lam, c, hlamℓ, hℓlam, hc, hCc⟩ :=
    exists_char_setup hq2 hC₀ hξ (show (F.guardConst a b k).natAbs ≤ ℓ by omega)
  have h2lam : ℓ ≤ 2 * lam := by omega
  have hlam₀ : lam₀ ≤ lam := by omega
  have hlampos : (0 : ℝ) < lam := by exact_mod_cast (show 0 < lam by omega)
  have hlogℓ : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast hℓ)
  have hm₀ := lemma6_m0_le hC' h4 h2lam
  -- the swap-averaging bound and the probabilistic core
  have hswap := F.norm_integral_marks_char_le hF k n ℓ lam ξ c hlamℓ hCc hε0 f hf
  rw [hxdef] at hswap
  have hcore := F.integral_cos_pow_availGoodCount_le a b k hτ0 hx0 hx1.le hlamℓ hn c
    ⌈C' * Real.log ℓ⌉₊ (2 * C' + 2) hm₀ (ε := ε)
  rw [← hAvdef] at hcore
  -- the three terms
  have hP1 : F.letters.real {J | (F.goodStartCount k ε τ lam c J : ℝ) <
      (2 * C' + 2) * Real.log lam} ≤ max Cm 0 * (2 ^ E * (ℓ : ℝ) ^ (-E)) := by
    refine (hmain lam hlam₀ c hc).trans (mul_le_mul (le_max_left _ _) ?_ (by positivity)
      (le_max_right _ _))
    have : ((ℓ : ℝ) / 2) ^ (-E) = 2 ^ E * (ℓ : ℝ) ^ (-E) := by
      rw [Real.div_rpow hℓpos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    rw [← this]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by have : (ℓ : ℝ) ≤ 2 * lam := by exact_mod_cast h2lam
          linarith) (by linarith)
  have hceil : C' * Real.log ℓ ≤ (⌈C' * Real.log ℓ⌉₊ : ℝ) := Nat.le_ceil _
  have hP2 : Real.exp (-cs * (⌈C' * Real.log ℓ⌉₊ : ℝ)) ≤ (ℓ : ℝ) ^ (-E) := by
    rw [neg_mul]
    refine exp_neg_le_rpow_neg hℓpos ?_
    have h1 : E / cs * Real.log ℓ ≤ C' * Real.log ℓ := mul_le_mul_of_nonneg_right hC'1 hlogℓ
    have h3 : E * Real.log ℓ = E / cs * Real.log ℓ * cs := by field_simp
    rw [h3]
    nlinarith
  have hP3 : Real.exp (-(-Real.log x) * (π₀ * (⌈C' * Real.log ℓ⌉₊ : ℝ) / 2)) ≤
      (ℓ : ℝ) ^ (-E) := by
    rw [neg_mul]
    refine exp_neg_le_rpow_neg hℓpos ?_
    have h1 : 2 * E / (π₀ * -Real.log x) * Real.log ℓ ≤ C' * Real.log ℓ :=
      mul_le_mul_of_nonneg_right hC'2 hlogℓ
    have h3 : E * Real.log ℓ =
        2 * E / (π₀ * -Real.log x) * Real.log ℓ * (π₀ * -Real.log x / 2) := by
      field_simp
    rw [h3]
    have : 0 < π₀ * -Real.log x / 2 := by positivity
    nlinarith
  have hr : 0 ≤ (ℓ : ℝ) ^ (-E) := by positivity
  calc _ ≤ _ := hswap
    _ ≤ _ := hcore
    _ ≤ max Cm 0 * (2 ^ E * (ℓ : ℝ) ^ (-E)) + (ℓ : ℝ) ^ (-E) + (ℓ : ℝ) ^ (-E) :=
        add_le_add (add_le_add hP1 hP2) hP3
    _ = (2 ^ E * max Cm 0 + 2) * (ℓ : ℝ) ^ (-E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hr

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
