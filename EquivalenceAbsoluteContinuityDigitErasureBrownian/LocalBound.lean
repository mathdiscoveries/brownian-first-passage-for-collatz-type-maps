/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ErasureConverse
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Binomial point masses and the local bound for `S_n` (Lemma 2(b), (c))

* `centralBinom_sq_mul_le`, `choose_sq_mul_le`, `choose_le_two_pow_div_sqrt`: every binomial
  point mass `C(m, j) / 2^m` is at most `1 / sqrt (m + 1)` (Lemma 2(b), first part).
* `card_abCount_small`: for `p ≥ 2` and distinct letters `a ≠ b`, fewer than `n / p` letters in `{a, b}` happen for at most `p^n r^n`
  words of length `n`, with `0 ≤ r < 1`.
* `Table.card_wordSum_eq_large`: for `a ≠ b` with `d_a ≠ d_b` and `n ≥ 1`, at most `sqrt(p) p^n / sqrt n` words of length `n` with at least `n / p` letters in `{a, b}` have a given exponent sum; `Table.card_wordSum_eq_le`: for an admissible table and `n ≥ 1`, at most `C p^n / sqrt n` words of length `n` have a given exponent sum.
* `Table.letters_real_expSum_eq`, `Table.letters_expSum_eq_le`: Lemma 2(c), for an admissible table and `n ≥ 1`,
  `sup_s P(S_n = s) ≤ C n^{-1/2}`.
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

/-- `C(2n, n)² (2n + 1) ≤ 16^n`. -/
theorem centralBinom_sq_mul_le (n : ℕ) :
    n.centralBinom ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have key : ((n + 1) * (n + 1).centralBinom) ^ 2 * (2 * (n + 1) + 1) ≤
        (n + 1) ^ 2 * 16 ^ (n + 1) := by
      rw [h]
      have h2 : (2 * n + 1) * (2 * (n + 1) + 1) ≤ (2 * n + 2) ^ 2 := by ring_nf; omega
      calc (2 * (2 * n + 1) * n.centralBinom) ^ 2 * (2 * (n + 1) + 1)
          = 4 * (2 * n + 1) * (n.centralBinom ^ 2 * (2 * n + 1)) * (2 * (n + 1) + 1) := by ring
        _ ≤ 4 * (2 * n + 1) * 16 ^ n * (2 * (n + 1) + 1) := by gcongr
        _ = 4 * 16 ^ n * ((2 * n + 1) * (2 * (n + 1) + 1)) := by ring
        _ ≤ 4 * 16 ^ n * (2 * n + 2) ^ 2 := by gcongr
        _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by ring
    have hpos : 0 < (n + 1) ^ 2 := by positivity
    have : (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (2 * (n + 1) + 1)) ≤
        (n + 1) ^ 2 * 16 ^ (n + 1) := by
      calc (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (2 * (n + 1) + 1))
          = ((n + 1) * (n + 1).centralBinom) ^ 2 * (2 * (n + 1) + 1) := by ring
        _ ≤ _ := key
    exact Nat.le_of_mul_le_mul_left this hpos

/-- Every binomial coefficient satisfies `C(m, j)² (m + 1) ≤ 4^m`. -/
theorem choose_sq_mul_le (m j : ℕ) : m.choose j ^ 2 * (m + 1) ≤ 4 ^ m := by
  have hle : m.choose j ≤ m.choose (m / 2) := Nat.choose_le_middle j m
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 2)) ?_
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · have : 2 * k / 2 = k := by omega
    rw [this, ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
    simpa using centralBinom_sq_mul_le k
  · have : (2 * k + 1) / 2 = k := by omega
    rw [this]
    have hc : (k + 1).centralBinom = 2 * (2 * k + 1).choose k := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
        Nat.choose_succ_succ, Nat.choose_symm_half]
      ring
    have h := centralBinom_sq_mul_le (k + 1)
    rw [hc] at h
    have h16 : 16 ^ (k + 1) = 4 * 4 ^ (2 * k + 1) := by
      rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul]; ring
    rw [h16] at h
    have : 4 * ((2 * k + 1).choose k ^ 2 * (2 * k + 1 + 1)) ≤ 4 * 4 ^ (2 * k + 1) := by
      calc 4 * ((2 * k + 1).choose k ^ 2 * (2 * k + 1 + 1))
          ≤ 4 * ((2 * k + 1).choose k ^ 2 * (2 * (k + 1) + 1)) := by gcongr; omega
        _ = (2 * (2 * k + 1).choose k) ^ 2 * (2 * (k + 1) + 1) := by ring
        _ ≤ _ := h
    omega

/-- Lemma 2(b): `C(m, j) ≤ 2^m / sqrt (m + 1)`. -/
theorem choose_le_two_pow_div_sqrt (m j : ℕ) :
    (m.choose j : ℝ) ≤ 2 ^ m / Real.sqrt (m + 1) := by
  have h := choose_sq_mul_le m j
  have h' : ((m.choose j : ℝ)) ^ 2 * (m + 1) ≤ (2 ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num; exact_mod_cast h
  have hs : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hs]
  have h1 : ((m.choose j : ℝ) * Real.sqrt (m + 1)) ^ 2 ≤ (2 ^ m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; exact h'
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1

/-- The number of letters of the word `w` that lie in `{a, b}`. -/
def abCount {p n : ℕ} (a b : Fin p) (w : Fin n → Fin p) : ℕ :=
  (univ.filter fun i => w i = a ∨ w i = b).card

/-- A Chernoff bound for the letters in `{a, b}`: fewer than `n / p` of the `n` letters lie in
`{a, b}` for at most `p^n r^n` words, with `r < 1`. -/
theorem card_abCount_small {p : ℕ} (hp : 2 ≤ p) {a b : Fin p} (hab : a ≠ b) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ n : ℕ,
      ((univ.filter fun w : Fin n → Fin p => p * abCount a b w < n).card : ℝ) ≤
        (p : ℝ) ^ n * r ^ n := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set x : ℝ := 1 - 1 / p with hx
  have hx0 : 0 < x := by
    rw [hx, sub_pos, div_lt_one hp0]; linarith
  have hx1 : x ≤ 1 := by
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    rw [hx]; linarith
  set y : ℝ := x ^ p with hy
  have hy0 : 0 ≤ y := by positivity
  have hy2 : y < 1 / 2 := by
    have h1 : y ≤ Real.exp (-1) := by
      rw [hy, hx]; exact Real.one_sub_div_pow_le_exp_neg (by linarith)
    have h2 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
    linarith
  refine ⟨(2 * y + p - 2) / (p * x), by
    apply div_nonneg _ (by positivity); linarith, ?_, ?_⟩
  · rw [div_lt_one (by positivity), hx]
    field_simp
    linarith
  intro n
  classical
  set h : Fin p → ℝ := fun c => if c = a ∨ c = b then y else 1 with hh
  have hprod : ∀ w : Fin n → Fin p, ∏ i, h (w i) = y ^ abCount a b w := by
    intro w
    simp only [hh, abCount]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hsum : ∑ c, h c = 2 * y + p - 2 := by
    have : ∀ c, h c = 1 + (if c = a ∨ c = b then y - 1 else 0) := by
      intro c; simp only [hh]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun c _ => this c, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    have hc : (univ.filter fun c : Fin p => c = a ∨ c = b) = {a, b} := by
      ext c; simp
    rw [hc, Finset.card_pair hab]
    simp only [nsmul_eq_mul, mul_one]
    ring
  have htot : ∑ w : Fin n → Fin p, y ^ abCount a b w = (2 * y + p - 2) ^ n := by
    rw [← hsum, Finset.sum_congr rfl fun w _ => (hprod w).symm, ← Fintype.prod_sum,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbad : ∀ w ∈ univ.filter fun w : Fin n → Fin p => p * abCount a b w < n,
      x ^ n ≤ y ^ abCount a b w := by
    intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    rw [hy, ← pow_mul]
    exact pow_le_pow_of_le_one hx0.le hx1 (by omega)
  have hmain : ((univ.filter fun w : Fin n → Fin p => p * abCount a b w < n).card : ℝ) * x ^ n
      ≤ (2 * y + p - 2) ^ n := by
    rw [← htot, ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum hbad).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)
  rw [← mul_pow, mul_div_assoc', mul_div_mul_left _ _ hp0.ne', div_pow,
    le_div_iff₀ (by positivity)]
  exact hmain

namespace Table

variable (F : Table)

/-- The exponent sum `Σ_i d_{w_i}` of a word `w` of length `n`. -/
def wordSum {n : ℕ} (w : Fin n → Fin F.p) : ℕ := ∑ i, F.d (w i)

/-- The word `w` with every letter `b` replaced by `a`. -/
def collapse {p n : ℕ} (a b : Fin p) (w : Fin n → Fin p) : Fin n → Fin p :=
  fun i => if w i = b then a else w i

/-- Exponent sums along a fibre of `collapse`: `S(w) = S(u) + #{i : w_i = b} (d_b − d_a)`. -/
theorem wordSum_eq_collapse {n : ℕ} (a b : Fin F.p) (w : Fin n → Fin F.p) :
    (F.wordSum w : ℤ) = F.wordSum (collapse a b w) +
      ((univ.filter fun i => w i = b).card : ℤ) * ((F.d b : ℤ) - F.d a) := by
  classical
  unfold wordSum collapse
  push_cast
  have : ∀ i, (F.d (w i) : ℤ) = F.d (if w i = b then a else w i) +
      (if w i = b then ((F.d b : ℤ) - F.d a) else 0) := by
    intro i; split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- Lemma 2(c) on the words with many letters in `{a, b}`: given which sites carry `a` or `b`
and all other letters, the sum `S` fixes the number of `b`s, so a binomial point mass bounds the
count. -/
theorem card_wordSum_eq_large {a b : Fin F.p} (hab : a ≠ b) (hd : F.d a ≠ F.d b) {n : ℕ}
    (hn : 1 ≤ n) (s : ℕ) :
    ((univ.filter fun w : Fin n → Fin F.p =>
        F.wordSum w = s ∧ n ≤ F.p * abCount a b w).card : ℝ) ≤
      Real.sqrt F.p / Real.sqrt n * (F.p : ℝ) ^ n := by
  classical
  set G := univ.filter fun w : Fin n → Fin F.p => F.wordSum w = s ∧ n ≤ F.p * abCount a b w
  have hn0 : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  -- per fibre
  have hfib : ∀ u ∈ G.image (collapse a b),
      ((G.filter fun w => collapse a b w = u).card : ℝ) ≤
        Real.sqrt F.p / Real.sqrt n *
          ((univ.filter fun w : Fin n → Fin F.p => collapse a b w = u).card : ℝ) := by
    intro u hu
    obtain ⟨w₀, hw₀G, hw₀⟩ := Finset.mem_image.mp hu
    have hw₀G' := (Finset.mem_filter.mp hw₀G).2
    set A := univ.filter fun i => u i = a with hA
    have hub : ∀ i, u i ≠ b := by
      intro i; rw [← hw₀]; unfold collapse; split_ifs with h
      · exact hab
      · exact h
    have hab_iff : ∀ w : Fin n → Fin F.p, collapse a b w = u → abCount a b w = A.card := by
      intro w hw
      unfold abCount; rw [hA]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hw, collapse]
      by_cases h : w i = b <;> simp [h]
    -- lower bound for the whole fibre
    have hlow : (2 : ℝ) ^ A.card ≤
        ((univ.filter fun w : Fin n → Fin F.p => collapse a b w = u).card : ℝ) := by
      have : A.powerset.card ≤ (univ.filter fun w : Fin n → Fin F.p => collapse a b w = u).card
          := by
        refine Finset.card_le_card_of_injOn (fun B i => if i ∈ B then b else u i) ?_ ?_
        · intro B hB
          rw [Finset.mem_coe, Finset.mem_powerset] at hB
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          funext i; unfold collapse
          by_cases hi : i ∈ B
          · have := hB hi
            simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at this
            simp [hi, this]
          · simp [hi, hub i]
        · intro B _ B' _ h
          ext i
          have := congrFun h i
          simp only at this
          constructor
          · intro hi; by_contra hi'; simp only [hi, hi', ↓reduceIte] at this; exact hub i this.symm
          · intro hi'; by_contra hi; simp only [hi, hi', ↓reduceIte] at this; exact hub i this
      rw [Finset.card_powerset] at this
      exact_mod_cast this
    -- the fibre inside `G` injects into the subsets of `A` of one size
    set j := (univ.filter fun i => w₀ i = b).card
    have hup : ((G.filter fun w => collapse a b w = u).card) ≤ A.card.choose j := by
      rw [← Finset.card_powersetCard]
      refine Finset.card_le_card_of_injOn (fun w => univ.filter fun i => w i = b) ?_ ?_
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hw
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and, ← hw.2, collapse, hi,
            ↓reduceIte]
        · have e1 := F.wordSum_eq_collapse a b w
          have e2 := F.wordSum_eq_collapse a b w₀
          rw [hw.2, hw.1.2.1] at e1
          rw [hw₀, hw₀G'.1] at e2
          have hd' : ((F.d b : ℤ) - F.d a) ≠ 0 := by
            intro h; apply hd; omega
          have h3 : ((univ.filter fun i => w i = b).card : ℤ) * ((F.d b : ℤ) - F.d a) =
              (j : ℤ) * ((F.d b : ℤ) - F.d a) := by linarith
          show (univ.filter fun i => w i = b).card = j
          exact_mod_cast mul_right_cancel₀ hd' h3
      · intro w hw w' hw' h
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hw hw'
        funext i
        have hi := congrArg (fun B => i ∈ B) h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at hi
        by_cases hb : w i = b
        · rw [hb, hi.mp hb]
        · have hb' : w' i ≠ b := fun h' => hb (hi.mpr h')
          have h1 := congrFun hw.2 i
          have h2 := congrFun hw'.2 i
          rw [← h2] at h1
          simpa [collapse, hb, hb'] using h1
    -- assemble
    have hlarge : n ≤ F.p * A.card := by
      rw [← hab_iff w₀ hw₀]; exact hw₀G'.2
    have hsq : Real.sqrt n ≤ Real.sqrt F.p * Real.sqrt (A.card + 1) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have : (n : ℝ) ≤ F.p * A.card := by exact_mod_cast hlarge
      nlinarith [F.p_pos_real]
    have hs1 : 0 < Real.sqrt (A.card + 1) := Real.sqrt_pos.mpr (by positivity)
    calc ((G.filter fun w => collapse a b w = u).card : ℝ)
        ≤ (A.card.choose j : ℝ) := by exact_mod_cast hup
      _ ≤ 2 ^ A.card / Real.sqrt (A.card + 1) := choose_le_two_pow_div_sqrt _ _
      _ ≤ Real.sqrt F.p / Real.sqrt n * 2 ^ A.card := by
        have hinv : 1 / Real.sqrt (A.card + 1) ≤ Real.sqrt F.p / Real.sqrt n := by
          rw [div_le_div_iff₀ hs1 hn0]; linarith
        calc (2 : ℝ) ^ A.card / Real.sqrt (A.card + 1)
            = 2 ^ A.card * (1 / Real.sqrt (A.card + 1)) := by ring
          _ ≤ 2 ^ A.card * (Real.sqrt F.p / Real.sqrt n) := by gcongr
          _ = _ := by ring
      _ ≤ _ := by gcongr
  calc (G.card : ℝ) = ∑ u ∈ G.image (collapse a b),
        ((G.filter fun w => collapse a b w = u).card : ℝ) := by
        rw [Finset.card_eq_sum_card_image (collapse a b) G]; push_cast; rfl
    _ ≤ ∑ u ∈ G.image (collapse a b), Real.sqrt F.p / Real.sqrt n *
          ((univ.filter fun w : Fin n → Fin F.p => collapse a b w = u).card : ℝ) :=
        Finset.sum_le_sum hfib
    _ ≤ ∑ u ∈ univ.image (collapse a b), Real.sqrt F.p / Real.sqrt n *
          ((univ.filter fun w : Fin n → Fin F.p => collapse a b w = u).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_image (Finset.subset_univ _)) (fun _ _ _ => by positivity)
    _ = Real.sqrt F.p / Real.sqrt n * (F.p : ℝ) ^ n := by
        rw [← Finset.mul_sum]
        congr 1
        have := Finset.card_eq_sum_card_image (collapse a b) (univ : Finset (Fin n → Fin F.p))
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
        exact_mod_cast this.symm

/-- A geometric sequence decays faster than `n^{-1/2}`. -/
theorem exists_pow_le_div_sqrt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → r ^ n ≤ K / Real.sqrt n := by
  set r' : ℝ := (r + 1) / 2
  have hr'0 : 0 < r' := by positivity
  have hr'1 : r' < 1 := by simp only [r']; linarith
  set t : ℝ := 1 / r' - 1
  have ht : 0 < t := by simp only [t]; rw [sub_pos, lt_div_iff₀ hr'0]; linarith
  refine ⟨1 / t, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hb : 1 + n * t ≤ (1 + t) ^ n := one_add_mul_le_pow (by linarith) n
  have h1t : 1 + t = 1 / r' := by simp only [t]; ring
  rw [h1t, div_pow, one_pow] at hb
  have hrn : r' ^ n ≤ 1 / (n * t) := by
    have hp : 0 < r' ^ n := by positivity
    have h4 : (n : ℝ) * t ≤ 1 / r' ^ n := by linarith
    rw [le_div_iff₀ hp] at h4
    rw [le_div_iff₀ (by positivity)]; linarith
  calc r ^ n ≤ r' ^ n := pow_le_pow_left₀ hr0 (by simp only [r']; linarith) n
    _ ≤ 1 / (n * t) := hrn
    _ ≤ 1 / t / Real.sqrt n := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

/-- Lemma 2(c) in counting form: at most `C p^n / sqrt n` words of length `n` have a given
exponent sum. -/
theorem card_wordSum_eq_le (hF : F.Admissible) :
    ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, 1 ≤ n →
      ((univ.filter fun w : Fin n → Fin F.p => F.wordSum w = s).card : ℝ) ≤
        C * (F.p : ℝ) ^ n / Real.sqrt n := by
  classical
  obtain ⟨a, b, hd⟩ := hF.nonconst
  have hab : a ≠ b := fun h => hd (h ▸ rfl)
  obtain ⟨r, hr0, hr1, hr⟩ := card_abCount_small F.hp hab
  obtain ⟨K, hK, hKr⟩ := exists_pow_le_div_sqrt hr0 hr1
  refine ⟨Real.sqrt F.p + K, by positivity, fun n s hn => ?_⟩
  have hsub : (univ.filter fun w : Fin n → Fin F.p => F.wordSum w = s) ⊆
      (univ.filter fun w : Fin n → Fin F.p => F.wordSum w = s ∧ n ≤ F.p * abCount a b w) ∪
        (univ.filter fun w : Fin n → Fin F.p => F.p * abCount a b w < n) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : n ≤ F.p * abCount a b w
    · exact Or.inl ⟨Finset.mem_univ _, hw.2, h⟩
    · exact Or.inr ⟨Finset.mem_univ _, by omega⟩
  have h1 := F.card_wordSum_eq_large hab hd hn s
  have h2 := hr n
  have hpn : (0 : ℝ) ≤ (F.p : ℝ) ^ n := by positivity
  have h3 : (F.p : ℝ) ^ n * r ^ n ≤ (F.p : ℝ) ^ n * (K / Real.sqrt n) :=
    mul_le_mul_of_nonneg_left (hKr n hn) hpn
  calc ((univ.filter fun w : Fin n → Fin F.p => F.wordSum w = s).card : ℝ)
      ≤ (((univ.filter fun w : Fin n → Fin F.p =>
          F.wordSum w = s ∧ n ≤ F.p * abCount a b w) ∪
        (univ.filter fun w : Fin n → Fin F.p => F.p * abCount a b w < n)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((univ.filter fun w : Fin n → Fin F.p =>
          F.wordSum w = s ∧ n ≤ F.p * abCount a b w).card : ℝ) +
        ((univ.filter fun w : Fin n → Fin F.p => F.p * abCount a b w < n).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ Real.sqrt F.p / Real.sqrt n * (F.p : ℝ) ^ n + (F.p : ℝ) ^ n * (K / Real.sqrt n) := by
        linarith
    _ = (Real.sqrt F.p + K) * (F.p : ℝ) ^ n / Real.sqrt n := by ring

/-- The law of the first `n` letters is uniform: `P(S_n = s)` is the number of words of length
`n` with exponent sum `s`, divided by `p^n`. -/
theorem letters_real_expSum_eq (n s : ℕ) :
    F.letters.real {J | F.expSum n J = s} =
      ((univ.filter fun w : Fin n → Fin F.p => F.wordSum w = s).card : ℝ) / (F.p : ℝ) ^ n := by
  classical
  set W := univ.filter fun w : Fin n → Fin F.p => F.wordSum w = s
  have hset : {J : ℕ → Fin F.p | F.expSum n J = s} =
      ⋃ w ∈ W, (fun (J : ℕ → Fin F.p) (i : Fin n) => J i) ⁻¹' {w} := by
    ext J
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
      exists_prop, W, Finset.mem_filter, Finset.mem_univ, true_and, exists_eq_right']
    unfold expSum wordSum
    rw [Fin.sum_univ_eq_sum_range (fun i => F.d (J i)) n]
  have hcyl : ∀ w : Fin n → Fin F.p,
      F.letters ((fun (J : ℕ → Fin F.p) (i : Fin n) => J i) ⁻¹' {w}) = ((F.p : ℝ≥0∞) ^ n)⁻¹ := by
    intro w
    have : (fun (J : ℕ → Fin F.p) (i : Fin n) => J i) ⁻¹' {w} =
        Set.pi (Finset.range n : Set ℕ) fun i => {F.extendWord w i} := by
      ext J
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.coe_range,
        Set.mem_Iio]
      constructor
      · rintro rfl i hi; simp [extendWord, hi]
      · intro h; funext i; have := h i i.2; simpa [extendWord] using this
    rw [this]
    unfold letters
    rw [Measure.infinitePi_pi (μ := fun _ => uniformOn (Set.univ : Set (Fin F.p)))
      (s := Finset.range n) (t := fun i => {F.extendWord w i})
      (fun _ _ => MeasurableSet.of_discrete)]
    simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
    rw [Finset.prod_const, Finset.card_range, ENNReal.inv_pow, one_div]
  rw [measureReal_def, hset, measure_biUnion_finset]
  · rw [Finset.sum_congr rfl fun w _ => hcyl w, Finset.sum_const, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, div_eq_mul_inv]
  · intro w _ w' _ hww'
    exact Set.disjoint_left.mpr fun J h h' => hww' (h.symm.trans h')
  · exact fun w _ => F.measurable_restrict n (measurableSet_singleton w)

/-- Lemma 2(c): `sup_s P(S_n = s) ≤ C n^{-1/2}` for `n ≥ 1`. -/
theorem letters_expSum_eq_le (hF : F.Admissible) :
    ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, 1 ≤ n →
      F.letters.real {J | F.expSum n J = s} ≤ C / Real.sqrt n := by
  obtain ⟨C, hC, h⟩ := F.card_wordSum_eq_le hF
  refine ⟨C, hC, fun n s hn => ?_⟩
  rw [F.letters_real_expSum_eq, div_le_iff₀ (by have := F.p_pos_real; positivity)]
  calc _ ≤ C * (F.p : ℝ) ^ n / Real.sqrt n := h n s hn
    _ = C / Real.sqrt n * (F.p : ℝ) ^ n := by ring

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
