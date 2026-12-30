/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.OneDigit
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Cells
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Guarded

/-!
# Steps 2 and 3 of Lemma 7: from one digit to the uniform erasure

Step 2 of Lemma 7 telescopes the marked total variation over the levels `m + 1, …, L` of the
refresh, and Step 3 removes the revealed prefix of the marks `M_{n,k,m}`. Both are done on the
finite cell sums of `Cells.lean`.

* `digitWeight`, `digitDisc`: the one-digit discrepancy
  `Σ_{v < q^j} |Σ_i (1{x_i ≡ v mod q^j} − (1/q) 1{x_i ≡ v mod q^{j-1}})|` of finitely many points
  of `ℤ_q`.
* `cellMass`: the cell masses of the two laws as finite sums over the words;
  `sum_abs_cellMass_sub` turns one step `E_{j-1} → E_j` into a one-digit discrepancy, and
  `Table.oneDigitTV_eq_sum_digitDisc` identifies `Table.oneDigitTV` with such a sum.
* `digitDisc_affine`: for `q > 0`, `s₀ < j`, and a unit `c` (used with `c = p^{-a}`), the map `Φ(u) = b₀ + q^{s₀} c u` carries the discrepancy at level `j - s₀` to level `j`; `sum_digitDisc_le_of_factor` is data processing for the marks.
* `Table.marks_eq_of_prefix_suffix`: `M_{n,k,m}` is a function of the prefix `J_1, …, J_a`
  (`a = min(n, ⌊δ m⌋)`) and of the suffix marks `M⁰_{n-a,k}`.
* `Table.digitDisc_marks_le_prefix_avg`: Step 3 at one level.
* `Table.uniform_erasure_of_oneDigitBound`: for an admissible table, the one-digit bound of Step 1 (`Table.OneDigitBound k`) yields `δ > 0` (witnessed as `1/(4 max(1, d*))` via `Table.erasure_at_fraction`) such that for every `A > 0` there is `C > 0` with `TV(Law(M_{n,k,m}, U_n), Law(M_{n,k,m}, E_m U_n)) ≤ C m^{-A}` for all `n, m ≥ 1`: the shape of property (iii).
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

/-- The reduction map at level `M`. -/
local notation:max "𝓔" q:max => AdicCompletion.eval (Ideal.span {((q : ℕ) : ℤ)}) ℤ

/-- Step 3 of Lemma 7: the counts of `l ++ r` are determined by the counts of `l`, the last
`k` symbols of `l` and `r`; this is how the counts of the forward string are recovered from
the marks of the suffix and the revealed prefix. -/
theorem listWordCount_append_congr {p : ℕ} (k : ℕ) {l₁ l₂ : List (Fin p)} (r : List (Fin p))
    (hlen : l₁.length = l₂.length) (hdrop : l₁.drop (l₁.length - k) = l₂.drop (l₂.length - k))
    (hc : listWordCount k l₁ = listWordCount k l₂) :
    listWordCount k (l₁ ++ r) = listWordCount k (l₂ ++ r) := by
  funext w
  have hc' := congrFun hc w
  set t := l₁.length + 1 - k with ht
  -- symbols at positions `≥ |l| - k` agree
  have hsym : ∀ x, l₁.length - k ≤ x → (l₁ ++ r)[x]? = (l₂ ++ r)[x]? := by
    intro x hx
    have e1 : (l₁ ++ r)[x]? = ((l₁ ++ r).drop (l₁.length - k))[x - (l₁.length - k)]? := by
      rw [List.getElem?_drop]; congr 1; omega
    have e2 : (l₂ ++ r)[x]? = ((l₂ ++ r).drop (l₂.length - k))[x - (l₂.length - k)]? := by
      rw [List.getElem?_drop]; congr 1; omega
    rw [e1, e2, List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      hdrop, hlen]
  have hlow : ∀ (l : List (Fin p)), l.length = l₁.length →
      ((Finset.range ((l ++ r).length + 1)).filter (fun a => a + k ≤ (l ++ r).length ∧
        ∀ i : Fin k, (l ++ r)[a + (i : ℕ)]? = some (w i))).filter (fun a => a < t) =
      (Finset.range (l.length + 1)).filter (fun a => a + k ≤ l.length ∧
        ∀ i : Fin k, l[a + (i : ℕ)]? = some (w i)) := by
    intro l hl
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, List.length_append]
    constructor
    · rintro ⟨⟨_, _, h⟩, hat⟩
      refine ⟨by omega, by omega, fun i => ?_⟩
      rw [← h i, List.getElem?_append_left (by have := i.2; omega)]
    · rintro ⟨_, hak, h⟩
      refine ⟨⟨by omega, by omega, fun i => ?_⟩, by omega⟩
      rw [← h i, List.getElem?_append_left (by have := i.2; omega)]
  unfold listWordCount
  rw [← Finset.card_filter_add_card_filter_not (p := fun a => a < t),
    ← Finset.card_filter_add_card_filter_not (s := (Finset.range ((l₂ ++ r).length + 1)).filter _)
      (p := fun a => a < t), hlow l₁ rfl, hlow l₂ hlen.symm]
  unfold listWordCount at hc'
  rw [hc']
  congr 1
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, List.length_append, not_lt, hlen]
  constructor
  · rintro ⟨⟨h1, h2, h⟩, hat⟩
    exact ⟨⟨h1, h2, fun i => by rw [← hsym _ (by omega), h i]⟩, hat⟩
  · rintro ⟨⟨h1, h2, h⟩, hat⟩
    exact ⟨⟨h1, h2, fun i => by rw [hsym _ (by omega), h i]⟩, hat⟩

section Digits
variable {q : ℕ}

/-- Reduction modulo `q^M` is multiplicative; used to cancel the unit `p^{-a}` in Step 3. -/
theorem eval_mul_qadic (M : ℕ) (c x : QAdic q) : 𝓔 q M (c * x) = 𝓔 q M c * 𝓔 q M x := rfl

/-- Step 3 of Lemma 7: multiplication by a unit does not change agreement modulo `q^M`. -/
theorem eval_unit_mul_eq_iff {c d : QAdic q} (hdc : d * c = 1) (M : ℕ) (x y : QAdic q) :
    𝓔 q M (c * x) = 𝓔 q M (c * y) ↔ 𝓔 q M x = 𝓔 q M y := by
  constructor
  · intro h
    have hx : x = d * (c * x) := by rw [← mul_assoc, hdc, one_mul]
    have hy : y = d * (c * y) := by rw [← mul_assoc, hdc, one_mul]
    calc 𝓔 q M x = 𝓔 q M (d * (c * x)) := congrArg _ hx
      _ = 𝓔 q M d * 𝓔 q M (c * x) := eval_mul_qadic M d (c * x)
      _ = 𝓔 q M d * 𝓔 q M (c * y) := by rw [h]
      _ = 𝓔 q M (d * (c * y)) := (eval_mul_qadic M d (c * y)).symm
      _ = 𝓔 q M y := congrArg _ hy.symm
  · intro h
    exact (eval_mul_qadic M c x).trans ((congrArg (fun z => 𝓔 q M c * z) h).trans
      (eval_mul_qadic M c y).symm)

/-- Step 3 of Lemma 7: a translation does not change agreement modulo `q^M`. -/
theorem eval_add_left_eq_iff (M : ℕ) (b₀ x y : QAdic q) :
    𝓔 q M (b₀ + x) = 𝓔 q M (b₀ + y) ↔ 𝓔 q M x = 𝓔 q M y := by
  change evalAdd q M (b₀ + x) = evalAdd q M (b₀ + y) ↔ evalAdd q M x = evalAdd q M y
  rw [map_add, map_add]
  exact add_right_inj _

open Classical in
/-- The contribution of a point `x` to the one-digit discrepancy at the class `v` modulo `q^j`:
`1{x ≡ v mod q^j} − (1/q) 1{x ≡ v mod q^{j-1}}` (Step 1 of Lemma 7: `E_j` keeps the law of the
first `j` digits, `E_{j-1}` replaces it by its average over the top digit). -/
noncomputable def digitWeight (q j v : ℕ) (x : QAdic q) : ℝ :=
  (if 𝓔 q j x = 𝓔 q j (v : QAdic q) then 1 else 0) -
    (if 𝓔 q (j - 1) x = 𝓔 q (j - 1) (v : QAdic q) then 1 else 0) / q

/-- The one-digit discrepancy of a finite family of points `x_i` (`i ∈ s`):
`Σ_{v < q^j} |Σ_{i ∈ s} digitWeight q j v (x_i)|`. -/
noncomputable def digitDisc {ι : Type*} (q j : ℕ) (s : Finset ι) (x : ι → QAdic q) : ℝ :=
  ∑ v ∈ Finset.range (q ^ j), |∑ i ∈ s, digitWeight q j v (x i)|

/-- Used to drop the nonnegative terms of the marks outside the image (Step 3 of Lemma 7). -/
theorem digitDisc_nonneg {ι : Type*} (j : ℕ) (s : Finset ι) (x : ι → QAdic q) :
    0 ≤ digitDisc q j s x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Step 3 of Lemma 7: the residue `ψ(u)` of `b₀ + q^{s₀} c u` modulo `q^j`. -/
noncomputable def affineResidue (q j s₀ : ℕ) (b₀ c : QAdic q) (u : ℕ) : ℕ :=
  ((Quotient.out (𝓔 q j (b₀ + (q : QAdic q) ^ s₀ * (c * (u : QAdic q)))) : ℤ) %
    (q : ℤ) ^ j).toNat

/-- **Step 3 of Lemma 7: the affine map `u ↦ b₀ + q^{s₀} c u` (`c` a unit) transports the
one-digit discrepancy at level `j - s₀` to level `j`.** This is the map `Φ` of the written
proof, read on classes. -/
theorem digitDisc_affine (hq : 0 < q) {ι : Type*} {j s₀ : ℕ} (hs : s₀ < j)
    (b₀ c d : QAdic q) (hdc : d * c = 1) (s : Finset ι) (x : ι → QAdic q) :
    digitDisc q j s (fun i => b₀ + (q : QAdic q) ^ s₀ * (c * x i)) =
      digitDisc q (j - s₀) s x := by
  set φ : QAdic q → QAdic q := fun y => b₀ + (q : QAdic q) ^ s₀ * (c * y) with hφ
  set ψ := affineResidue q j s₀ b₀ c with hψ
  have hψlt : ∀ u, ψ u < q ^ j := fun u => toNat_out_emod_lt hq _
  have hψeval : ∀ u, 𝓔 q j (ψ u : QAdic q) = 𝓔 q j (φ u) := fun u => by
    rw [eval_natCast]; exact mk_toNat_out_emod hq _
  -- agreement of images at a level `M ≥ s₀` is agreement at level `M - s₀`
  have hφeq : ∀ M, s₀ ≤ M → ∀ y y' : QAdic q, 𝓔 q M (φ y) = 𝓔 q M (φ y') ↔
      𝓔 q (M - s₀) y = 𝓔 q (M - s₀) y' := by
    intro M hM y y'
    simp only [hφ]
    rw [eval_add_left_eq_iff, eval_qpow_mul_eq_iff hq hM, eval_unit_mul_eq_iff hdc]
  have hj : ∀ (u : ℕ) (y : QAdic q),
      𝓔 q j (φ y) = 𝓔 q j (ψ u : QAdic q) ↔ 𝓔 q (j - s₀) y = 𝓔 q (j - s₀) (u : QAdic q) := by
    intro u y
    rw [hψeval, hφeq j hs.le]
  have hj1 : ∀ (u : ℕ) (y : QAdic q),
      𝓔 q (j - 1) (φ y) = 𝓔 q (j - 1) (ψ u : QAdic q) ↔
        𝓔 q (j - s₀ - 1) y = 𝓔 q (j - s₀ - 1) (u : QAdic q) := by
    intro u y
    rw [eval_eq_of_le (Nat.sub_le j 1) (hψeval u),
      hφeq (j - 1) (by omega), show j - 1 - s₀ = j - s₀ - 1 by omega]
  have hw : ∀ (u : ℕ) (y : QAdic q), digitWeight q j (ψ u) (φ y) = digitWeight q (j - s₀) u y := by
    intro u y
    have e1 := hj u y
    have e2 := hj1 u y
    unfold digitWeight
    split_ifs <;> first | rfl | (exfalso; tauto)
  -- classes that are not of the form `ψ u` carry no weight
  have hzero : ∀ v < q ^ j, v ∉ (Finset.range (q ^ (j - s₀))).image ψ →
      ∀ y, digitWeight q j v (φ y) = 0 := by
    intro v hv hvn y
    have key : ¬ 𝓔 q (j - 1) (φ y) = 𝓔 q (j - 1) (v : QAdic q) := by
      intro h
      apply hvn
      have h0 : 𝓔 q s₀ (v : QAdic q) = 𝓔 q s₀ b₀ := by
        rw [← eval_eq_of_le (show s₀ ≤ j - 1 by omega) h]
        change evalAdd q s₀ (b₀ + _) = evalAdd q s₀ b₀
        rw [map_add, evalAdd_qpow_mul_eq_zero le_rfl, add_zero]
      obtain ⟨R0, hR0⟩ := exists_qpow_mul_eval_eq hs.le h0
      set y₀ := d * R0
      have hcy : c * y₀ = R0 := by
        rw [← mul_assoc, mul_comm c d, hdc, one_mul]
      set u := ((Quotient.out (𝓔 q (j - s₀) y₀) : ℤ) % (q : ℤ) ^ (j - s₀)).toNat
      have hu : 𝓔 q (j - s₀) (u : QAdic q) = 𝓔 q (j - s₀) y₀ := by
        rw [eval_natCast]; exact mk_toNat_out_emod hq _
      refine Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr (toNat_out_emod_lt hq _), ?_⟩
      have h1 : 𝓔 q j (φ y₀) = 𝓔 q j (ψ u : QAdic q) := by
        rw [hψeval, hφeq j hs.le, hu]
      have h2 : 𝓔 q j (φ y₀) = 𝓔 q j (v : QAdic q) := by
        simp only [hφ, hcy]; exact hR0
      exact natCast_eq_of_eval_eq (hψlt u) hv (h1.symm.trans h2)
    have key' : ¬ 𝓔 q j (φ y) = 𝓔 q j (v : QAdic q) := fun h =>
      key (eval_eq_of_le (Nat.sub_le j 1) h)
    simp only [digitWeight, key, key', ite_false, sub_zero, zero_div]
  have hinj : Set.InjOn ψ (Finset.range (q ^ (j - s₀)) : Set ℕ) := by
    intro u hu u' hu' h
    have h1 : 𝓔 q j (φ u) = 𝓔 q j (φ u') := by rw [← hψeval, ← hψeval, h]
    rw [hφeq j hs.le] at h1
    exact natCast_eq_of_eval_eq (Finset.mem_range.mp hu) (Finset.mem_range.mp hu') h1
  unfold digitDisc
  rw [← Finset.sum_subset (s₁ := (Finset.range (q ^ (j - s₀))).image ψ)
    (fun v hv => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr (hψlt u))
    (fun v hv hvn => by
      rw [Finset.sum_eq_zero fun i _ => hzero v (Finset.mem_range.mp hv) hvn (x i), abs_zero]),
    Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun i _ => hw u (x i)

/-- Step 2 of Lemma 7: natural numbers agree modulo `q^M` in `ℤ_q` iff they agree as residues. -/
theorem eval_natCast_eq_iff (M a b : ℕ) :
    𝓔 q M (a : QAdic q) = 𝓔 q M (b : QAdic q) ↔ a % q ^ M = b % q ^ M := by
  rw [eval_natCast, eval_natCast, mk_eq_mk_iff, ← Nat.cast_pow]
  rw [← Nat.modEq_iff_dvd]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- Step 2 of Lemma 7: summing a function of `z mod M` over `z < N M` counts each residue
`N` times. -/
theorem sum_range_mul_mod {N M : ℕ} (f : ℕ → ℝ) :
    ∑ z ∈ Finset.range (N * M), f (z % M) = N * ∑ v ∈ Finset.range M, f v := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]

open Classical in
/-- Step 1 of Lemma 7: the classes modulo `q^ℓ` above a class modulo `q^{ℓ-1}` are
`v mod q^{ℓ-1} + i q^{ℓ-1}`, `i < q`; exactly one of them contains a given point. -/
theorem sum_lift_indicator (hq : 0 < q) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : QAdic q) (v : ℕ) :
    ∑ i ∈ Finset.range q, (if 𝓔 q ℓ x = 𝓔 q ℓ ((v % q ^ (ℓ - 1) + i * q ^ (ℓ - 1) : ℕ) : QAdic q)
      then (1 : ℝ) else 0) =
      if 𝓔 q (ℓ - 1) x = 𝓔 q (ℓ - 1) (v : QAdic q) then 1 else 0 := by
  set Q := q ^ (ℓ - 1) with hQ
  have hQpos : 0 < Q := by positivity
  have hpow : q ^ ℓ = Q * q := by rw [hQ, ← pow_succ]; congr 1; omega
  set b := ((Quotient.out (𝓔 q ℓ x) : ℤ) % (q : ℤ) ^ ℓ).toNat
  have hb : 𝓔 q ℓ (b : QAdic q) = 𝓔 q ℓ x := by rw [eval_natCast]; exact mk_toNat_out_emod hq _
  have hblt : b < q ^ ℓ := toNat_out_emod_lt hq _
  have hcond : ∀ c, c < q ^ ℓ → (𝓔 q ℓ x = 𝓔 q ℓ (c : QAdic q) ↔ b = c) := by
    intro c hc
    constructor
    · intro h; exact natCast_eq_of_eval_eq hblt hc (hb.trans h)
    · rintro rfl; exact hb.symm
  have hlow : 𝓔 q (ℓ - 1) x = 𝓔 q (ℓ - 1) (v : QAdic q) ↔ b % Q = v % Q := by
    rw [← eval_eq_of_le (Nat.sub_le ℓ 1) hb]
    exact eval_natCast_eq_iff _ _ _
  have hclt : ∀ i ∈ Finset.range q, v % Q + i * Q < q ^ ℓ := by
    intro i hi
    have h1 := Nat.mod_lt v hQpos
    have h2 : i + 1 ≤ q := Finset.mem_range.mp hi
    rw [hpow]
    nlinarith
  have key : ∀ i, (b = v % Q + i * Q ↔ (b % Q = v % Q ∧ b / Q = i)) := by
    intro i
    constructor
    · intro hbi
      rw [hbi]
      refine ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_mod], ?_⟩
      rw [Nat.add_mul_div_right _ _ hQpos, Nat.div_eq_of_lt (Nat.mod_lt v hQpos), zero_add]
    · rintro ⟨h1, rfl⟩
      have := Nat.mod_add_div b Q
      rw [h1] at this
      rw [mul_comm] at this
      omega
  rw [Finset.sum_congr rfl fun i hi => if_congr ((hcond _ (hclt i hi)).trans (key i)) rfl rfl,
    if_congr hlow rfl rfl]
  by_cases h : b % Q = v % Q
  · simp only [h, true_and, ite_true]
    rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun hn => absurd ?_ hn)]
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hQpos).mpr
      (by rw [mul_comm, ← hpow]; exact hblt))
  · simp [h]


open Classical in
/-- The mass of the cell `{μ} × {x ≡ z mod q^L}` under the law of `(M(i), E_t(x_i + q^{S_i} R))`
for a uniform index `i` of weight `c₀`, Haar `R` and fresh digits: the finite form of the two
laws of Lemma 7 (`t = L` is `U_n` when `L ≥ S_i`, `t = m` is `E_m U_n`). -/
noncomputable def cellMass {ι β : Type*} [Fintype ι] (q L t : ℕ) (Mf : ι → β) (Sx : ι → ℕ)
    (x : ι → QAdic q) (c₀ : ℝ) (μ : β) (z : ℕ) : ℝ :=
  ∑ i, if Mf i = μ ∧ 𝓔 q (min (Sx i) t) (z : QAdic q) = 𝓔 q (min (Sx i) t) (x i) then
    c₀ * ((q : ℝ) ^ (L - min (Sx i) t))⁻¹ else 0

/-- Step 2 of Lemma 7: a natural number and its residue modulo `q^j` agree below level `j`. -/
theorem eval_natCast_mod {t j : ℕ} (htj : t ≤ j) (z : ℕ) :
    𝓔 q t (z : QAdic q) = 𝓔 q t ((z % q ^ j : ℕ) : QAdic q) := by
  rw [eval_natCast_eq_iff]
  exact (Nat.mod_mod_of_dvd z (pow_dvd_pow q htj)).symm

open Classical in
/-- Step 2 of Lemma 7: passing from `E_{j-1}` to `E_j` changes the mass of a cell by
`c₀ q^{-(L-j)}` times the one-digit weight of the class `z mod q^j`; only indices with
`S_i ≥ j` contribute. -/
theorem cellMass_sub (hq : 0 < q) {ι β : Type*} [Fintype ι] {L j : ℕ} (hj : 1 ≤ j)
    (hjL : j ≤ L) (Mf : ι → β) (Sx : ι → ℕ) (x : ι → QAdic q) (c₀ : ℝ) (μ : β) (z : ℕ) :
    cellMass q L j Mf Sx x c₀ μ z - cellMass q L (j - 1) Mf Sx x c₀ μ z =
      c₀ * ((q : ℝ) ^ (L - j))⁻¹ * ∑ i ∈ Finset.univ.filter (fun i => Mf i = μ ∧ j ≤ Sx i),
        digitWeight q j (z % q ^ j) (x i) := by
  unfold cellMass
  rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  by_cases hS : j ≤ Sx i
  · rw [min_eq_right hS, min_eq_right (by omega : j - 1 ≤ Sx i)]
    have e1 := eval_natCast_mod (q := q) (le_refl j) z
    have e2 := eval_natCast_mod (q := q) (Nat.sub_le j 1) z
    have hpow : ((q : ℝ) ^ (L - (j - 1)))⁻¹ = ((q : ℝ) ^ (L - j))⁻¹ / q := by
      rw [show L - (j - 1) = L - j + 1 by omega, pow_succ, mul_inv, div_eq_mul_inv]
    rw [hpow, e1, e2]
    unfold digitWeight
    by_cases hμ : Mf i = μ
    · split_ifs <;> first | (exfalso; tauto) | (field_simp; ring) | ring
    · simp [hμ]
  · rw [min_eq_left (by omega : Sx i ≤ j), min_eq_left (by omega : Sx i ≤ j - 1)]
    simp [hS]

open Classical in
/-- **Step 2 of Lemma 7, one digit.** For `1 ≤ j ≤ L`, the total change of the cell masses of
the mark `μ` between `E_{j-1}` and `E_j` is `c₀` times the one-digit discrepancy, at level `j`,
of the points `x_i` with mark `μ` and `S_i ≥ j`. -/
theorem sum_abs_cellMass_sub (hq : 0 < q) {ι β : Type*} [Fintype ι] {L j : ℕ} (hj : 1 ≤ j)
    (hjL : j ≤ L) (Mf : ι → β) (Sx : ι → ℕ) (x : ι → QAdic q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (μ : β) :
    ∑ z ∈ Finset.range (q ^ L),
      |cellMass q L j Mf Sx x c₀ μ z - cellMass q L (j - 1) Mf Sx x c₀ μ z| =
      c₀ * digitDisc q j (Finset.univ.filter (fun i => Mf i = μ ∧ j ≤ Sx i)) x := by
  simp_rw [cellMass_sub hq hj hjL, abs_mul, abs_of_nonneg hc₀,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg (α := ℝ) q) (L - j)))]
  rw [← Finset.mul_sum, show q ^ L = q ^ (L - j) * q ^ j by rw [← pow_add]; congr 1; omega,
    sum_range_mul_mod (fun v => |∑ i ∈ Finset.univ.filter (fun i => Mf i = μ ∧ j ≤ Sx i),
      digitWeight q j v (x i)|)]
  unfold digitDisc
  have hq' : (q : ℝ) ^ (L - j) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne')
  push_cast
  field_simp

/-- Step 2 of Lemma 7: the telescoping bound `|f(m+d) - f(m)| ≤ Σ_{i<d} |f(m+i+1) - f(m+i)|`. -/
theorem abs_sub_le_sum_steps (f : ℕ → ℝ) (m d : ℕ) :
    |f (m + d) - f m| ≤ ∑ i ∈ Finset.range d, |f (m + i + 1) - f (m + i)| := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    calc |f (m + (d + 1)) - f m| ≤ |f (m + d + 1) - f (m + d)| + |f (m + d) - f m| := by
          rw [show m + (d + 1) = m + d + 1 by ring]; exact abs_sub_le _ _ _
      _ ≤ _ := by linarith


/-- Step 3 of Lemma 7 (data processing): if the labels `f` are a function of the labels `g`,
grouping the points by `f` gives at most the discrepancy of grouping them by `g`. -/
theorem sum_digitDisc_le_of_factor {ι β γ : Type*} [Fintype ι] [DecidableEq β] [DecidableEq γ]
    (j : ℕ) (f : ι → β) (g : ι → γ) (hfg : ∀ i i', g i = g i' → f i = f i') (T : ι → Prop)
    [DecidablePred T] (x : ι → QAdic q) (Sβ : Finset β) (Sγ : Finset γ) (hS : ∀ i, g i ∈ Sγ) :
    ∑ μ ∈ Sβ, digitDisc q j (Finset.univ.filter (fun i => f i = μ ∧ T i)) x ≤
      ∑ κ ∈ Sγ, digitDisc q j (Finset.univ.filter (fun i => g i = κ ∧ T i)) x := by
  unfold digitDisc
  rw [Finset.sum_comm, Finset.sum_comm (s := Sγ)]
  refine Finset.sum_le_sum fun v _ => ?_
  set c : ι → ℝ := fun i => digitWeight q j v (x i)
  calc ∑ μ ∈ Sβ, |∑ i ∈ Finset.univ.filter (fun i => f i = μ ∧ T i), c i|
      = ∑ μ ∈ Sβ, |∑ κ ∈ Sγ, ∑ i ∈ (Finset.univ.filter (fun i => f i = μ ∧ T i)).filter
          (fun i => g i = κ), c i| := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_fiberwise_of_maps_to (fun i _ => hS i)]
    _ ≤ ∑ μ ∈ Sβ, ∑ κ ∈ Sγ, |∑ i ∈ (Finset.univ.filter (fun i => f i = μ ∧ T i)).filter
          (fun i => g i = κ), c i| := Finset.sum_le_sum fun μ _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ κ ∈ Sγ, ∑ μ ∈ Sβ, |∑ i ∈ (Finset.univ.filter (fun i => f i = μ ∧ T i)).filter
          (fun i => g i = κ), c i| := Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun κ _ => ?_
        set A := Finset.univ.filter (fun i => g i = κ ∧ T i)
        by_cases hA : A.Nonempty
        · obtain ⟨i₀, hi₀⟩ := hA
          have hi₀' := (Finset.mem_filter.mp hi₀).2
          have hset : ∀ μ, (Finset.univ.filter (fun i => f i = μ ∧ T i)).filter
              (fun i => g i = κ) = if μ = f i₀ then A else ∅ := by
            intro μ
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
            split_ifs with hμ
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨_, hT⟩, hg⟩; exact ⟨hg, hT⟩
              · rintro ⟨hg, hT⟩; exact ⟨⟨by rw [hμ]; exact hfg i i₀ (hg.trans hi₀'.1.symm), hT⟩, hg⟩
            · simp only [Finset.notMem_empty, iff_false, not_and]
              rintro ⟨hf, _⟩ hg
              exact hμ (hf.symm.trans (hfg i i₀ (hg.trans hi₀'.1.symm)))
          calc ∑ μ ∈ Sβ, |∑ i ∈ (Finset.univ.filter (fun i => f i = μ ∧ T i)).filter
                (fun i => g i = κ), c i|
              ≤ ∑ μ ∈ insert (f i₀) Sβ, |∑ i ∈ (Finset.univ.filter (fun i => f i = μ ∧ T i)).filter
                (fun i => g i = κ), c i| :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _)
                  (fun _ _ _ => abs_nonneg _)
            _ = |∑ i ∈ A, c i| := by
                rw [Finset.sum_eq_single (f i₀)]
                · rw [hset, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
                · intro μ _ hμ
                  rw [hset, ite_eq_right_iff.mpr (fun h => absurd h hμ), Finset.sum_empty, abs_zero]
                · intro h; exact absurd (Finset.mem_insert_self _ _) h
        · rw [Finset.not_nonempty_iff_eq_empty] at hA
          have h0 : ∀ μ, (Finset.univ.filter (fun i => f i = μ ∧ T i)).filter
              (fun i => g i = κ) = ∅ := by
            intro μ
            refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
            have : i ∈ A := by
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact ⟨hi.2, hi.1.2⟩
            rw [hA] at this
            exact Finset.notMem_empty _ this
          simp [h0, hA]

/-- Steps 2 and 3 of Lemma 7: `Σ_{i<N} (m + 1 + i - s)^{-(A+2)} ≤ 2 · 2^A m^{-A}` when
`2 s ≤ m` (the levels above `m`, shifted by the exponent sum `s` of the prefix). -/
theorem sum_rpow_shift_le {A : ℝ} (hA : 0 < A) {m s : ℕ} (hm : 1 ≤ m) (hs : 2 * s ≤ m) (N : ℕ) :
    ∑ i ∈ Finset.range N, (((m + i + 1 - s : ℕ) : ℝ)) ^ (-(A + 2)) ≤
      2 * 2 ^ A * (m : ℝ) ^ (-A) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hterm : ∀ i : ℕ, (((m + i + 1 - s : ℕ) : ℝ)) ^ (-(A + 2)) ≤
      2 ^ A * (m : ℝ) ^ (-A) * (((i : ℝ) + 1) ^ 2)⁻¹ := by
    intro i
    set x : ℝ := ((m + i + 1 - s : ℕ) : ℝ)
    have hx1 : (m : ℝ) / 2 ≤ x := by
      have : 2 * (m + i + 1 - s) ≥ m := by omega
      have h' : (m : ℝ) ≤ 2 * x := by
        have h'' : ((m : ℕ) : ℝ) ≤ ((2 * (m + i + 1 - s) : ℕ) : ℝ) := Nat.cast_le.mpr this
        rw [Nat.cast_mul, Nat.cast_ofNat] at h''
        exact h''
      linarith
    have hx2 : (i : ℝ) + 1 ≤ x := by
      have : i + 1 ≤ m + i + 1 - s := by omega
      have h'' : ((i + 1 : ℕ) : ℝ) ≤ x := Nat.cast_le.mpr this
      push_cast at h''
      exact h''
    have hxpos : 0 < x := by linarith [hx2, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    rw [show -(A + 2) = -A + -2 by ring, Real.rpow_add hxpos]
    have h1 : x ^ (-A) ≤ 2 ^ A * (m : ℝ) ^ (-A) := by
      calc x ^ (-A) ≤ ((m : ℝ) / 2) ^ (-A) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hx1 (by linarith)
        _ = 2 ^ A * (m : ℝ) ^ (-A) := by
            rw [Real.div_rpow hm0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            field_simp
    have h2 : x ^ (-2 : ℝ) ≤ (((i : ℝ) + 1) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hxpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hx2 2)
    calc x ^ (-A) * x ^ (-2 : ℝ) ≤ (2 ^ A * (m : ℝ) ^ (-A)) * (((i : ℝ) + 1) ^ 2)⁻¹ :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := rfl
  have hsum : ∀ N : ℕ, ∑ i ∈ Finset.range N, (((i : ℝ) + 1) ^ 2)⁻¹ ≤
      2 - 2 / (2 * (N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have key : (((N : ℝ) + 1) ^ 2)⁻¹ ≤
          2 / (2 * (N : ℝ) + 1) - 2 / (2 * ((N + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity)]
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have hsum2 : ∑ i ∈ Finset.range N, (((i : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
    have := hsum N
    have : (0 : ℝ) ≤ 2 / (2 * (N : ℝ) + 1) := by positivity
    linarith
  calc ∑ i ∈ Finset.range N, (((m + i + 1 - s : ℕ) : ℝ)) ^ (-(A + 2))
      ≤ ∑ i ∈ Finset.range N, 2 ^ A * (m : ℝ) ^ (-A) * (((i : ℝ) + 1) ^ 2)⁻¹ :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 2 ^ A * (m : ℝ) ^ (-A) * ∑ i ∈ Finset.range N, (((i : ℝ) + 1) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ 2 ^ A * (m : ℝ) ^ (-A) * 2 :=
        mul_le_mul_of_nonneg_left hsum2 (by positivity)
    _ = _ := by ring

end Digits

namespace Table

variable (F : Table)

/-- Step 3 of Lemma 7: the exponent sum splits at the revealed prefix. -/
theorem expSum_add_split (a n : ℕ) (J : ℕ → Fin F.p) :
    F.expSum (a + n) J = F.expSum a J + F.expSum n (fun i => J (a + i)) := by
  unfold expSum
  rw [Finset.sum_range_add]

/-- Step 3 of Lemma 7: `B_{a+n} = B_a + q^{S_a} p^{-a} B'_n`, formula (0.1). -/
theorem offset_add_split (a n : ℕ) (J : ℕ → Fin F.p) :
    F.offset (a + n) J = F.offset a J + (F.q : QAdic F.q) ^ F.expSum a J *
      (Ring.inverse (F.p : QAdic F.q) ^ a * F.offset n (fun i => J (a + i))) := by
  unfold offset
  rw [Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F.expSum_add_split a i J, pow_add, pow_add]
  ring

/-- Step 3 of Lemma 7: the forward string of `J_1 … J_{a+n}` is that of the suffix followed by
that of the prefix. -/
theorem forwardString_add_split (a n : ℕ) (J : ℕ → Fin F.p) :
    F.forwardString (a + n) J =
      F.forwardString n (fun i => J (a + i)) ++ F.forwardString a J := by
  unfold forwardString
  rw [List.ofFn_add, List.reverse_append]
  rfl

/-- **Step 3 of Lemma 7: the marks factor through the prefix and the suffix marks.** If
`a = min(n, ⌊δ m⌋)`, the marks `M_{n,k,m}` of `J` are determined by the letters
`J_1, …, J_a` and by the marks `M⁰_{n-a,k}` of the suffix `J_{a+1}, …`. -/
theorem marks_eq_of_prefix_suffix (k : ℕ) (δ : ℝ) (n m a : ℕ) (ha : min n ⌊δ * m⌋₊ = a)
    {J J' : ℕ → Fin F.p} (hpre : ∀ i < a, J i = J' i)
    (hsuf : F.marks k 0 (n - a) 1 (fun i => J (a + i)) =
      F.marks k 0 (n - a) 1 (fun i => J' (a + i))) :
    F.marks k δ n m J = F.marks k δ n m J' := by
  have han : a ≤ n := ha ▸ min_le_left _ _
  obtain ⟨n', rfl⟩ : ∃ n', n = a + n' := ⟨n - a, by omega⟩
  have hn' : a + n' - a = n' := by omega
  rw [hn'] at hsuf
  have hS := congrArg Marks.expSum hsuf
  have hC := congrArg Marks.counts hsuf
  have hF := congrArg Marks.firstK hsuf
  have hL := congrArg Marks.lastK hsuf
  simp only [marks] at hS hC hF hL
  have hP : F.forwardString a J = F.forwardString a J' := by
    unfold forwardString
    congr 1
    exact List.ofFn_inj.mpr (funext fun i => hpre i i.2)
  have hlen := F.forwardString_length n' (fun i => J (a + i))
  have hlen' := F.forwardString_length n' (fun i => J' (a + i))
  unfold marks
  rw [F.expSum_add_split, F.expSum_add_split, F.forwardString_add_split,
    F.forwardString_add_split, hS, F.expSum_congr hpre a le_rfl, hP]
  congr 1
  · exact listWordCount_append_congr k _ (hlen.trans hlen'.symm) (by rw [hlen, hlen']; exact hL) hC
  · rw [List.take_append, List.take_append, hF, hlen, hlen']
  · have hd : ∀ (l : List (Fin F.p)), l.length = n' → l.drop (a + n' - k) =
        (l.drop (n' - k)).drop (a + n' - k - (n' - k)) := by
      intro l hl
      rw [List.drop_drop]; congr 1; omega
    rw [List.drop_append, List.drop_append, hd _ hlen, hd _ hlen', hL, hlen, hlen']
  · exact List.ofFn_inj.mpr (funext fun i => hpre i (by have := i.2; omega))

/-- Step 2 of Lemma 7: the cell masses of `Law(M_{n,k,m}, U_n)` (level `L ≥ n d*`) in the
form `cellMass … L`. -/
theorem markedLaw_real_cell (hq : 0 < F.q) {k : ℕ} {δ : ℝ} {n m L : ℕ} (hnL : n * F.dstar ≤ L)
    (μ : Marks F.p k) (z : ℕ) :
    (F.markedLaw k δ n m).real ({μ} ×ˢ {x | 𝓔 F.q L x = Submodule.Quotient.mk (z : ℤ)}) =
      cellMass F.q L L (fun w : Fin n → Fin F.p => F.marks k δ n m (F.extendWord w))
        (fun w => F.expSum n (F.extendWord w)) (fun w => F.offset n (F.extendWord w))
        ((F.p : ℝ) ^ n)⁻¹ μ z := by
  have hset : ({μ} ×ˢ {x | 𝓔 F.q L x = Submodule.Quotient.mk (z : ℤ)} :
      Set (Marks F.p k × QAdic F.q)) = {μ} ×ˢ cyl F.q L (𝓔 F.q L (z : QAdic F.q)) := rfl
  rw [hset, MeasureTheory.measureReal_def, F.markedLaw_cell_eq hq hnL, ENNReal.toReal_sum]
  · unfold cellMass
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [min_eq_left ((F.expSum_le_mul_dstar n _).trans hnL)]
    split_ifs <;> first | (exfalso; tauto) | simp
  · intro w _
    split_ifs
    · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simp; have := F.hp; omega))
        (ENNReal.inv_ne_top.mpr (by simp; omega))
    · exact ENNReal.zero_ne_top

/-- Step 2 of Lemma 7: the cell masses of `Law(M_{n,k,m}, E_m U_n)` (level `L ≥ m`) in the
form `cellMass … m`. -/
theorem refreshedLaw_real_cell (hq : 0 < F.q) {k : ℕ} {δ : ℝ} {n m L : ℕ} (hmL : m ≤ L)
    (μ : Marks F.p k) (z : ℕ) :
    (F.refreshedLaw k δ n m).real ({μ} ×ˢ {x | 𝓔 F.q L x = Submodule.Quotient.mk (z : ℤ)}) =
      cellMass F.q L m (fun w : Fin n → Fin F.p => F.marks k δ n m (F.extendWord w))
        (fun w => F.expSum n (F.extendWord w)) (fun w => F.offset n (F.extendWord w))
        ((F.p : ℝ) ^ n)⁻¹ μ z := by
  have hset : ({μ} ×ˢ {x | 𝓔 F.q L x = Submodule.Quotient.mk (z : ℤ)} :
      Set (Marks F.p k × QAdic F.q)) = {μ} ×ˢ cyl F.q L (𝓔 F.q L (z : QAdic F.q)) := rfl
  rw [hset, MeasureTheory.measureReal_def, F.refreshedLaw_cell_eq hq hmL, ENNReal.toReal_sum]
  · unfold cellMass
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> first | (exfalso; tauto) | simp
  · intro w _
    split_ifs
    · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simp; have := F.hp; omega))
        (ENNReal.inv_ne_top.mpr (by simp; omega))
    · exact ENNReal.zero_ne_top

open Classical in
/-- Step 1 of Lemma 7: `ν(μ, c)` as a sum over the words with mark `μ` and `S_n ≥ ℓ`. -/
theorem digitMass_eq_sum (k n ℓ : ℕ) (μ : Marks F.p k) (c : ℕ) :
    F.digitMass k n ℓ μ c = ((F.p : ℝ) ^ n)⁻¹ *
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin F.p =>
          F.marks k 0 n 1 (F.extendWord w) = μ ∧ ℓ ≤ F.expSum n (F.extendWord w)),
        (if 𝓔 F.q ℓ (F.offset n (F.extendWord w)) = 𝓔 F.q ℓ (c : QAdic F.q) then (1 : ℝ)
          else 0) := by
  unfold digitMass
  rw [Finset.natCast_card_filter, Finset.sum_filter, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> first | rfl | (exfalso; tauto)

open Classical in
/-- Step 1 of Lemma 7 read through Step 2: `Table.oneDigitTV k n ℓ` (that is, `2 Θ_ℓ(n)`) is
`p^{-n}` times the sum over the marks of the one-digit discrepancies of the offsets of the words
with that mark and `S_n ≥ ℓ`. -/
theorem oneDigitTV_eq_sum_digitDisc (hq : 0 < F.q) (k n : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    F.oneDigitTV k n ℓ = ((F.p : ℝ) ^ n)⁻¹ *
      ∑ μ ∈ Finset.univ.image (fun w : Fin n → Fin F.p => F.marks k 0 n 1 (F.extendWord w)),
        digitDisc F.q ℓ (Finset.univ.filter (fun w : Fin n → Fin F.p =>
          F.marks k 0 n 1 (F.extendWord w) = μ ∧ ℓ ≤ F.expSum n (F.extendWord w)))
          (fun w => F.offset n (F.extendWord w)) := by
  have hp : (0 : ℝ) < (F.p : ℝ) ^ n :=
    pow_pos (by exact_mod_cast (by have := F.hp; omega : 0 < F.p)) n
  unfold oneDigitTV digitDisc
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have key : F.digitMass k n ℓ μ v - (∑ j ∈ Finset.range F.q,
      F.digitMass k n ℓ μ (v % F.q ^ (ℓ - 1) + j * F.q ^ (ℓ - 1))) / F.q =
      ((F.p : ℝ) ^ n)⁻¹ * ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin F.p =>
          F.marks k 0 n 1 (F.extendWord w) = μ ∧ ℓ ≤ F.expSum n (F.extendWord w)),
        digitWeight F.q ℓ v (F.offset n (F.extendWord w)) := by
    simp_rw [F.digitMass_eq_sum]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [sum_lift_indicator hq hℓ]
    unfold digitWeight
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  rw [key, abs_mul, abs_of_pos (inv_pos.mpr hp)]


/-- Step 3 of Lemma 7: `B_n = B_a + q^{S_a} p^{-a} B'_{n-a}` for a prefix of length `a ≤ n`. -/
theorem offset_split_of_le {a n : ℕ} (han : a ≤ n) (J : ℕ → Fin F.p) :
    F.offset n J = F.offset a J + (F.q : QAdic F.q) ^ F.expSum a J *
      (Ring.inverse (F.p : QAdic F.q) ^ a * F.offset (n - a) (fun i => J (a + i))) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = a + n' := ⟨n - a, by omega⟩
  rw [show a + n' - a = n' by omega]
  exact F.offset_add_split a n' J

/-- Step 3 of Lemma 7: `S_n = S_a + S'_{n-a}` for a prefix of length `a ≤ n`. -/
theorem expSum_split_of_le {a n : ℕ} (han : a ≤ n) (J : ℕ → Fin F.p) :
    F.expSum n J = F.expSum a J + F.expSum (n - a) (fun i => J (a + i)) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = a + n' := ⟨n - a, by omega⟩
  rw [show a + n' - a = n' by omega]
  exact F.expSum_add_split a n' J

/-- Step 3 of Lemma 7: the word `j w'` of length `n` made of the prefix `j` (length `a`)
followed by the suffix `w'`. -/
def catWord {n a : ℕ} (pr : Fin a → Fin F.p) (w' : Fin (n - a) → Fin F.p) : Fin n → Fin F.p :=
  fun i => if h : (i : ℕ) < a then pr ⟨i, h⟩ else w' ⟨i - a, by have := i.2; omega⟩

/-- Step 3 of Lemma 7: the word `j w'` begins with `j`. -/
theorem extendWord_catWord_lt {n a : ℕ} (han : a ≤ n) (pr : Fin a → Fin F.p)
    (w' : Fin (n - a) → Fin F.p) {i : ℕ} (hi : i < a) :
    F.extendWord (F.catWord pr w') i = F.extendWord pr i := by
  simp [extendWord, catWord, hi, show i < n by omega]

/-- Step 3 of Lemma 7: the word `j w'` continues with `w'`. -/
theorem extendWord_catWord_add {n a : ℕ} (han : a ≤ n) (pr : Fin a → Fin F.p)
    (w' : Fin (n - a) → Fin F.p) {i : ℕ} (hi : i < n - a) :
    F.extendWord (F.catWord pr w') (a + i) = F.extendWord w' i := by
  simp [extendWord, catWord, hi, show a + i < n by omega]

open Classical in
/-- **Step 3 of Lemma 7 for one prefix and one suffix mark.** Fix the revealed prefix `j` (of
length `a ≤ n`, exponent sum `s₀ < ℓ`) and the marks `μ'` of the suffix. The offsets of the words
`j w'` are `Φ(B'(w')) = B_a(j) + q^{s₀} p^{-a} B'(w')`, so their one-digit discrepancy at level `ℓ`
is that of the suffix offsets at level `ℓ - s₀`. -/
theorem digitDisc_prefix_piece (hF : F.Admissible) {k n a ℓ : ℕ} (han : a ≤ n)
    (pr : Fin a → Fin F.p) (μ' : Marks F.p k) (hs : F.expSum a (F.extendWord pr) < ℓ) :
    digitDisc F.q ℓ (Finset.univ.filter (fun w : Fin n → Fin F.p =>
        ((fun i : Fin a => F.extendWord w i),
          F.marks k 0 (n - a) 1 (fun i => F.extendWord w (a + i))) = (pr, μ') ∧
        ℓ ≤ F.expSum n (F.extendWord w))) (fun w => F.offset n (F.extendWord w)) =
      digitDisc F.q (ℓ - F.expSum a (F.extendWord pr))
        (Finset.univ.filter (fun w' : Fin (n - a) → Fin F.p =>
          F.marks k 0 (n - a) 1 (F.extendWord w') = μ' ∧
          ℓ - F.expSum a (F.extendWord pr) ≤ F.expSum (n - a) (F.extendWord w')))
        (fun w' => F.offset (n - a) (F.extendWord w')) := by
  have hq : 0 < F.q := by have := hF.two_le_q; omega
  set s₀ := F.expSum a (F.extendWord pr)
  set b₀ := F.offset a (F.extendWord pr)
  set c := Ring.inverse (F.p : QAdic F.q) ^ a
  have hdc : (F.p : QAdic F.q) ^ a * c = 1 := by
    rw [← mul_pow, Ring.mul_inverse_cancel _ (F.isUnit_natCast_p hF), one_pow]
  rw [← digitDisc_affine hq hs b₀ c _ hdc]
  set suf : (Fin n → Fin F.p) → (Fin (n - a) → Fin F.p) := fun w i => F.extendWord w (a + i)
  -- the facts about a word with prefix `j`
  have hpre : ∀ w : Fin n → Fin F.p, (fun i : Fin a => F.extendWord w i) = pr →
      ∀ i < a, F.extendWord w i = F.extendWord pr i := by
    intro w hw i hi
    have := congrFun hw ⟨i, hi⟩
    simp only at this
    rw [this]; simp [extendWord, hi]
  have hsuf : ∀ (w : Fin n → Fin F.p), ∀ i < n - a,
      F.extendWord (suf w) i = F.extendWord w (a + i) := by
    intro w i hi; simp [extendWord, suf, hi]
  have hS : ∀ w : Fin n → Fin F.p, (fun i : Fin a => F.extendWord w i) = pr →
      F.expSum n (F.extendWord w) = s₀ + F.expSum (n - a) (F.extendWord (suf w)) := by
    intro w hw
    rw [F.expSum_split_of_le han, F.expSum_congr (hpre w hw) a le_rfl,
      F.expSum_congr (fun i hi => (hsuf w i hi).symm) (n - a) le_rfl]
  have hB : ∀ w : Fin n → Fin F.p, (fun i : Fin a => F.extendWord w i) = pr →
      F.offset n (F.extendWord w) =
        b₀ + (F.q : QAdic F.q) ^ s₀ * (c * F.offset (n - a) (F.extendWord (suf w))) := by
    intro w hw
    rw [F.offset_split_of_le han, F.offset_congr (hpre w hw), F.expSum_congr (hpre w hw) a le_rfl,
      F.offset_congr (fun i hi => (hsuf w i hi).symm)]
  have hM : ∀ w : Fin n → Fin F.p, F.marks k 0 (n - a) 1 (fun i => F.extendWord w (a + i)) =
      F.marks k 0 (n - a) 1 (F.extendWord (suf w)) :=
    fun w => F.marks_congr k 0 1 (fun i hi => (hsuf w i hi).symm)
  have hcatpre : ∀ w' : Fin (n - a) → Fin F.p,
      (fun i : Fin a => F.extendWord (F.catWord pr w') i) = pr := by
    intro w'; funext i
    rw [F.extendWord_catWord_lt han pr w' i.2]; simp [extendWord]
  have hcatsuf : ∀ w' : Fin (n - a) → Fin F.p, suf (F.catWord pr w') = w' := by
    intro w'; funext i
    simp only [suf]
    rw [F.extendWord_catWord_add han pr w' i.2]; simp [extendWord]
  unfold digitDisc
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  refine Finset.sum_nbij' suf (F.catWord pr) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hw ⊢
    obtain ⟨⟨hw1, hw2⟩, hw3⟩ := hw
    refine ⟨(hM w).symm.trans hw2, ?_⟩
    rw [hS w hw1] at hw3
    omega
  · intro w' hw'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hw' ⊢
    refine ⟨⟨hcatpre w', by rw [hM, hcatsuf]; exact hw'.1⟩, ?_⟩
    rw [hS _ (hcatpre w'), hcatsuf]
    omega
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hw
    funext i
    unfold catWord
    split_ifs with hi
    · have := congrFun hw.1.1 ⟨i, hi⟩
      simp only at this
      rw [← this]; simp [extendWord]
    · simp only [suf, extendWord, show a + (i - a) = (i : ℕ) by omega, i.2, dite_true]
  · intro w' _
    exact hcatsuf w'
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hw
    dsimp only
    rw [hB w hw.1.1]

open Classical in
/-- **Step 3 of Lemma 7 at one level.** Let `a = min(n, ⌊δ m⌋)` and let every prefix of length
`a` have exponent sum `< ℓ`. Then the one-digit discrepancy at level `ℓ` with the full marks
`M_{n,k,m}` is at most the average over the prefixes `j` of `Table.oneDigitTV k (n - a) (ℓ - S_a(j))`
(that is, `2 Θ_{ℓ - S_a(j)}(n - a)`) for the suffix
marks `M⁰_{n-a,k}`. -/
theorem digitDisc_marks_le_prefix_avg (hF : F.Admissible) (k : ℕ) {δ : ℝ} {n m a ℓ : ℕ}
    (ha : min n ⌊δ * m⌋₊ = a) (hs : ∀ pr : Fin a → Fin F.p, F.expSum a (F.extendWord pr) < ℓ) :
    ((F.p : ℝ) ^ n)⁻¹ *
      ∑ μ ∈ Finset.univ.image (fun w : Fin n → Fin F.p => F.marks k δ n m (F.extendWord w)),
        digitDisc F.q ℓ (Finset.univ.filter (fun w : Fin n → Fin F.p =>
          F.marks k δ n m (F.extendWord w) = μ ∧ ℓ ≤ F.expSum n (F.extendWord w)))
          (fun w => F.offset n (F.extendWord w)) ≤
      ∑ pr : Fin a → Fin F.p,
        ((F.p : ℝ) ^ a)⁻¹ * F.oneDigitTV k (n - a) (ℓ - F.expSum a (F.extendWord pr)) := by
  have hq : 0 < F.q := by have := hF.two_le_q; omega
  have han : a ≤ n := ha ▸ min_le_left _ _
  have hp0 : (0 : ℝ) < F.p := by exact_mod_cast (by have := F.hp; omega : 0 < F.p)
  set g : (Fin n → Fin F.p) → (Fin a → Fin F.p) × Marks F.p k := fun w =>
    ((fun i : Fin a => F.extendWord w i), F.marks k 0 (n - a) 1 (fun i => F.extendWord w (a + i)))
  set M0 : (Fin (n - a) → Fin F.p) → Marks F.p k :=
    fun w' => F.marks k 0 (n - a) 1 (F.extendWord w')
  have hfg : ∀ w w' : Fin n → Fin F.p, g w = g w' →
      F.marks k δ n m (F.extendWord w) = F.marks k δ n m (F.extendWord w') := by
    intro w w' h
    simp only [g, Prod.mk.injEq] at h
    refine F.marks_eq_of_prefix_suffix k δ n m a ha (fun i hi => ?_) h.2
    have := congrFun h.1 ⟨i, hi⟩
    simpa using this
  have hgS : ∀ w, g w ∈ (Finset.univ : Finset (Fin a → Fin F.p)) ×ˢ Finset.univ.image M0 := by
    intro w
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr
      ⟨fun i => F.extendWord w (a + i), Finset.mem_univ _, ?_⟩⟩
    exact F.marks_congr k 0 1 fun i hi => by simp [extendWord, hi]
  have hcoarse := sum_digitDisc_le_of_factor ℓ (fun w : Fin n → Fin F.p =>
      F.marks k δ n m (F.extendWord w)) g hfg (fun w => ℓ ≤ F.expSum n (F.extendWord w))
    (fun w => F.offset n (F.extendWord w))
    (Finset.univ.image (fun w : Fin n → Fin F.p => F.marks k δ n m (F.extendWord w))) _ hgS
  refine (mul_le_mul_of_nonneg_left hcoarse (by positivity)).trans (le_of_eq ?_)
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pr _ => ?_
  have hℓ : 1 ≤ ℓ - F.expSum a (F.extendWord pr) := by have := hs pr; omega
  rw [F.oneDigitTV_eq_sum_digitDisc hq k (n - a) hℓ]
  simp_rw [g, F.digitDisc_prefix_piece hF han pr _ (hs pr)]
  rw [← mul_assoc]
  congr 1
  rw [← mul_inv, ← pow_add, show a + (n - a) = n by omega]

/-- Step 3 of Lemma 7 (the case `a = n`): with no letters left, `S = 0 < ℓ` and no digit is
moved. -/
theorem oneDigitTV_zero (hq : 0 < F.q) (k : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : F.oneDigitTV k 0 ℓ = 0 := by
  classical
  rw [F.oneDigitTV_eq_sum_digitDisc hq k 0 hℓ]
  have : ∀ μ : Marks F.p k, Finset.univ.filter (fun w : Fin 0 → Fin F.p =>
      F.marks k 0 0 1 (F.extendWord w) = μ ∧ ℓ ≤ F.expSum 0 (F.extendWord w)) = ∅ := by
    intro μ
    refine Finset.eq_empty_of_forall_notMem fun w hw => ?_
    have := (Finset.mem_filter.mp hw).2.2
    simp only [expSum, Finset.range_zero, Finset.sum_empty] at this
    omega
  simp only [this]
  simp [digitDisc]

/-- Lemma 7, Steps 2 and 3. The shifted sum also covers the endpoint
where the revealed exponent can reach half the number of retained digits. -/
theorem erasure_at_fraction (hF : F.Admissible) (k : ℕ) (h : F.OneDigitBound k)
    {δ : ℝ} (hδ : 0 < δ) (hfrac : 2 * δ * F.dstar ≤ 1) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      F.markedTV k δ n m ≤ C * (m : ℝ) ^ (-A) := by
  classical
  have hq : 0 < F.q := by have := hF.two_le_q; omega
  have hp0 : (0 : ℝ) < F.p := by exact_mod_cast (by have := F.hp; omega : 0 < F.p)
  intro A hA
  obtain ⟨C₀, hC₀⟩ := h (A + 2) (by linarith)
  set C₁ := max C₀ 0
  refine ⟨2 * 2 ^ A * (C₁ + 1), by positivity, fun n m hn hm => ?_⟩
  set a := min n ⌊δ * m⌋₊ with ha
  set L := max m (n * F.dstar)
  have han : a ≤ n := min_le_left _ _
  have hs2 : ∀ pr : Fin a → Fin F.p, 2 * F.expSum a (F.extendWord pr) ≤ m := by
    intro pr
    have h1 := F.expSum_le_mul_dstar a (F.extendWord pr)
    have h2 : (a : ℝ) ≤ δ * m :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
    have h3 : ((2 * (a * F.dstar) : ℕ) : ℝ) ≤ m := by
      push_cast
      calc
        _ ≤ 2 * (δ * m * F.dstar) := by gcongr
        _ = (2 * δ * F.dstar) * m := by ring
        _ ≤ 1 * (m : ℝ) := by gcongr
        _ = _ := one_mul _
    exact (Nat.mul_le_mul_left 2 h1).trans (Nat.cast_le.mp h3)
  -- Step 2: the cell sum and the telescoping over the levels `m + 1, …, L`
  set Mf := fun w : Fin n → Fin F.p => F.marks k δ n m (F.extendWord w)
  set Sx := fun w : Fin n → Fin F.p => F.expSum n (F.extendWord w)
  set Bx := fun w : Fin n → Fin F.p => F.offset n (F.extendWord w)
  set c₀ : ℝ := ((F.p : ℝ) ^ n)⁻¹
  set Mk := Finset.univ.image Mf
  have hMk : ∀ J, F.marks k δ n m J ∈ Mk := fun J => Finset.mem_image.mpr
    ⟨fun i => J i, Finset.mem_univ _,
      F.marks_congr k δ m fun i hi => F.extendWord_restrict J i hi⟩
  have hmL : m ≤ L := le_max_left _ _
  have hnL : n * F.dstar ≤ L := le_max_right _ _
  have step1 := F.markedTV_le_sum_cells hq hmL hnL Mk hMk
  simp_rw [F.markedLaw_real_cell hq hnL, F.refreshedLaw_real_cell hq hmL] at step1
  have htel : ∀ μ z, |cellMass F.q L L Mf Sx Bx c₀ μ z - cellMass F.q L m Mf Sx Bx c₀ μ z| ≤
      ∑ i ∈ Finset.range (L - m), |cellMass F.q L (m + i + 1) Mf Sx Bx c₀ μ z -
        cellMass F.q L (m + i) Mf Sx Bx c₀ μ z| := by
    intro μ z
    have := abs_sub_le_sum_steps (fun t => cellMass F.q L t Mf Sx Bx c₀ μ z) m (L - m)
    simp only [show m + (L - m) = L by omega] at this
    exact this
  have hlevel : ∀ i ∈ Finset.range (L - m), ∑ μ ∈ Mk, ∑ z ∈ Finset.range (F.q ^ L),
      |cellMass F.q L (m + i + 1) Mf Sx Bx c₀ μ z - cellMass F.q L (m + i) Mf Sx Bx c₀ μ z| ≤
      ∑ pr : Fin a → Fin F.p, ((F.p : ℝ) ^ a)⁻¹ *
        F.oneDigitTV k (n - a) (m + i + 1 - F.expSum a (F.extendWord pr)) := by
    intro i hi
    have hiL : m + i + 1 ≤ L := by have := Finset.mem_range.mp hi; omega
    have e : ∀ μ, ∑ z ∈ Finset.range (F.q ^ L),
        |cellMass F.q L (m + i + 1) Mf Sx Bx c₀ μ z - cellMass F.q L (m + i) Mf Sx Bx c₀ μ z| =
        c₀ * digitDisc F.q (m + i + 1) (Finset.univ.filter (fun w => Mf w = μ ∧
          m + i + 1 ≤ Sx w)) Bx := by
      intro μ
      have := sum_abs_cellMass_sub hq (by omega : 1 ≤ m + i + 1) hiL Mf Sx Bx
        (by positivity : (0 : ℝ) ≤ c₀) μ
      simpa only [show m + i + 1 - 1 = m + i by omega] using this
    rw [Finset.sum_congr rfl fun μ _ => e μ, ← Finset.mul_sum]
    exact F.digitDisc_marks_le_prefix_avg hF k ha.symm fun pr => by have := hs2 pr; omega
  -- the bound on each `Θ`
  have hTV : ∀ pr : Fin a → Fin F.p, ∀ i : ℕ,
      F.oneDigitTV k (n - a) (m + i + 1 - F.expSum a (F.extendWord pr)) ≤
        C₁ * (((m + i + 1 - F.expSum a (F.extendWord pr) : ℕ) : ℝ)) ^ (-(A + 2)) := by
    intro pr i
    have hℓ : 2 ≤ m + i + 1 - F.expSum a (F.extendWord pr) := by have := hs2 pr; omega
    rcases Nat.eq_zero_or_pos (n - a) with h0 | h0
    · rw [h0, F.oneDigitTV_zero hq k (by omega)]
      exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · exact (hC₀ _ _ h0 hℓ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  calc F.markedTV k δ n m
      ≤ ∑ μ ∈ Mk, ∑ z ∈ Finset.range (F.q ^ L),
          |cellMass F.q L L Mf Sx Bx c₀ μ z - cellMass F.q L m Mf Sx Bx c₀ μ z| := step1
    _ ≤ ∑ μ ∈ Mk, ∑ z ∈ Finset.range (F.q ^ L), ∑ i ∈ Finset.range (L - m),
          |cellMass F.q L (m + i + 1) Mf Sx Bx c₀ μ z - cellMass F.q L (m + i) Mf Sx Bx c₀ μ z| :=
        Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun z _ => htel μ z
    _ = ∑ i ∈ Finset.range (L - m), ∑ μ ∈ Mk, ∑ z ∈ Finset.range (F.q ^ L),
          |cellMass F.q L (m + i + 1) Mf Sx Bx c₀ μ z -
            cellMass F.q L (m + i) Mf Sx Bx c₀ μ z| := by
        rw [Finset.sum_congr rfl fun μ _ => Finset.sum_comm]
        exact Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.range (L - m), ∑ pr : Fin a → Fin F.p, ((F.p : ℝ) ^ a)⁻¹ *
          F.oneDigitTV k (n - a) (m + i + 1 - F.expSum a (F.extendWord pr)) :=
        Finset.sum_le_sum hlevel
    _ ≤ ∑ i ∈ Finset.range (L - m), ∑ pr : Fin a → Fin F.p, ((F.p : ℝ) ^ a)⁻¹ *
          (C₁ * (((m + i + 1 - F.expSum a (F.extendWord pr) : ℕ) : ℝ)) ^ (-(A + 2))) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun pr _ =>
          mul_le_mul_of_nonneg_left (hTV pr i) (by positivity)
    _ = ∑ pr : Fin a → Fin F.p, ((F.p : ℝ) ^ a)⁻¹ * C₁ * ∑ i ∈ Finset.range (L - m),
          (((m + i + 1 - F.expSum a (F.extendWord pr) : ℕ) : ℝ)) ^ (-(A + 2)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun pr _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ ∑ pr : Fin a → Fin F.p, ((F.p : ℝ) ^ a)⁻¹ * C₁ * (2 * 2 ^ A * (m : ℝ) ^ (-A)) :=
        Finset.sum_le_sum fun pr _ => mul_le_mul_of_nonneg_left
          (sum_rpow_shift_le hA hm (hs2 pr) _) (by positivity)
    _ = C₁ * (2 * 2 ^ A * (m : ℝ) ^ (-A)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        field_simp
    _ ≤ 2 * 2 ^ A * (C₁ + 1) * (m : ℝ) ^ (-A) := by
        have : 0 ≤ 2 * 2 ^ A * (m : ℝ) ^ (-A) := by positivity
        nlinarith

/-- Choose a single prefix fraction for all decay orders in (iii). -/
theorem uniform_erasure_of_oneDigitBound (hF : F.Admissible) (k : ℕ) (h : F.OneDigitBound k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      F.markedTV k δ n m ≤ C * (m : ℝ) ^ (-A) := by
  set D : ℝ := max 1 (F.dstar : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := le_max_left _ _
  refine ⟨1 / (4 * D), by positivity, F.erasure_at_fraction hF k h (by positivity) ?_⟩
  have hd : (F.dstar : ℝ) ≤ D := le_max_right _ _
  field_simp
  linarith

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
