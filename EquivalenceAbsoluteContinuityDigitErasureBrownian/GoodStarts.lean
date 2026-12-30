/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Guarded
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Hoeffding
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.LocalBound
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Skip

/-!
# Many good starts (Lemma 5)
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Finset

namespace Table

variable (F : Table)

/-! ## Bad pairs through the integer `N = z p^s` (Lemma 4(a)) -/

/-- The pair `(i, s)` is bad with the integer `N = z p^s`: the form of a bad pair used for the
triangles of Lemma 4(a). -/
def BadN (ε : ℝ) (lam : ℕ) (c : ℤ) (i s : ℕ) (N : ℤ) : Prop :=
  (F.p : ℤ) ^ s ∣ N ∧ (F.q : ℤ) ^ (lam - i) ∣ N - c ∧
    |(N : ℝ)| < ε * (F.p : ℝ) ^ s * (F.q : ℝ) ^ (lam - i)

/-- Lemma 4(a): a bad pair is the same as a pair with an integer `N`. -/
theorem badPair_iff_exists_badN {ε : ℝ} {lam : ℕ} {c : ℤ} {i s : ℕ} :
    F.badPair ε lam c i s ↔ ∃ N, F.BadN ε lam c i s N := by
  have hp : (0 : ℝ) < (F.p : ℝ) ^ s := pow_pos F.p_pos_real s
  constructor
  · rintro ⟨z, hz, hlt⟩
    refine ⟨z * (F.p : ℤ) ^ s, dvd_mul_left _ _, hz, ?_⟩
    push_cast
    rw [abs_mul, abs_of_pos hp]
    nlinarith
  · rintro ⟨N, ⟨w, rfl⟩, hd, hlt⟩
    refine ⟨w, by rwa [mul_comm], ?_⟩
    push_cast at hlt
    rw [abs_mul, abs_of_pos hp] at hlt
    nlinarith

/-- Two integers divisible by `p^a` and `q^b` and closer than `p^a q^b` coincide: the
uniqueness behind the disjointness of the triangles. -/
theorem eq_zero_of_pow_dvd (hF : F.Admissible) {a b : ℕ} {X : ℤ} (ha : (F.p : ℤ) ^ a ∣ X)
    (hb : (F.q : ℤ) ^ b ∣ X) (hX : |(X : ℝ)| < (F.p : ℝ) ^ a * (F.q : ℝ) ^ b) : X = 0 := by
  have hc : IsCoprime ((F.p : ℤ) ^ a) ((F.q : ℤ) ^ b) := by
    have := Nat.Coprime.pow a b hF.coprime
    rw [← Nat.isCoprime_iff_coprime] at this
    exact_mod_cast this
  have hd := hc.mul_dvd ha hb
  refine Int.eq_zero_of_abs_lt_dvd hd ?_
  have : ((|X| : ℤ) : ℝ) < (((F.p : ℤ) ^ a * (F.q : ℤ) ^ b : ℤ) : ℝ) := by
    push_cast; exact hX
  exact_mod_cast this

/-- Lemma 4(c) in the form used along the walk: two bad pairs `(i, s)`, `(i', s')` with
`i ≤ i' ≤ i + K` and `s ≤ s' ≤ s + K` have the same integer `N`. -/
theorem badN_eq_of_near (hF : F.Admissible) {ε : ℝ} {K lam i i' s s' : ℕ} {c N N' : ℤ}
    (hε : 2 * ε * (F.p : ℝ) ^ K * (F.q : ℝ) ^ K < 1) (h : F.BadN ε lam c i s N)
    (h' : F.BadN ε lam c i' s' N') (hii : i ≤ i') (hii' : i' ≤ i + K) (hi' : i' ≤ lam)
    (hss : s ≤ s') (hss' : s' ≤ s + K) : N = N' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have hp1 : (1 : ℝ) ≤ F.p := by have := F.hp; exact_mod_cast (by omega : 1 ≤ F.p)
  have hq1 : (1 : ℝ) ≤ F.q := by have := hF.two_le_q; exact_mod_cast (by omega : 1 ≤ F.q)
  have hε0 : 0 ≤ ε := by
    have := abs_nonneg (N : ℝ)
    by_contra hn
    push Not at hn
    have : ε * (F.p : ℝ) ^ s * (F.q : ℝ) ^ (lam - i) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn (by positivity)) (by positivity)
    linarith
  have hX := F.eq_zero_of_pow_dvd hF (a := s) (b := lam - i') (X := N - N')
    (dvd_sub h1 ((pow_dvd_pow _ hss).trans h1'))
    (by
      have := (pow_dvd_pow (F.q : ℤ) (by omega : lam - i' ≤ lam - i)).trans h2
      have h4 := dvd_sub this h2'
      rwa [sub_sub_sub_cancel_right] at h4)
    (by
      have e1 : (F.q : ℝ) ^ (lam - i) ≤ (F.q : ℝ) ^ (lam - i') * (F.q : ℝ) ^ K := by
        rw [← pow_add]; exact pow_le_pow_right₀ hq1 (by omega)
      have e2 : (F.p : ℝ) ^ s' ≤ (F.p : ℝ) ^ s * (F.p : ℝ) ^ K := by
        rw [← pow_add]; exact pow_le_pow_right₀ hp1 (by omega)
      have hK1 : (1 : ℝ) ≤ (F.p : ℝ) ^ K := one_le_pow₀ hp1
      have hK2 : (1 : ℝ) ≤ (F.q : ℝ) ^ K := one_le_pow₀ hq1
      have hA : 0 ≤ (F.p : ℝ) ^ s * (F.q : ℝ) ^ (lam - i') := by positivity
      push_cast
      calc |(N : ℝ) - N'| ≤ |(N : ℝ)| + |(N' : ℝ)| := abs_sub _ _
        _ < ε * (F.p : ℝ) ^ s * (F.q : ℝ) ^ (lam - i) +
            ε * (F.p : ℝ) ^ s' * (F.q : ℝ) ^ (lam - i') := add_lt_add h3 h3'
        _ ≤ ε * (F.p : ℝ) ^ s * ((F.q : ℝ) ^ (lam - i') * (F.q : ℝ) ^ K) +
            ε * ((F.p : ℝ) ^ s * (F.p : ℝ) ^ K) * (F.q : ℝ) ^ (lam - i') := by
          gcongr
        _ ≤ 2 * ε * (F.p : ℝ) ^ K * (F.q : ℝ) ^ K * ((F.p : ℝ) ^ s * (F.q : ℝ) ^ (lam - i')) := by
          nlinarith [mul_nonneg hε0 hA, mul_nonneg (mul_nonneg hε0 hA) (sub_nonneg.mpr hK1),
            mul_nonneg (mul_nonneg hε0 hA) (sub_nonneg.mpr hK2)]
        _ ≤ 1 * ((F.p : ℝ) ^ s * (F.q : ℝ) ^ (lam - i')) := by gcongr
        _ = _ := one_mul _)
  linarith

/-- A pair has at most one integer `N`: the triangles are disjoint (Lemma 4(a)). -/
theorem badN_unique (hF : F.Admissible) {ε : ℝ} {K lam i s : ℕ} {c N N' : ℤ}
    (hε : 2 * ε * (F.p : ℝ) ^ K * (F.q : ℝ) ^ K < 1) (hi : i ≤ lam)
    (h : F.BadN ε lam c i s N) (h' : F.BadN ε lam c i s N') : N = N' :=
  F.badN_eq_of_near hF hε h h' le_rfl (by omega) hi le_rfl (by omega)

/-- The integer of a bad pair with `i < λ` is nonzero, because `q ∤ c`. -/
theorem badN_ne_zero {ε : ℝ} {lam i s : ℕ} {c N : ℤ} (hc : ¬ (F.q : ℤ) ∣ c) (hi : i < lam)
    (h : F.BadN ε lam c i s N) : N ≠ 0 := by
  rintro rfl
  apply hc
  have := (dvd_pow_self (F.q : ℤ) (by omega : lam - i ≠ 0)).trans h.2.1
  simpa using this

/-! ## The top `H_N` and the left edge `b_N` of a triangle -/

theorem exists_not_pow_dvd {N : ℤ} (hN : N ≠ 0) : ∃ s, ¬ (F.p : ℤ) ^ (s + 1) ∣ N := by
  refine ⟨N.natAbs, fun h => ?_⟩
  have h1 := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
  have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr hN) h1
  have h3 : N.natAbs < 2 ^ N.natAbs := Nat.lt_two_pow_self
  have h4 : 2 ^ N.natAbs ≤ F.p ^ N.natAbs := Nat.pow_le_pow_left F.hp _
  have h5 : F.p ^ N.natAbs ≤ F.p ^ (N.natAbs + 1) :=
    Nat.pow_le_pow_right (by have := F.hp; omega) (by omega)
  omega

open Classical in
/-- `H_N = v_p(N)`: the top of the triangle of `N`. -/
noncomputable def topH (N : ℤ) : ℕ :=
  if h : ∃ s, ¬ (F.p : ℤ) ^ (s + 1) ∣ N then Nat.find h else 0

theorem pow_dvd_iff_le_topH {N : ℤ} (hN : N ≠ 0) (s : ℕ) :
    (F.p : ℤ) ^ s ∣ N ↔ s ≤ F.topH N := by
  classical
  have hex := F.exists_not_pow_dvd hN
  have ht : F.topH N = Nat.find hex := by unfold topH; simp only [hex, ↓reduceDIte]
  rw [ht]
  constructor
  · intro hs
    by_contra hlt
    push Not at hlt
    exact Nat.find_spec hex ((pow_dvd_pow _ (by omega)).trans hs)
  · intro hs
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · simp
    · have := Nat.find_min hex (show s - 1 < Nat.find hex by omega)
      push Not at this
      rwa [show s - 1 + 1 = s by omega] at this

open Classical in
/-- `b_N`: the least `i` with `q^{λ-i} ∣ N - c`, the left edge of the triangle of `N`. -/
noncomputable def corner (lam : ℕ) (c N : ℤ) : ℕ :=
  Nat.find (⟨lam, by simp⟩ : ∃ i, (F.q : ℤ) ^ (lam - i) ∣ N - c)

theorem dvd_iff_corner_le (lam : ℕ) (c N : ℤ) (i : ℕ) :
    (F.q : ℤ) ^ (lam - i) ∣ N - c ↔ F.corner lam c N ≤ i := by
  classical
  unfold corner
  constructor
  · intro h; exact Nat.find_min' _ h
  · intro h
    exact (pow_dvd_pow _ (by omega)).trans (Nat.find_spec (⟨lam, by simp⟩ :
      ∃ i, (F.q : ℤ) ^ (lam - i) ∣ N - c))

theorem corner_le (lam : ℕ) (c N : ℤ) : F.corner lam c N ≤ lam :=
  (F.dvd_iff_corner_le lam c N lam).mp (by simp)

end Table

/-! ## Nested grids (Step 1 of Lemma 5, counting) -/

/-- A finite set of naturals whose elements differ by at most `w` has at most `w + 1`
elements: used for the children of a cell that meet a block. -/
theorem card_le_of_forall_le_add (S : Finset ℕ) (w : ℕ)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → b ≤ a + w) : S.card ≤ w + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hsub : S ⊆ Finset.Icc (S.min' hne) (S.min' hne + w) := by
      intro b hb
      rw [Finset.mem_Icc]
      exact ⟨S.min'_le b hb, h _ (S.min'_mem hne) b hb (S.min'_le b hb)⟩
    calc S.card ≤ (Finset.Icc (S.min' hne) (S.min' hne + w)).card := Finset.card_le_card hsub
      _ = w + 1 := by rw [Nat.card_Icc]; omega

/-- Splitting a cell of mesh `R m` into its `R` children of mesh `m`. -/
theorem sum_Ico_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (A m : ℕ) :
    ∀ R : ℕ, ∑ x ∈ Finset.Ico A (A + R * m), f x =
      ∑ l ∈ Finset.range R, ∑ x ∈ Finset.Ico (A + l * m) (A + l * m + m), f x
  | 0 => by simp
  | R + 1 => by
    rw [Finset.sum_range_succ, ← sum_Ico_split f A m R,
      show A + (R + 1) * m = A + R * m + m by ring]
    exact (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm

open Classical in
/-- **Nested grids.** Let `B j ⊆ ℕ` be such that two points of `B j` within distance
`h R^{j+1}` are within `2 C h R^j`. For `θ ≥ 1` and every cell of mesh `h R^j`,
`Σ_x θ^{#{j' < j : x ∈ B j'}} ≤ (1 + (θ - 1)(2C+1)/R)^j · h R^j`. This is the descent through
the tree of cells in the counting step of Lemma 5. -/
theorem sum_pow_card_blocks_le (B : ℕ → Set ℕ) (h R C : ℕ) (hh : 0 < h) (hR : 2 * C + 1 ≤ R)
    (hB : ∀ j x x', x ∈ B j → x' ∈ B j → x ≤ x' → x' < x + h * R ^ (j + 1) →
      x' ≤ x + 2 * C * (h * R ^ j))
    (θ : ℝ) (hθ : 1 ≤ θ) :
    ∀ (j a : ℕ), ∑ x ∈ Finset.Ico (a * (h * R ^ j)) (a * (h * R ^ j) + h * R ^ j),
      θ ^ ((Finset.range j).filter fun j' => x ∈ B j').card ≤
        (1 + (θ - 1) * (2 * C + 1) / R) ^ j * (h * R ^ j : ℕ) := by
  have hR0 : 0 < R := by omega
  intro j
  induction j with
  | zero => intro a; simp
  | succ j ih =>
    intro a
    set m := h * R ^ j with hm
    have hm0 : 0 < m := by positivity
    have hsplit : a * (h * R ^ (j + 1)) = a * R * m := by rw [hm, pow_succ]; ring
    have hsz : h * R ^ (j + 1) = R * m := by rw [hm, pow_succ]; ring
    rw [hsplit, hsz, sum_Ico_split _ (a * R * m) m R]
    -- children meeting `B j`
    set Lm := (Finset.range R).filter fun l =>
      ∃ x ∈ Finset.Ico (a * R * m + l * m) (a * R * m + l * m + m), x ∈ B j with hLm
    have hcard : Lm.card ≤ 2 * C + 1 := by
      refine card_le_of_forall_le_add Lm (2 * C) fun l hl l' hl' hll => ?_
      rcases eq_or_lt_of_le hll with rfl | hlt
      · omega
      obtain ⟨-, x, hx, hxB⟩ := Finset.mem_filter.mp hl
      obtain ⟨hl'R, x', hx', hx'B⟩ := Finset.mem_filter.mp hl'
      rw [Finset.mem_Ico] at hx hx'
      rw [Finset.mem_range] at hl'R
      have hxx : x ≤ x' := by
        have : (l + 1) * m ≤ l' * m := Nat.mul_le_mul_right _ hlt
        nlinarith
      have hclose : x' < x + h * R ^ (j + 1) := by
        rw [hsz]
        have : l' * m + m ≤ R * m := by nlinarith
        omega
      have := hB j x x' hxB hx'B hxx hclose
      rw [← hm] at this
      by_contra hc
      push Not at hc
      have : (l + 2 * C + 1) * m ≤ l' * m := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hchild : ∀ l ∈ Finset.range R,
        ∑ x ∈ Finset.Ico (a * R * m + l * m) (a * R * m + l * m + m),
          θ ^ ((Finset.range (j + 1)).filter fun j' => x ∈ B j').card ≤
        (if l ∈ Lm then θ else 1) * ((1 + (θ - 1) * (2 * C + 1) / R) ^ j * (m : ℕ)) := by
      intro l hl
      have hIH := ih (a * R + l)
      rw [show (a * R + l) * m = a * R * m + l * m by ring] at hIH
      have hpt : ∀ x ∈ Finset.Ico (a * R * m + l * m) (a * R * m + l * m + m),
          θ ^ ((Finset.range (j + 1)).filter fun j' => x ∈ B j').card ≤
            (if l ∈ Lm then θ else 1) *
              θ ^ ((Finset.range j).filter fun j' => x ∈ B j').card := by
        intro x hx
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hxB : x ∈ B j
        · have hl' : l ∈ Lm := Finset.mem_filter.mpr ⟨hl, x, hx, hxB⟩
          simp only [hxB, hl', ↓reduceIte]
          rw [Finset.card_insert_of_notMem (by simp), pow_succ, mul_comm]
        · simp only [hxB, ↓reduceIte]
          split_ifs
          · exact le_mul_of_one_le_left (by positivity) hθ
          · rw [one_mul]
      calc _ ≤ ∑ x ∈ Finset.Ico (a * R * m + l * m) (a * R * m + l * m + m),
            (if l ∈ Lm then θ else 1) *
              θ ^ ((Finset.range j).filter fun j' => x ∈ B j').card := Finset.sum_le_sum hpt
        _ = (if l ∈ Lm then θ else 1) * ∑ x ∈ Finset.Ico (a * R * m + l * m)
              (a * R * m + l * m + m), θ ^ ((Finset.range j).filter fun j' => x ∈ B j').card :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ _ := by gcongr
    refine (Finset.sum_le_sum hchild).trans ?_
    rw [← Finset.sum_mul]
    have hsum : ∑ l ∈ Finset.range R, (if l ∈ Lm then θ else 1) =
        Lm.card * θ + (R - Lm.card : ℕ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        mul_one]
      have h1 : (Finset.range R).filter (fun l => l ∈ Lm) = Lm := by
        ext l; simp only [Finset.mem_filter, hLm, Finset.mem_range]; tauto
      have h2 := Finset.card_filter_add_card_filter_not
        (s := Finset.range R) (fun l => l ∈ Lm)
      rw [h1, Finset.card_range] at h2
      rw [h1, show ((Finset.range R).filter fun l => l ∉ Lm).card = R - Lm.card by omega]
    rw [hsum]
    have hLR : Lm.card ≤ R := by
      calc Lm.card ≤ (Finset.range R).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = R := Finset.card_range R
    have hRpos : (0 : ℝ) < R := by exact_mod_cast hR0
    have hβ : 0 ≤ (1 + (θ - 1) * (2 * C + 1) / R) ^ j * (m : ℝ) := by
      have : 0 ≤ (θ - 1) * (2 * C + 1) / R := by
        apply div_nonneg _ hRpos.le; nlinarith
      positivity
    have hcr : (Lm.card : ℝ) ≤ 2 * C + 1 := by exact_mod_cast hcard
    have key : (Lm.card * θ + ((R - Lm.card : ℕ) : ℝ)) ≤ R * (1 + (θ - 1) * (2 * C + 1) / R) := by
      rw [Nat.cast_sub hLR, mul_add, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ hRpos.ne']
      nlinarith
    calc (Lm.card * θ + ((R - Lm.card : ℕ) : ℝ)) *
          ((1 + (θ - 1) * (2 * C + 1) / R) ^ j * (m : ℝ))
        ≤ (R * (1 + (θ - 1) * (2 * C + 1) / R)) *
          ((1 + (θ - 1) * (2 * C + 1) / R) ^ j * (m : ℝ)) := by gcongr
      _ = (1 + (θ - 1) * (2 * C + 1) / R) ^ (j + 1) * ((R * m : ℕ) : ℝ) := by
          push_cast; ring


open Classical in
/-- **Counting step of Lemma 5.** Under the hypothesis of `sum_pow_card_blocks_le` with
`R ≥ 16 (2C+1)`, among `w` consecutive integers at most `(w + 2 h R^J) 2^{-J}` lie in at least
half of the sets `B 0, …, B (J-1)`. -/
theorem card_many_blocks_le (B : ℕ → Set ℕ) (h R C : ℕ) (hh : 0 < h)
    (hR : 16 * (2 * C + 1) ≤ R)
    (hB : ∀ j x x', x ∈ B j → x' ∈ B j → x ≤ x' → x' < x + h * R ^ (j + 1) →
      x' ≤ x + 2 * C * (h * R ^ j))
    (J lo w : ℕ) :
    (((Finset.Ico lo (lo + w)).filter fun x =>
      J ≤ 2 * ((Finset.range J).filter fun j' => x ∈ B j').card).card : ℝ) ≤
      (w + 2 * (h * R ^ J : ℕ)) * (1 / 2) ^ J := by
  set cs := h * R ^ J with hcs
  have hR0 : 0 < R := by omega
  have hcs0 : 0 < cs := by positivity
  set P : ℕ → Prop := fun x => J ≤ 2 * ((Finset.range J).filter fun j' => x ∈ B j').card
  have hC : (0 : ℝ) < 2 * C + 1 := by positivity
  have hRr : (16 : ℝ) * (2 * C + 1) ≤ R := by exact_mod_cast hR
  set Θ : ℝ := R / (2 * C + 1) with hΘ
  have hΘ16 : 16 ≤ Θ := by rw [hΘ, le_div_iff₀ hC]; linarith
  have hsq : 4 ≤ Real.sqrt Θ := by
    rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hΘ16
  have hcell : ∀ a, ((((Finset.Ico (a * cs) (a * cs + cs)).filter P).card : ℝ)) ≤
      (1 / 2) ^ J * cs := by
    intro a
    have hsum := sum_pow_card_blocks_le B h R C hh (by omega) hB Θ (by linarith) J a
    rw [← hcs] at hsum
    have hβ : 1 + (Θ - 1) * (2 * C + 1) / R ≤ 2 := by
      rw [hΘ, sub_mul, div_mul_cancel₀ _ hC.ne', one_mul]
      have hRp : (0 : ℝ) < R := by exact_mod_cast hR0
      rw [sub_div, div_self hRp.ne']
      have : 0 ≤ (2 * (C : ℝ) + 1) / R := by positivity
      linarith
    have hβ0 : 0 ≤ 1 + (Θ - 1) * (2 * C + 1) / R := by
      have : 0 ≤ (Θ - 1) * (2 * C + 1) / R := by
        apply div_nonneg _ (by positivity); nlinarith
      linarith
    have hlow : (((Finset.Ico (a * cs) (a * cs + cs)).filter P).card : ℝ) *
        Real.sqrt Θ ^ J ≤ ∑ x ∈ Finset.Ico (a * cs) (a * cs + cs),
          Θ ^ ((Finset.range J).filter fun j' => x ∈ B j').card := by
      rw [← Finset.sum_filter_add_sum_filter_not _ P]
      have h0 : 0 ≤ ∑ x ∈ (Finset.Ico (a * cs) (a * cs + cs)).filter (fun x => ¬ P x),
          Θ ^ ((Finset.range J).filter fun j' => x ∈ B j').card :=
        Finset.sum_nonneg fun _ _ => by positivity
      have h1 : (((Finset.Ico (a * cs) (a * cs + cs)).filter P).card : ℝ) *
          Real.sqrt Θ ^ J ≤ ∑ x ∈ (Finset.Ico (a * cs) (a * cs + cs)).filter P,
            Θ ^ ((Finset.range J).filter fun j' => x ∈ B j').card := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun x hx => ?_
        have hPx : J ≤ 2 * _ := (Finset.mem_filter.mp hx).2
        calc Real.sqrt Θ ^ J ≤ Real.sqrt Θ ^ (2 * ((Finset.range J).filter
              fun j' => x ∈ B j').card) := pow_le_pow_right₀ (by linarith) hPx
          _ = _ := by rw [pow_mul, Real.sq_sqrt (by linarith)]
      linarith
    have hpos : 0 < Real.sqrt Θ ^ J := by positivity
    have : (((Finset.Ico (a * cs) (a * cs + cs)).filter P).card : ℝ) * Real.sqrt Θ ^ J ≤
        2 ^ J * cs := by
      refine hlow.trans (hsum.trans ?_)
      gcongr
    have h2 : (2 : ℝ) ^ J ≤ (1 / 2) ^ J * Real.sqrt Θ ^ J := by
      rw [← mul_pow]; gcongr; linarith
    have hcsr : (0 : ℝ) ≤ cs := by positivity
    nlinarith
  -- covering the window by cells
  set A := lo / cs
  set Bq := (lo + w) / cs
  have hsub : (Finset.Ico lo (lo + w)).filter P ⊆
      (Finset.Ico A (Bq + 1)).biUnion fun a => (Finset.Ico (a * cs) (a * cs + cs)).filter P := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_Ico] at hx1
    rw [Finset.mem_biUnion]
    refine ⟨x / cs, ?_, Finset.mem_filter.mpr ⟨?_, hx2⟩⟩
    · rw [Finset.mem_Ico]
      exact ⟨Nat.div_le_div_right hx1.1, Nat.lt_succ_of_le (Nat.div_le_div_right hx1.2.le)⟩
    · rw [Finset.mem_Ico]
      exact ⟨Nat.div_mul_le_self x cs, by
        have := Nat.lt_div_mul_add (a := x) hcs0; linarith⟩
  have hcount : ((Bq + 1 - A : ℕ) : ℝ) * cs ≤ w + 2 * cs := by
    have e1 : Bq * cs ≤ lo + w := Nat.div_mul_le_self _ _
    have e2 : lo < A * cs + cs := Nat.lt_div_mul_add hcs0
    have e3 : A ≤ Bq + 1 := by
      have : A ≤ Bq := Nat.div_le_div_right (by omega)
      omega
    have : (Bq + 1 - A) * cs ≤ w + 2 * cs := by
      have : (Bq + 1 - A) * cs + A * cs = Bq * cs + cs := by
        rw [← add_mul, Nat.sub_add_cancel e3, add_mul, one_mul]
      omega
    exact_mod_cast this
  calc (((Finset.Ico lo (lo + w)).filter P).card : ℝ)
      ≤ (((Finset.Ico A (Bq + 1)).biUnion fun a =>
          (Finset.Ico (a * cs) (a * cs + cs)).filter P).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ a ∈ Finset.Ico A (Bq + 1),
          ((((Finset.Ico (a * cs) (a * cs + cs)).filter P).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ a ∈ Finset.Ico A (Bq + 1), (1 / 2 : ℝ) ^ J * cs := Finset.sum_le_sum fun a _ => hcell a
    _ = ((Bq + 1 - A : ℕ) : ℝ) * cs * (1 / 2) ^ J := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    _ ≤ (w + 2 * cs) * (1 / 2) ^ J := by gcongr

open Classical in
/-- **Runs.** If consecutive bad starts always carry the same value of `f`, then among `n`
consecutive starts the bad ones carry at most one more value than there are good starts: a run
of bad starts lies in one triangle (Lemma 4(c)). -/
theorem card_image_bad_le (good : ℕ → Prop) (f : ℕ → ℤ) (a n₀ : ℕ)
    (hrun : ∀ l, a ≤ l → l + 1 < a + n₀ → ¬ good l → ¬ good (l + 1) → f l = f (l + 1)) :
    (((Finset.Ico a (a + n₀)).filter fun l => ¬ good l).image f).card ≤
      ((Finset.Ico a (a + n₀)).filter good).card + 1 := by
  suffices H : ∀ n ≤ n₀, (((Finset.Ico a (a + n)).filter fun l => ¬ good l).image f).card ≤
      ((Finset.Ico a (a + n)).filter good).card + 1 ∧
      (0 < n → good (a + n - 1) →
        (((Finset.Ico a (a + n)).filter fun l => ¬ good l).image f).card ≤
          ((Finset.Ico a (a + n)).filter good).card) from (H n₀ le_rfl).1
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hI : Finset.Ico a (a + (n + 1)) = insert (a + n) (Finset.Ico a (a + n)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : a + n ∉ Finset.Ico a (a + n) := by simp
    rw [hI, Finset.filter_insert, Finset.filter_insert]
    by_cases hg : good (a + n)
    · simp only [hg, not_true_eq_false, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [hnot])]
      exact ⟨by omega, fun _ _ => by omega⟩
    · simp only [hg, not_false_eq_true, ↓reduceIte]
      refine ⟨?_, fun _ h => absurd (by simpa using h) hg⟩
      rw [Finset.image_insert]
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      by_cases hprev : good (a + n - 1)
      · exact (Finset.card_insert_le _ _).trans (by have := ih2 hpos hprev; omega)
      · have h1 := hrun (a + n - 1) (by omega) (by omega) hprev
          (by rwa [show a + n - 1 + 1 = a + n by omega])
        rw [show a + n - 1 + 1 = a + n by omega] at h1
        have hf : f (a + n) = f (a + n - 1) := h1.symm
        rw [Finset.insert_eq_of_mem]
        · exact ih1
        · rw [hf]
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨by simp [Finset.mem_Ico]; omega, hprev⟩)


namespace Table

variable (F : Table)

/-! ## The geometry after a deep triangle (Step 1 of Lemma 5) -/

theorem eps_pos_of_badN {ε : ℝ} {lam : ℕ} {c : ℤ} {i s : ℕ} {N : ℤ}
    (h : F.BadN ε lam c i s N) : 0 < ε := by
  by_contra hn
  push Not at hn
  have : ε * (F.p : ℝ) ^ s * (F.q : ℝ) ^ (lam - i) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn (by positivity))
      (by positivity)
  linarith [abs_nonneg (N : ℝ), h.2.2]

/-- Lemma 4(b) in the form `p^{H_N - s₀} < ε q^{λ - i₀}`, with `s₀ ≤ H_N`. -/
theorem pow_topH_lt {ε : ℝ} {lam : ℕ} {c : ℤ} {i₀ s₀ : ℕ} {N : ℤ} (hN : N ≠ 0)
    (h : F.BadN ε lam c i₀ s₀ N) :
    (F.p : ℝ) ^ (F.topH N - s₀) < ε * (F.q : ℝ) ^ (lam - i₀) ∧ s₀ ≤ F.topH N := by
  have hs₀ : s₀ ≤ F.topH N := (F.pow_dvd_iff_le_topH hN s₀).mp h.1
  have hH : (F.p : ℤ) ^ (F.topH N) ∣ N := (F.pow_dvd_iff_le_topH hN _).mpr le_rfl
  have h1 : (F.p : ℝ) ^ (F.topH N) ≤ |(N : ℝ)| := by
    have := Int.le_of_dvd (abs_pos.mpr hN) ((dvd_abs _ _).mpr hH)
    have : (((F.p : ℤ) ^ (F.topH N) : ℤ) : ℝ) ≤ ((|N| : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  have h2 := h.2.2
  rw [show F.topH N = (F.topH N - s₀) + s₀ by omega, pow_add] at h1
  have hp : 0 < (F.p : ℝ) ^ s₀ := pow_pos F.p_pos_real _
  refine ⟨?_, hs₀⟩
  have : (F.p : ℝ) ^ (F.topH N - s₀) * (F.p : ℝ) ^ s₀ <
      (ε * (F.q : ℝ) ^ (lam - i₀)) * (F.p : ℝ) ^ s₀ := by
    calc _ ≤ |(N : ℝ)| := h1
      _ < _ := h2
      _ = _ := by ring
  exact lt_of_mul_lt_mul_right this hp.le

/-- The section `{(i, H_N) : i₀ ≤ i, q^{i - i₀} ≤ p^{H_N - s₀}}` of the triangle of a bad
pair `(i₀, s₀)` (Step 1 of Lemma 5, before (2.2)). -/
theorem badN_section {ε : ℝ} {lam : ℕ} {c : ℤ} {i₀ s₀ : ℕ} {N : ℤ} (hN : N ≠ 0)
    (h : F.BadN ε lam c i₀ s₀ N) {i : ℕ} (hi : i₀ ≤ i) (hil : i ≤ lam)
    (hq : (F.q : ℝ) ^ (i - i₀) ≤ (F.p : ℝ) ^ (F.topH N - s₀)) :
    F.BadN ε lam c i (F.topH N) N := by
  obtain ⟨-, hs₀⟩ := F.pow_topH_lt hN h
  refine ⟨(F.pow_dvd_iff_le_topH hN _).mpr le_rfl, (pow_dvd_pow _ (by omega)).trans h.2.1, ?_⟩
  have hε := (F.eps_pos_of_badN h).le
  have hq0 : (0 : ℝ) ≤ F.q := Nat.cast_nonneg _
  calc |(N : ℝ)| < ε * (F.p : ℝ) ^ s₀ * (F.q : ℝ) ^ (lam - i₀) := h.2.2
    _ = ε * (F.p : ℝ) ^ s₀ * (F.q : ℝ) ^ (lam - i) * (F.q : ℝ) ^ (i - i₀) := by
        rw [mul_assoc _ ((F.q : ℝ) ^ (lam - i)), ← pow_add,
          show lam - i + (i - i₀) = lam - i₀ by omega]
    _ ≤ ε * (F.p : ℝ) ^ s₀ * (F.q : ℝ) ^ (lam - i) * (F.p : ℝ) ^ (F.topH N - s₀) := by
        gcongr
    _ = ε * (F.p : ℝ) ^ (F.topH N) * (F.q : ℝ) ^ (lam - i) := by
        rw [show F.topH N = s₀ + (F.topH N - s₀) by omega, pow_add]
        rw [show s₀ + (F.topH N - s₀) - s₀ = F.topH N - s₀ by omega]
        ring

/-- **(2.2).** Let `(i₀, s₀)` be bad with `N` and `H = H_N`, and let the exit point `x` satisfy
`i₀ + C₁ d ≤ x` and `q^{x + C₁ d - i₀} ≤ p^{H - s₀}`. If an inspected point `(i', s')` with
`x ≤ i' ≤ x + C₁ d` and `H < s' ≤ H + 2d` is bad with `N'`, then the left edge `b'` of the
triangle of `N'` is within `C₁ d` of `x` and its lower corner lies between the heights `H` and
`H + 2d` (here `p² ≤ q^{C₁}`). -/
theorem inspect_corner (hF : F.Admissible) {ε : ℝ} {K lam : ℕ} {c : ℤ}
    (hε : 2 * ε * (F.p : ℝ) ^ K * (F.q : ℝ) ^ K < 1) (hc : ¬ (F.q : ℤ) ∣ c)
    {i₀ s₀ : ℕ} {N : ℤ} (hN : F.BadN ε lam c i₀ s₀ N) (hi₀ : i₀ < lam)
    {C₁ d x i' s' : ℕ} {N' : ℤ} (hC₁ : (F.p : ℝ) ^ 2 ≤ (F.q : ℝ) ^ C₁)
    (hx1 : i₀ + C₁ * d ≤ x) (hx2 : (F.q : ℝ) ^ (x + C₁ * d - i₀) ≤ (F.p : ℝ) ^ (F.topH N - s₀))
    (hi'1 : x ≤ i') (hi'2 : i' ≤ x + C₁ * d) (hs'1 : F.topH N < s')
    (hs'2 : s' ≤ F.topH N + 2 * d) (h' : F.BadN ε lam c i' s' N') (hi'l : i' < lam) :
    x ≤ F.corner lam c N' + C₁ * d ∧ F.corner lam c N' ≤ x + C₁ * d ∧
      ε * (F.p : ℝ) ^ (F.topH N) * (F.q : ℝ) ^ (lam - F.corner lam c N') ≤ |(N' : ℝ)| ∧
      |(N' : ℝ)| < ε * (F.p : ℝ) ^ (F.topH N + 2 * d) *
        (F.q : ℝ) ^ (lam - F.corner lam c N') := by
  have hN0 : N ≠ 0 := F.badN_ne_zero hc hi₀ hN
  set H := F.topH N with hHdef
  set b' := F.corner lam c N' with hb'def
  have hεpos := F.eps_pos_of_badN hN
  have hp1 : (1 : ℝ) ≤ F.p := by have := F.hp; exact_mod_cast (by omega : 1 ≤ F.p)
  have hq1 : (1 : ℝ) < F.q := by have := hF.two_le_q; exact_mod_cast (by omega : 1 < F.q)
  have hpH : (F.p : ℤ) ^ H ∣ N' := (pow_dvd_pow _ hs'1.le).trans h'.1
  have hb'i : b' ≤ i' := (F.dvd_iff_corner_le lam c N' i').mp h'.2.1
  have hne : ∀ i, i ≤ lam → F.BadN ε lam c i H N → F.BadN ε lam c i H N' → False := by
    intro i hil h1 h2
    have he := F.badN_unique hF hε hil h1 h2
    have : (F.p : ℤ) ^ s' ∣ N := he ▸ h'.1
    have := (F.pow_dvd_iff_le_topH hN0 s').mp this
    omega
  have hsizeup : ∀ i, i ≤ i' → i' ≤ i + C₁ * d →
      |(N' : ℝ)| < ε * (F.p : ℝ) ^ H * (F.q : ℝ) ^ (lam - i) * (F.q : ℝ) ^ (C₁ * d - (i' - i))
        → True := fun _ _ _ _ => trivial
  clear hsizeup
  -- `p^{s'} ≤ p^H q^{C₁ d}`
  have hps : (F.p : ℝ) ^ s' ≤ (F.p : ℝ) ^ H * (F.q : ℝ) ^ (C₁ * d) := by
    calc (F.p : ℝ) ^ s' ≤ (F.p : ℝ) ^ (H + 2 * d) := pow_le_pow_right₀ hp1 hs'2
      _ = (F.p : ℝ) ^ H * ((F.p : ℝ) ^ 2) ^ d := by rw [pow_add, pow_mul]
      _ ≤ (F.p : ℝ) ^ H * ((F.q : ℝ) ^ C₁) ^ d := by gcongr
      _ = _ := by rw [← pow_mul]
  have hsec : ∀ i, i₀ ≤ i → i ≤ x + C₁ * d → i ≤ lam → F.BadN ε lam c i H N := by
    intro i hi1 hi2 hil
    refine F.badN_section hN0 hN hi1 hil (le_trans ?_ hx2)
    exact pow_le_pow_right₀ hq1.le (by omega)
  have h2 : x ≤ b' + C₁ * d := by
    by_contra hlt
    push Not at hlt
    set i₁ := x - C₁ * d
    have hlam : i₁ ≤ lam := by omega
    refine hne i₁ hlam (hsec i₁ (by omega) (by omega) hlam) ⟨hpH,
      (F.dvd_iff_corner_le lam c N' i₁).mpr (by omega), ?_⟩
    calc |(N' : ℝ)| < ε * (F.p : ℝ) ^ s' * (F.q : ℝ) ^ (lam - i') := h'.2.2
      _ ≤ ε * ((F.p : ℝ) ^ H * (F.q : ℝ) ^ (C₁ * d)) * (F.q : ℝ) ^ (lam - i') := by gcongr
      _ = ε * (F.p : ℝ) ^ H * ((F.q : ℝ) ^ (lam - i') * (F.q : ℝ) ^ (C₁ * d)) := by ring
      _ ≤ ε * (F.p : ℝ) ^ H * (F.q : ℝ) ^ (lam - i₁) := by
          gcongr
          rw [← pow_add]; exact pow_le_pow_right₀ hq1.le (by omega)
  have hlt0 := (F.pow_topH_lt hN0 hN).1
  have hεlt : ε < 1 := by
    have : (1 : ℝ) ≤ (F.p : ℝ) ^ K * (F.q : ℝ) ^ K :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) (one_le_pow₀ hq1.le)
    nlinarith
  refine ⟨h2, by omega, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hbl : b' ≤ lam := F.corner_le lam c N'
    exact hne b' hbl (hsec b' (by omega) (by omega) hbl)
      ⟨hpH, (F.dvd_iff_corner_le lam c N' b').mpr le_rfl, hlt⟩
  · calc |(N' : ℝ)| < ε * (F.p : ℝ) ^ s' * (F.q : ℝ) ^ (lam - i') := h'.2.2
      _ ≤ ε * (F.p : ℝ) ^ (H + 2 * d) * (F.q : ℝ) ^ (lam - b') :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp1 hs'2) hεpos.le)
            (pow_le_pow_right₀ hq1.le (by omega)) (by positivity) (by positivity)

/-- A left edge `b` of a triangle whose lower corner lies between the heights `H` and `H + 2d`
and whose top is at least `H + (M+2) d`: the set `𝔈_d` of Step 1 of Lemma 5. -/
def IsBig (ε : ℝ) (lam : ℕ) (c : ℤ) (H M d b : ℕ) : Prop :=
  ∃ N : ℤ, F.corner lam c N = b ∧ b < lam ∧
    ε * (F.p : ℝ) ^ H * (F.q : ℝ) ^ (lam - b) ≤ |(N : ℝ)| ∧
    |(N : ℝ)| < ε * (F.p : ℝ) ^ (H + 2 * d) * (F.q : ℝ) ^ (lam - b) ∧
    (F.p : ℤ) ^ (H + (M + 2) * d) ∣ N

/-- `x` lies in the block `ℬ_d`: within `C₁ d` of a point of `𝔈_d`. -/
def InBlock (ε : ℝ) (lam : ℕ) (c : ℤ) (H M C₁ d x : ℕ) : Prop :=
  ∃ b, F.IsBig ε lam c H M d b ∧ b ≤ x + C₁ * d ∧ x ≤ b + C₁ * d

/-- Two distinct points `b₁ < b₂` of `𝔈_d` satisfy `q^{b₂ - b₁} > p^{M d}`: big triangles are
sparse (Step 1 of Lemma 5). -/
theorem isBig_sep (hF : F.Admissible) {ε : ℝ} {K lam : ℕ} {c : ℤ}
    (hε : 2 * ε * (F.p : ℝ) ^ K * (F.q : ℝ) ^ K < 1) (hε0 : 0 < ε) {H M d b₁ b₂ : ℕ}
    (h₁ : F.IsBig ε lam c H M d b₁) (h₂ : F.IsBig ε lam c H M d b₂) (hb : b₁ < b₂) :
    (F.p : ℝ) ^ (M * d) < (F.q : ℝ) ^ (b₂ - b₁) := by
  by_contra hle
  push Not at hle
  obtain ⟨N₁, hc₁, hb₁, -, hN₁, hd₁⟩ := h₁
  obtain ⟨N₂, hc₂, hb₂, -, hN₂, hd₂⟩ := h₂
  have hp1 : (1 : ℝ) ≤ F.p := by have := F.hp; exact_mod_cast (by omega : 1 ≤ F.p)
  set s := H + (M + 2) * d
  have hs : H + 2 * d ≤ s := by show H + 2 * d ≤ H + (M + 2) * d; nlinarith
  have B2 : F.BadN ε lam c b₂ s N₂ := ⟨hd₂, (F.dvd_iff_corner_le lam c N₂ b₂).mpr hc₂.le,
    lt_of_lt_of_le hN₂ (by gcongr)⟩
  have B1 : F.BadN ε lam c b₂ s N₁ := by
    refine ⟨hd₁, (F.dvd_iff_corner_le lam c N₁ b₂).mpr (by omega), ?_⟩
    calc |(N₁ : ℝ)| < ε * (F.p : ℝ) ^ (H + 2 * d) * (F.q : ℝ) ^ (lam - b₁) := hN₁
      _ = ε * (F.p : ℝ) ^ (H + 2 * d) * (F.q : ℝ) ^ (lam - b₂) * (F.q : ℝ) ^ (b₂ - b₁) := by
          rw [mul_assoc _ ((F.q : ℝ) ^ (lam - b₂)), ← pow_add,
            show lam - b₂ + (b₂ - b₁) = lam - b₁ by omega]
      _ ≤ ε * (F.p : ℝ) ^ (H + 2 * d) * (F.q : ℝ) ^ (lam - b₂) * (F.p : ℝ) ^ (M * d) := by
          gcongr
      _ = ε * (F.p : ℝ) ^ s * (F.q : ℝ) ^ (lam - b₂) := by
          rw [show s = H + 2 * d + M * d by ring, pow_add]; ring
  have := F.badN_unique hF hε hb₂.le B1 B2
  subst this
  omega

/-- Two points of `ℬ_d` closer than `R d` are within `2 C₁ d`, if `q^{R + 2C₁} ≤ p^M`: the
hypothesis of the nested-grid count. -/
theorem inBlock_close (hF : F.Admissible) {ε : ℝ} {K lam : ℕ} {c : ℤ}
    (hε : 2 * ε * (F.p : ℝ) ^ K * (F.q : ℝ) ^ K < 1) (hε0 : 0 < ε) {H M C₁ R d x x' : ℕ}
    (hM : (F.q : ℝ) ^ (R + 2 * C₁) ≤ (F.p : ℝ) ^ M)
    (hx : F.InBlock ε lam c H M C₁ d x) (hx' : F.InBlock ε lam c H M C₁ d x') (hxx : x ≤ x')
    (hclose : x' < x + R * d) : x' ≤ x + 2 * C₁ * d := by
  obtain ⟨b, hb, hb1, hb2⟩ := hx
  obtain ⟨b', hb', hb'1, hb'2⟩ := hx'
  have hq1 : (1 : ℝ) ≤ F.q := by have := hF.two_le_q; exact_mod_cast (by omega : 1 ≤ F.q)
  have key : ∀ u, u ≤ (R + 2 * C₁) * d → (F.q : ℝ) ^ u ≤ (F.p : ℝ) ^ (M * d) := by
    intro u hu
    calc (F.q : ℝ) ^ u ≤ (F.q : ℝ) ^ ((R + 2 * C₁) * d) := pow_le_pow_right₀ hq1 hu
      _ = ((F.q : ℝ) ^ (R + 2 * C₁)) ^ d := pow_mul _ _ _
      _ ≤ ((F.p : ℝ) ^ M) ^ d := by gcongr
      _ = _ := (pow_mul _ _ _).symm
  have e1 : (R + 2 * C₁) * d = R * d + 2 * (C₁ * d) := by ring
  have e2 : 2 * C₁ * d = 2 * (C₁ * d) := by ring
  rcases lt_trichotomy b b' with hlt | rfl | hlt
  · have := F.isBig_sep hF hε hε0 hb hb' hlt
    have := key (b' - b) (by omega)
    linarith
  · omega
  · have := F.isBig_sep hF hε hε0 hb' hb hlt
    have := key (b - b') (by omega)
    linarith


/-! ## Good starts after a deep triangle (Step 1 of Lemma 5) -/

theorem expSum_le_of_le {m n : ℕ} (hmn : m ≤ n) (J : ℕ → Fin F.p) :
    F.expSum m J ≤ F.expSum n J :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

theorem expSum_add_le (m n : ℕ) (J : ℕ → Fin F.p) :
    F.expSum (m + n) J ≤ F.expSum m J + n * F.dstar := by
  unfold expSum
  rw [Finset.sum_range_add]
  have : ∑ x ∈ Finset.range n, F.d (J (m + x)) ≤ n * F.dstar := by
    have := Finset.sum_le_card_nsmul (Finset.range n) (fun x => F.d (J (m + x))) F.dstar
      (fun x _ => Finset.le_sup (f := F.d) (Finset.mem_univ _))
    simpa using this
  omega

/-- The start at the grid index `l` (time `h l`) is good: `S_{hl} < λ` and `(S_{hl}, hl + h)` is
not bad. -/
def GoodAt (ε : ℝ) (lam : ℕ) (c : ℤ) (h : ℕ) (J : ℕ → Fin F.p) (l : ℕ) : Prop :=
  F.expSum (h * l) J < lam ∧ ¬ F.badPair ε lam c (F.expSum (h * l) J) (h * l + h)

open Classical in
/-- The integer `N` of a bad pair `(i, s)` (its triangle), and `0` for a good pair. -/
noncomputable def triOf (ε : ℝ) (lam : ℕ) (c : ℤ) (i s : ℕ) : ℤ :=
  if hb : ∃ N, F.BadN ε lam c i s N then hb.choose else 0

/-- The integer `N` of the start at the grid index `l`, if it is bad (its triangle). -/
noncomputable def triAt (ε : ℝ) (lam : ℕ) (c : ℤ) (h : ℕ) (J : ℕ → Fin F.p) (l : ℕ) : ℤ :=
  F.triOf ε lam c (F.expSum (h * l) J) (h * l + h)

theorem triAt_spec {ε : ℝ} {lam : ℕ} {c : ℤ} {h : ℕ} {J : ℕ → Fin F.p} {l : ℕ}
    (hb : F.badPair ε lam c (F.expSum (h * l) J) (h * l + h)) :
    F.BadN ε lam c (F.expSum (h * l) J) (h * l + h) (F.triAt ε lam c h J l) := by
  classical
  have hb' := F.badPair_iff_exists_badN.mp hb
  unfold triAt triOf
  simp only [hb', ↓reduceDIte]
  exact hb'.choose_spec

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Step 1 of Lemma 5, deterministic part.** Let the start at the grid index `m₀` be bad with
`N`, `H = H_N`, `D = H - s₀` (`s₀ = h m₀ + h`), and let `x = S_{h m₁}` with `m₁ = m₀ + ⌊D/h⌋ + 1`
(the first start above the top). Inspect the starts `m₁ + R^j`, `j < J`. If `x` lies well inside
the section of the triangle and lies in fewer than half of the blocks `ℬ_{hR^j}`, then the window
of the `R^J` starts after `m₁` contains `g` good starts with `J ≤ 2((L₀+1) g + L₀)`. -/
theorem trial_count (hF : F.Admissible) {ε : ℝ} {K lam : ℕ} {c : ℤ}
    (hε : 2 * ε * (F.p : ℝ) ^ K * (F.q : ℝ) ^ K < 1) (hc : ¬ (F.q : ℤ) ∣ c)
    {h : ℕ} (hh : 0 < h) (hKh : h ≤ K) (hKd : h * F.dstar ≤ K)
    {R C₁ M L₀ Jn : ℕ} (hR : 2 ≤ R) (hC₁ : (F.p : ℝ) ^ 2 ≤ (F.q : ℝ) ^ C₁)
    (hC₁d : F.dstar ≤ C₁) (hL₀ : M + 2 ≤ R ^ L₀) (hL₀1 : 1 ≤ L₀)
    (J : ℕ → Fin F.p) {m₀ : ℕ} {N : ℤ}
    (hbad : F.BadN ε lam c (F.expSum (h * m₀) J) (h * m₀ + h) N)
    (hlt : F.expSum (h * m₀) J < lam)
    {H D m₁ x : ℕ} (hH : H = F.topH N) (hD : D = H - (h * m₀ + h)) (hm₁ : m₁ = m₀ + (D / h + 1))
    (hx : x = F.expSum (h * m₁) J)
    (hx1 : F.expSum (h * m₀) J + C₁ * (h * R ^ Jn) ≤ x)
    (hx2 : (F.q : ℝ) ^ (x + C₁ * (h * R ^ Jn) - F.expSum (h * m₀) J) ≤ (F.p : ℝ) ^ D)
    (hout : 2 * ((Finset.range Jn).filter fun j =>
      F.InBlock ε lam c H M C₁ (h * R ^ j) x).card < Jn) :
    Jn ≤ 2 * ((L₀ + 1) * ((Finset.Ico (m₁ + 1) (m₁ + 1 + R ^ Jn)).filter
      (F.GoodAt ε lam c h J)).card + L₀) := by
  set i₀ := F.expSum (h * m₀) J with hi₀
  have hN0 : N ≠ 0 := F.badN_ne_zero hc hlt hbad
  obtain ⟨hlt0, hs₀⟩ := F.pow_topH_lt hN0 hbad
  have hεpos := F.eps_pos_of_badN hbad
  have hp1 : (1 : ℝ) ≤ F.p := by have := F.hp; exact_mod_cast (by omega : 1 ≤ F.p)
  have hq1 : (1 : ℝ) < F.q := by have := hF.two_le_q; exact_mod_cast (by omega : 1 < F.q)
  have hεlt : ε < 1 := by
    have : (1 : ℝ) ≤ (F.p : ℝ) ^ K * (F.q : ℝ) ^ K :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) (one_le_pow₀ hq1.le)
    nlinarith
  rw [← hH] at hlt0 hs₀
  rw [← hD] at hlt0
  -- the end of the section is below `λ`
  have hend : x + C₁ * (h * R ^ Jn) < lam := by
    have h1 : (F.q : ℝ) ^ (x + C₁ * (h * R ^ Jn) - i₀) < (F.q : ℝ) ^ (lam - i₀) := by
      have : ε * (F.q : ℝ) ^ (lam - i₀) < (F.q : ℝ) ^ (lam - i₀) := by
        have : (0 : ℝ) < (F.q : ℝ) ^ (lam - i₀) := by positivity
        nlinarith
      linarith
    have := (pow_lt_pow_iff_right₀ hq1).mp h1
    omega
  have hRpos : 0 < R := by omega
  -- the height of the inspected starts
  have hDh1 : D < h * (D / h + 1) := by
    have := Nat.lt_div_mul_add (a := D) hh; nlinarith
  have hDh2 : h * (D / h + 1) ≤ D + h := by
    have := Nat.div_mul_le_self D h; nlinarith
  have hHD : H = h * m₀ + h + D := by omega
  set W := Finset.Ico (m₁ + 1) (m₁ + 1 + R ^ Jn) with hW
  have hSW : ∀ l ∈ W, x ≤ F.expSum (h * l) J ∧ F.expSum (h * l) J ≤ x + C₁ * (h * (l - m₁)) := by
    intro l hl
    rw [hW, Finset.mem_Ico] at hl
    rw [hx]
    refine ⟨F.expSum_le_of_le (Nat.mul_le_mul_left _ (by omega)) J, ?_⟩
    have := F.expSum_add_le (h * m₁) (h * (l - m₁)) J
    rw [show h * m₁ + h * (l - m₁) = h * l by rw [← mul_add]; congr 1; omega] at this
    have : h * (l - m₁) * F.dstar ≤ C₁ * (h * (l - m₁)) := by
      rw [mul_comm C₁]; exact Nat.mul_le_mul_left _ hC₁d
    omega
  have hWlam : ∀ l ∈ W, F.expSum (h * l) J < lam := by
    intro l hl
    have h1 := (hSW l hl).2
    rw [hW, Finset.mem_Ico] at hl
    have : C₁ * (h * (l - m₁)) ≤ C₁ * (h * R ^ Jn) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    omega
  -- inspected starts
  set lj : ℕ → ℕ := fun j => m₁ + R ^ j with hlj
  have hljW : ∀ j < Jn, lj j ∈ W := by
    intro j hj
    rw [hW, Finset.mem_Ico]
    have := Nat.one_le_pow j R hRpos
    have := Nat.pow_le_pow_right hRpos hj.le
    simp only [hlj]; omega
  have hsj : ∀ j, H + h * R ^ j < h * lj j + h ∧ h * lj j + h ≤ H + 2 * (h * R ^ j) := by
    intro j
    have := Nat.one_le_pow j R hRpos
    have hhR : h ≤ h * R ^ j := Nat.le_mul_of_pos_right _ (by positivity)
    have e : h * lj j + h = h * m₀ + h + h * (D / h + 1) + h * R ^ j := by
      simp only [hlj, hm₁]; ring
    omega
  have hout_ndvd : ∀ j < Jn, ¬ F.InBlock ε lam c H M C₁ (h * R ^ j) x →
      ¬ F.GoodAt ε lam c h J (lj j) →
      ¬ (F.p : ℤ) ^ (H + (M + 2) * (h * R ^ j)) ∣ F.triAt ε lam c h J (lj j) := by
    intro j hj hnot hng hdvd
    have hWl := hWlam _ (hljW j hj)
    have hbp : F.badPair ε lam c (F.expSum (h * lj j) J) (h * lj j + h) := by
      by_contra hn; exact hng ⟨hWl, hn⟩
    have hspec := F.triAt_spec hbp
    have hRj : R ^ j ≤ R ^ Jn := Nat.pow_le_pow_right hRpos hj.le
    have hdj : h * R ^ j ≤ h * R ^ Jn := Nat.mul_le_mul_left _ hRj
    have hC1 : C₁ * (h * R ^ j) ≤ C₁ * (h * R ^ Jn) := Nat.mul_le_mul_left _ hdj
    obtain ⟨hl1, hl2⟩ := hSW _ (hljW j hj)
    have hlm : lj j - m₁ = R ^ j := by simp only [hlj]; omega
    rw [hlm] at hl2
    have hx2' : (F.q : ℝ) ^ (x + C₁ * (h * R ^ j) - i₀) ≤ (F.p : ℝ) ^ (H - (h * m₀ + h)) := by
      rw [← hD]
      exact le_trans (pow_le_pow_right₀ hq1.le (by omega)) hx2
    have hx2'' : (F.q : ℝ) ^ (x + C₁ * (h * R ^ j) - i₀) ≤
        (F.p : ℝ) ^ (F.topH N - (h * m₀ + h)) := by rw [← hH]; exact hx2'
    have hs1 : F.topH N < h * lj j + h := by rw [← hH]; have := (hsj j).1; omega
    have hs2 : h * lj j + h ≤ F.topH N + 2 * (h * R ^ j) := by rw [← hH]; exact (hsj j).2
    have hic := F.inspect_corner hF hε hc hbad hlt hC₁ (by omega) hx2'' hl1 hl2
      hs1 hs2 hspec hWl
    rw [← hH] at hic
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hic
    have hb'l : F.corner lam c (F.triAt ε lam c h J (lj j)) < lam := by
      have := (F.dvd_iff_corner_le lam c _ _).mp hspec.2.1
      omega
    exact hnot ⟨_, ⟨_, rfl, hb'l, hc3, hc4, hdvd⟩, hc2, hc1⟩
  -- the outside scales
  set O := (Finset.range Jn).filter fun j => ¬ F.InBlock ε lam c H M C₁ (h * R ^ j) x
  have hO : Jn < 2 * O.card := by
    have hsum : ((Finset.range Jn).filter fun j =>
        F.InBlock ε lam c H M C₁ (h * R ^ j) x).card + O.card = Jn := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.range Jn)
        (fun j => F.InBlock ε lam c H M C₁ (h * R ^ j) x)
      rw [Finset.card_range] at this
      exact this
    omega
  set Og := O.filter fun j => F.GoodAt ε lam c h J (lj j)
  set Ob := O.filter fun j => ¬ F.GoodAt ε lam c h J (lj j)
  have hOsplit : O.card = Og.card + Ob.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  set g := (W.filter (F.GoodAt ε lam c h J)).card
  have hOg : Og.card ≤ g := by
    refine Finset.card_le_card_of_injOn lj ?_ ?_
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hjr := Finset.mem_range.mp (Finset.mem_filter.mp hj'.1).1
      exact Finset.mem_filter.mpr ⟨hljW j hjr, hj'.2⟩
    · intro j _ j' _ he
      exact Nat.pow_right_injective hR (by simpa [hlj] using he)
  set T := (W.filter fun l => ¬ F.GoodAt ε lam c h J l).image (F.triAt ε lam c h J)
  have hT : T.card ≤ g + 1 := by
    refine card_image_bad_le (F.GoodAt ε lam c h J) (F.triAt ε lam c h J) (m₁ + 1) (R ^ Jn)
      fun l hl1 hl2 hg1 hg2 => ?_
    have hlW : l ∈ W := by rw [hW, Finset.mem_Ico]; omega
    have hl'W : l + 1 ∈ W := by rw [hW, Finset.mem_Ico]; omega
    have hb1 : F.badPair ε lam c (F.expSum (h * l) J) (h * l + h) := by
      by_contra hn; exact hg1 ⟨hWlam l hlW, hn⟩
    have hb2 : F.badPair ε lam c (F.expSum (h * (l + 1)) J) (h * (l + 1) + h) := by
      by_contra hn; exact hg2 ⟨hWlam _ hl'W, hn⟩
    have e : h * (l + 1) = h * l + h := by ring
    have hmono := F.expSum_le_of_le (show h * l ≤ h * (l + 1) by omega) J
    have hadd := F.expSum_add_le (h * l) h J
    rw [← e] at hadd
    exact F.badN_eq_of_near hF hε (F.triAt_spec hb1) (F.triAt_spec hb2) hmono
      (by nlinarith) (hWlam _ hl'W).le (by omega) (by omega)
  have hOb : Ob.card ≤ L₀ * T.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun j => F.triAt ε lam c h J (lj j))
      ?_ L₀ ?_
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hjr := Finset.mem_range.mp (Finset.mem_filter.mp hj'.1).1
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hljW j hjr, hj'.2⟩)
    · intro N₀ _
      have := card_le_of_forall_le_add ((Ob.filter fun j => F.triAt ε lam c h J (lj j) = N₀))
        (L₀ - 1) ?_
      · omega
      intro j hj j' hj' hjj
      obtain ⟨hjOb, hjN⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj'Ob, hj'N⟩ := Finset.mem_filter.mp hj'
      obtain ⟨hjO, hjg⟩ := Finset.mem_filter.mp hjOb
      obtain ⟨hj'O, hj'g⟩ := Finset.mem_filter.mp hj'Ob
      obtain ⟨hjr, hjnot⟩ := Finset.mem_filter.mp hjO
      obtain ⟨hj'r, -⟩ := Finset.mem_filter.mp hj'O
      rw [Finset.mem_range] at hjr hj'r
      by_contra hfar
      push Not at hfar
      apply hout_ndvd j hjr hjnot hjg
      have hb2 : F.badPair ε lam c (F.expSum (h * lj j') J) (h * lj j' + h) := by
        by_contra hn; exact hj'g ⟨hWlam _ (hljW j' hj'r), hn⟩
      have hd2 := (F.triAt_spec hb2).1
      rw [hj'N] at hd2
      rw [hjN]
      refine (pow_dvd_pow _ ?_).trans hd2
      have h1 := (hsj j').1
      have h2 : R ^ j * (M + 2) ≤ R ^ j' := by
        calc R ^ j * (M + 2) ≤ R ^ j * R ^ L₀ := Nat.mul_le_mul_left _ hL₀
          _ = R ^ (j + L₀) := (pow_add _ _ _).symm
          _ ≤ R ^ j' := Nat.pow_le_pow_right hRpos (by omega)
      have : (M + 2) * (h * R ^ j) ≤ h * R ^ j' := by
        calc (M + 2) * (h * R ^ j) = h * (R ^ j * (M + 2)) := by ring
          _ ≤ h * R ^ j' := Nat.mul_le_mul_left _ h2
      omega
  have hTW : Ob.card ≤ L₀ * (g + 1) := hOb.trans (Nat.mul_le_mul_left _ hT)
  have e : g + L₀ * (g + 1) = (L₀ + 1) * g + L₀ := by ring
  omega


/-! ## Fresh letters after a grid time (Step 1 of Lemma 5, conditioning on `F_{t₀}`) -/

/-- The letters `w` before the time `t`, followed by the fresh letters `J'`. -/
def catTrial {p : ℕ} (t : ℕ) (w J' : ℕ → Fin p) : ℕ → Fin p :=
  fun i => if i < t then w i else J' (i - t)

theorem expSum_catWord (t e : ℕ) (w J' : ℕ → Fin F.p) :
    F.expSum (t + e) (catTrial t w J') = F.expSum t w + F.expSum e J' := by
  unfold expSum
  rw [Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by
      simp [catTrial, Finset.mem_range.mp hi]
  · exact Finset.sum_congr rfl fun i _ => by simp [catTrial]

theorem catWord_eq_of_lt {p : ℕ} {t : ℕ} (w J' : ℕ → Fin p) {i : ℕ} (hi : i < t) :
    catTrial t w J' i = w i := by simp [catTrial, hi]

theorem extendWord_append_left {t m : ℕ} (u : Fin t → Fin F.p) (v : Fin m → Fin F.p) {x : ℕ}
    (hx : x < t) : F.extendWord (Fin.append u v) x = F.extendWord u x := by
  simp only [extendWord, hx, show x < t + m by omega, ↓reduceDIte]
  exact Fin.append_left u v ⟨x, hx⟩

theorem extendWord_append_cat {t m : ℕ} (u : Fin t → Fin F.p) (v : Fin m → Fin F.p) {x : ℕ}
    (hx : x < t + m) :
    F.extendWord (Fin.append u v) x = catTrial t (F.extendWord u) (F.extendWord v) x := by
  by_cases hxt : x < t
  · rw [catWord_eq_of_lt _ _ hxt, F.extendWord_append_left u v hxt]
  · simp only [catTrial, hxt, ↓reduceIte, extendWord, hx, show x - t < m by omega,
      ↓reduceDIte]
    have : (⟨x, hx⟩ : Fin (t + m)) = Fin.natAdd t ⟨x - t, by omega⟩ := Fin.ext (by simp; omega)
    rw [this, Fin.append_right]

/-- **Conditioning on the letters before a grid time.** If an event `A` reads the letters before
`t` and, for every such prefix in `A`, the event `G` has conditional probability at most `θ`
over the fresh letters, then `P(A ∩ G) ≤ θ P(A)`. This is the conditioning on `F_{t₀}` in Step 1
and the successive conditioning of Step 2. -/
theorem letters_real_inter_le (t m : ℕ) (A G : Set (ℕ → Fin F.p))
    (hA : ∀ J J', (∀ x < t, J x = J' x) → (J ∈ A ↔ J' ∈ A))
    (hG : ∀ J J', (∀ x < t + m, J x = J' x) → (J ∈ G ↔ J' ∈ G)) (θ : ℝ)
    (hθ : ∀ u : Fin t → Fin F.p, F.extendWord u ∈ A →
      F.letters.real {J' | catTrial t (F.extendWord u) J' ∈ G} ≤ θ) :
    F.letters.real (A ∩ G) ≤ θ * F.letters.real A := by
  classical
  have hmA : MeasurableSet A := F.measurableSet_of_dep t A hA
  have hAG : ∀ J J', (∀ x < t + m, J x = J' x) → (J ∈ A ∩ G ↔ J' ∈ A ∩ G) := by
    intro J J' hJ
    simp only [Set.mem_inter_iff]
    rw [hA J J' (fun x hx => hJ x (by omega)), hG J J' hJ]
  have hmAG : MeasurableSet (A ∩ G) := F.measurableSet_of_dep (t + m) _ hAG
  have hind : ∀ (S : Set (ℕ → Fin F.p)) (n : ℕ),
      (∀ J J', (∀ x < n, J x = J' x) → (J ∈ S ↔ J' ∈ S)) →
      F.letters.real S = ∑ u : Fin n → Fin F.p,
        S.indicator (fun _ => (1 : ℝ)) (F.extendWord u) * ((F.p : ℝ) ^ n)⁻¹ := by
    intro S n hS
    rw [← integral_indicator_one (F.measurableSet_of_dep n S hS)]
    refine F.integral_of_dep n _ fun J J' hJ => ?_
    by_cases h1 : J ∈ S
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem ((hS J J' hJ).mp h1)]; rfl
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h2 => h1 ((hS J J' hJ).mpr h2))]
  have hGu : ∀ u : Fin t → Fin F.p, ∀ J J' : ℕ → Fin F.p, (∀ x < m, J x = J' x) →
      (J ∈ {J' | catTrial t (F.extendWord u) J' ∈ G} ↔
        J' ∈ {J' | catTrial t (F.extendWord u) J' ∈ G}) := by
    intro u J J' hJ
    simp only [Set.mem_ofPred_eq]
    refine hG _ _ fun x hx => ?_
    by_cases hxt : x < t
    · simp [catTrial, hxt]
    · simp only [catTrial, hxt, ↓reduceIte]; exact hJ _ (by omega)
  rw [hind _ (t + m) hAG, hind A t hA,
    ← (Fin.appendEquiv (α := Fin F.p) t m).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have hsplit : ∀ v : Fin m → Fin F.p,
      (A ∩ G).indicator (fun _ => (1 : ℝ)) (F.extendWord ((Fin.appendEquiv t m) (u, v))) =
        A.indicator (fun _ => (1 : ℝ)) (F.extendWord u) *
          {J' | catTrial t (F.extendWord u) J' ∈ G}.indicator (fun _ => (1 : ℝ))
            (F.extendWord v) := by
    intro v
    change (A ∩ G).indicator (fun _ => (1 : ℝ)) (F.extendWord (Fin.append u v)) = _
    have e1 : F.extendWord (Fin.append u v) ∈ A ↔ F.extendWord u ∈ A :=
      hA _ _ fun x hx => F.extendWord_append_left u v hx
    have e2 : F.extendWord (Fin.append u v) ∈ G ↔
        catTrial t (F.extendWord u) (F.extendWord v) ∈ G :=
      hG _ _ fun x hx => F.extendWord_append_cat u v hx
    by_cases ha : F.extendWord u ∈ A <;>
      by_cases hg : catTrial t (F.extendWord u) (F.extendWord v) ∈ G <;>
      simp [Set.indicator, ha, hg, e1, e2]
  simp_rw [hsplit]
  have hPu := hind _ m (hGu u)
  by_cases ha : F.extendWord u ∈ A
  · have := hθ u ha
    rw [hPu] at this
    rw [Set.indicator_of_mem ha]
    calc ∑ v : Fin m → Fin F.p, 1 * {J' | catTrial t (F.extendWord u) J' ∈ G}.indicator
          (fun _ => (1 : ℝ)) (F.extendWord v) * ((F.p : ℝ) ^ (t + m))⁻¹
        = ((F.p : ℝ) ^ t)⁻¹ * ∑ v : Fin m → Fin F.p,
            {J' | catTrial t (F.extendWord u) J' ∈ G}.indicator (fun _ => (1 : ℝ))
              (F.extendWord v) * ((F.p : ℝ) ^ m)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [pow_add, mul_inv]; ring
      _ ≤ ((F.p : ℝ) ^ t)⁻¹ * θ := by gcongr
      _ = θ * (1 * ((F.p : ℝ) ^ t)⁻¹) := by ring
  · rw [Set.indicator_of_notMem ha]
    simp

/-- `P(S_n ∈ Z) ≤ |Z| C / √n` for a finite set `Z`, from Lemma 2(c). -/
theorem letters_real_expSum_mem_le {C : ℝ}
    (hC : ∀ n s : ℕ, 1 ≤ n → F.letters.real {J | F.expSum n J = s} ≤ C / Real.sqrt n)
    {n : ℕ} (hn : 1 ≤ n) (Z : Finset ℕ) :
    F.letters.real {J | F.expSum n J ∈ Z} ≤ Z.card * (C / Real.sqrt n) := by
  have : {J | F.expSum n J ∈ Z} = ⋃ z ∈ Z, {J | F.expSum n J = z} := by
    ext J; simp
  rw [this]
  calc _ ≤ ∑ z ∈ Z, F.letters.real {J | F.expSum n J = z} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ Z, C / Real.sqrt n := Finset.sum_le_sum fun z _ => hC n z hn
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

open Classical in
/-- **Step 1 of Lemma 5, probability of a failed trial.** Over the fresh letters, the exponent
sum `z = S_{e₀}` leaves the central interval `(μ e₀ - r, μ e₀ + r)`, or `i₀ + z` lies in at least
half of the blocks `ℬ_{hR^j}`, with probability at most
`2 exp(-2r²/(e₀ d*²)) + (C/√e₀)(2r + 3 + 2hR^J) 2^{-J}`. -/
theorem trial_fail_le (hF : F.Admissible) {ε : ℝ} {K lam : ℕ} {c : ℤ}
    (hε : 2 * ε * (F.p : ℝ) ^ K * (F.q : ℝ) ^ K < 1) (hε0 : 0 < ε)
    {h R C₁ M Jn : ℕ} (hh : 0 < h) (hR16 : 16 * (2 * C₁ + 1) ≤ R)
    (hM : (F.q : ℝ) ^ (R + 2 * C₁) ≤ (F.p : ℝ) ^ M) (H i₀ e₀ : ℕ) (he₀ : 1 ≤ e₀) {r : ℝ}
    (hr : 0 < r) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ n s : ℕ, 1 ≤ n → F.letters.real {J | F.expSum n J = s} ≤ C / Real.sqrt n) :
    F.letters.real {J' | ¬ (F.mu * e₀ - r < F.expSum e₀ J' ∧
      (F.expSum e₀ J' : ℝ) < F.mu * e₀ + r ∧
      2 * ((Finset.range Jn).filter fun j =>
        F.InBlock ε lam c H M C₁ (h * R ^ j) (i₀ + F.expSum e₀ J')).card < Jn)} ≤
      2 * Real.exp (-2 * r ^ 2 / (e₀ * (F.dstar : ℝ) ^ 2)) +
        C / Real.sqrt e₀ * ((2 * r + 3 + 2 * (h * R ^ Jn : ℕ)) * (1 / 2) ^ Jn) := by
  set P : ℕ → Prop := fun x => Jn ≤ 2 * ((Finset.range Jn).filter fun j =>
    F.InBlock ε lam c H M C₁ (h * R ^ j) x).card
  set lo := ⌊F.mu * e₀ - r⌋₊
  set w := ⌈2 * r⌉₊ + 2
  set Z := ((Finset.Ico (i₀ + lo) (i₀ + lo + w)).filter P).image (fun x => x - i₀)
  have hsub : {J' : ℕ → Fin F.p | ¬ (F.mu * e₀ - r < F.expSum e₀ J' ∧
      (F.expSum e₀ J' : ℝ) < F.mu * e₀ + r ∧
      2 * ((Finset.range Jn).filter fun j =>
        F.InBlock ε lam c H M C₁ (h * R ^ j) (i₀ + F.expSum e₀ J')).card < Jn)} ⊆
      {J' | r ≤ |(F.expSum e₀ J' : ℝ) - F.mu * e₀|} ∪ {J' | F.expSum e₀ J' ∈ Z} := by
    intro J' hJ'
    simp only [Set.mem_ofPred_eq, not_and_or, not_lt] at hJ'
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases hc : r ≤ |(F.expSum e₀ J' : ℝ) - F.mu * e₀|
    · exact Or.inl hc
    right
    push Not at hc
    rw [abs_lt] at hc
    have h1 : F.mu * e₀ - r < F.expSum e₀ J' := by linarith
    have h2 : (F.expSum e₀ J' : ℝ) < F.mu * e₀ + r := by linarith
    have h3 : P (i₀ + F.expSum e₀ J') := by
      rcases hJ' with h | h | h
      · linarith
      · linarith
      · exact h
    refine Finset.mem_image.mpr ⟨i₀ + F.expSum e₀ J', Finset.mem_filter.mpr ⟨?_, h3⟩, by simp⟩
    rw [Finset.mem_Ico]
    have hlo : lo ≤ F.expSum e₀ J' := by
      rcases le_or_gt (F.mu * e₀ - r) 0 with hneg | hpos
      · simp [lo, Nat.floor_eq_zero.mpr (by linarith : F.mu * e₀ - r < 1)]
      · exact Nat.floor_le_of_le h1.le
    have hhi : F.expSum e₀ J' < lo + w := by
      have hc2 : (2 * r) ≤ (⌈2 * r⌉₊ : ℝ) := Nat.le_ceil _
      have hfl : F.mu * e₀ - r < (lo : ℝ) + 1 := by
        rcases le_or_gt (F.mu * e₀ - r) 0 with hneg | hpos
        · have : (0 : ℝ) ≤ lo := Nat.cast_nonneg _; linarith
        · exact Nat.lt_floor_add_one _
      have : (F.expSum e₀ J' : ℝ) < (lo : ℝ) + w := by
        simp only [w]; push_cast; linarith
      exact_mod_cast this
    omega
  have hB : ∀ j x x', x ∈ {x | F.InBlock ε lam c H M C₁ (h * R ^ j) x} →
      x' ∈ {x | F.InBlock ε lam c H M C₁ (h * R ^ j) x} → x ≤ x' → x' < x + h * R ^ (j + 1) →
      x' ≤ x + 2 * C₁ * (h * R ^ j) := by
    intro j x x' hx hx' hxx hcl
    exact F.inBlock_close hF hε hε0 hM hx hx' hxx (by rw [pow_succ] at hcl; linarith)
  have hcard := card_many_blocks_le (fun j => {x | F.InBlock ε lam c H M C₁ (h * R ^ j) x})
    h R C₁ hh hR16 hB Jn (i₀ + lo) w
  have hZ : (Z.card : ℝ) ≤ (2 * r + 3 + 2 * (h * R ^ Jn : ℕ)) * (1 / 2) ^ Jn := by
    calc (Z.card : ℝ) ≤ (((Finset.Ico (i₀ + lo) (i₀ + lo + w)).filter P).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
      _ ≤ (w + 2 * (h * R ^ Jn : ℕ)) * (1 / 2) ^ Jn := hcard
      _ ≤ _ := by
          gcongr
          have : (⌈2 * r⌉₊ : ℝ) < 2 * r + 1 := Nat.ceil_lt_add_one (by linarith)
          simp only [w]; push_cast; linarith
  calc _ ≤ F.letters.real ({J' | r ≤ |(F.expSum e₀ J' : ℝ) - F.mu * e₀|} ∪
        {J' | F.expSum e₀ J' ∈ Z}) := measureReal_mono hsub
    _ ≤ F.letters.real {J' | r ≤ |(F.expSum e₀ J' : ℝ) - F.mu * e₀|} +
        F.letters.real {J' | F.expSum e₀ J' ∈ Z} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * r ^ 2 / (e₀ * (F.dstar : ℝ) ^ 2)) + Z.card * (C / Real.sqrt e₀) :=
        add_le_add (F.letters_expSum_dev_le e₀ hr.le) (F.letters_real_expSum_mem_le hC he₀ Z)
    _ ≤ _ := by
        have : 0 ≤ C / Real.sqrt e₀ := by positivity
        nlinarith

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
