/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.DigitSplit

/-!
# Combining the two Fourier estimates for the middle range of word lengths
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian
open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Table

variable (F : Table)

open scoped Classical in
/-- Steps (1c)–(1d) of Lemma 7 for one cut `n = b + c`: the one-digit distance is at most twice
the mass of the first parts outside a good set `G`, plus, for every pair of marks of the two
parts, the Parseval bound `C_β (q^ℓ M / p^b)^{1/2}` built from a bound `C_β` for the marked
characters of the second part (Lemma 6) and a bound `M` for the number of good first parts in
one level class with one exponent sum (the max mass). -/
theorem oneDigitTV_le_split (hF : F.Admissible) {k : ℕ} (hk : 1 ≤ k) (b c ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (G : (Fin b → Fin F.p) → Prop)
    (hGS : ∀ w₁, G w₁ → F.expSum b (F.extendWord w₁) ≤ ℓ)
    (Cβ : ℝ) (hCβ : 0 ≤ Cβ)
    (hβ : ∀ w₁, G w₁ → ∀ ξ' : ℤ, ¬ (F.q : ℤ) ∣ ξ' → ∀ m₂ : Marks F.p k,
      ‖((F.p : ℂ) ^ c)⁻¹ * ∑ w₂ : Fin c → Fin F.p,
        (if F.marks k 0 c 1 (F.extendWord w₂) = m₂ then
          charAt F.q (ℓ - F.expSum b (F.extendWord w₁)) ξ' (F.offset c (F.extendWord w₂))
          else 0)‖ ≤ Cβ)
    (Mf : ℝ)
    (hM : ∀ x, G x → ((univ.filter fun y => G y ∧
        F.expSum b (F.extendWord y) = F.expSum b (F.extendWord x) ∧
        AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ ℓ (F.offset b (F.extendWord y)) =
          AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ ℓ (F.offset b (F.extendWord x))).card :
            ℝ) ≤ Mf) :
    F.oneDigitTV k (b + c) ℓ ≤
      2 * ((univ.filter fun w₁ => ¬ G w₁).card : ℝ) / (F.p : ℝ) ^ b +
        ((univ.image fun w : Fin b → Fin F.p => F.marks k 0 b 1 (F.extendWord w)).card : ℝ) *
        ((univ.image fun w : Fin c → Fin F.p => F.marks k 0 c 1 (F.extendWord w)).card : ℝ) *
        (Cβ * Real.sqrt ((F.q : ℝ) ^ ℓ * Mf / (F.p : ℝ) ^ b)) := by
  have hq : 0 < F.q := by have := hF.two_le_q; omega
  have hp : (0 : ℝ) < F.p := by have := F.hp; positivity
  set Mb := univ.image fun w : Fin b → Fin F.p => F.marks k 0 b 1 (F.extendWord w) with hMb
  set Mc := univ.image fun w : Fin c → Fin F.p => F.marks k 0 c 1 (F.extendWord w) with hMc
  set Mn := univ.image fun w : Fin (b + c) → Fin F.p =>
    F.marks k 0 (b + c) 1 (F.extendWord w) with hMn
  set J : (Fin b → Fin F.p) × (Fin c → Fin F.p) → ℕ → Fin F.p :=
    fun x => joinSeq b (F.extendWord x.1) (F.extendWord x.2) with hJ
  set m1 : (Fin b → Fin F.p) → Marks F.p k := fun w => F.marks k 0 b 1 (F.extendWord w)
  set m2 : (Fin c → Fin F.p) → Marks F.p k := fun w => F.marks k 0 c 1 (F.extendWord w)
  set wt : ℝ := ((F.p : ℝ) ^ (b + c))⁻¹ with hwt
  set ev : (ℕ → Fin F.p) → ℕ → Prop := fun J' v =>
    AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ ℓ (F.offset (b + c) J') =
      Submodule.Quotient.mk (v : ℤ) with hev
  set gpair : Marks F.p k × Marks F.p k → ℕ → ℝ := fun y v =>
    wt * ((univ.filter fun x => (G x.1 ∧ m1 x.1 = y.1 ∧ m2 x.2 = y.2) ∧
      ℓ ≤ y.1.expSum + y.2.expSum ∧ ev (J x) v).card : ℝ) with hgpair
  set bad : Marks F.p k → ℕ → ℝ := fun μ v =>
    wt * ((univ.filter fun x => (¬ G x.1 ∧ ℓ ≤ F.expSum (b + c) (J x)) ∧
      F.marks k 0 (b + c) 1 (J x) = μ ∧ ev (J x) v).card : ℝ) with hbad
  set T : Marks F.p k → Finset (Marks F.p k × Marks F.p k) := fun μ =>
    (Mb ×ˢ Mc).filter fun y => combineMarks k y.1 y.2 = μ with hT
  have hmarksJ : ∀ x, F.marks k 0 (b + c) 1 (J x) = combineMarks k (m1 x.1) (m2 x.2) :=
    fun x => F.marks_joinSeq hk b c _ _
  have hSJ : ∀ x, F.expSum (b + c) (J x) = (m1 x.1).expSum + (m2 x.2).expSum :=
    fun x => F.expSum_joinSeq b c _ _
  -- Claim A: the masses split into the pairs of marks and the bad first parts
  have hA : ∀ μ v, F.digitMass k (b + c) ℓ μ v = (∑ y ∈ T μ, gpair y v) + bad μ v := by
    intro μ v
    set P : (ℕ → Fin F.p) → Prop := fun J' => F.marks k 0 (b + c) 1 J' = μ ∧
      ℓ ≤ F.expSum (b + c) J' ∧ ev J' v with hP
    have hdep : ∀ J₁ J₂ : ℕ → Fin F.p, (∀ i < b + c, J₁ i = J₂ i) →
        (if P J₁ then (1 : ℕ) else 0) = (if P J₂ then 1 else 0) := by
      intro J₁ J₂ h
      simp only [hP, hev, F.marks_congr k 0 1 h, F.expSum_congr h (b + c) le_rfl,
        F.offset_congr h]
    have h1 : (univ.filter fun w : Fin (b + c) → Fin F.p => P (F.extendWord w)).card =
        (univ.filter fun x : (Fin b → Fin F.p) × (Fin c → Fin F.p) => P (J x)).card := by
      rw [card_filter, card_filter,
        F.sum_words_split b c (fun J' => if P J' then (1 : ℕ) else 0) hdep,
        ← Fintype.sum_prod_type']
    have h2 : (univ.filter fun x : (Fin b → Fin F.p) × (Fin c → Fin F.p) => P (J x)).card =
        (univ.filter fun x : (Fin b → Fin F.p) × (Fin c → Fin F.p) =>
          G x.1 ∧ P (J x)).card +
        (univ.filter fun x : (Fin b → Fin F.p) × (Fin c → Fin F.p) =>
          ¬ G x.1 ∧ P (J x)).card := by
      simp only [card_filter, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases hG : G x.1 <;> simp [hG]
    have h3 : (univ.filter fun x : (Fin b → Fin F.p) × (Fin c → Fin F.p) =>
        G x.1 ∧ P (J x)).card = ∑ y ∈ T μ, (univ.filter fun x => (G x.1 ∧ m1 x.1 = y.1 ∧
          m2 x.2 = y.2) ∧ ℓ ≤ y.1.expSum + y.2.expSum ∧ ev (J x) v).card := by
      rw [card_eq_sum_card_fiberwise (f := fun x => (m1 x.1, m2 x.2)) (t := T μ)]
      · refine sum_congr rfl fun y hy => ?_
        have hyμ : combineMarks k y.1 y.2 = μ := (mem_filter.mp hy).2
        congr 1
        ext x
        simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
        constructor
        · rintro ⟨⟨hG, -, hℓ, hv⟩, h1, h2⟩
          refine ⟨⟨hG, h1, h2⟩, ?_, hv⟩
          rw [← h1, ← h2, ← hSJ]; exact hℓ
        · rintro ⟨⟨hG, h1, h2⟩, hℓ, hv⟩
          refine ⟨⟨hG, ?_, ?_, hv⟩, h1, h2⟩
          · rw [hmarksJ, h1, h2, hyμ]
          · rw [hSJ, h1, h2]; exact hℓ
      · intro x hx
        obtain ⟨-, hμ, -, -⟩ := (mem_filter.mp hx).2
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),
          mem_image_of_mem _ (mem_univ _)⟩, ?_⟩
        rw [← hmarksJ]; exact hμ
    have h4 : (univ.filter fun x : (Fin b → Fin F.p) × (Fin c → Fin F.p) =>
        ¬ G x.1 ∧ P (J x)) = univ.filter fun x => (¬ G x.1 ∧ ℓ ≤ F.expSum (b + c) (J x)) ∧
          F.marks k 0 (b + c) 1 (J x) = μ ∧ ev (J x) v := by
      refine filter_congr fun x _ => ?_
      simp only [hP]
      tauto
    show ((univ.filter fun w : Fin (b + c) → Fin F.p => P (F.extendWord w)).card : ℝ) /
      (F.p : ℝ) ^ (b + c) = _
    rw [h1, h2, h3, h4, div_eq_mul_inv, mul_comm]
    simp only [gpair, bad, ← hwt]
    push_cast
    rw [mul_add, mul_sum]
  -- Claim E: the Parseval bound for one pair
  have hE : ∀ y ∈ Mb ×ˢ Mc, digitDefect F.q ℓ (gpair y) ≤
      Cβ * Real.sqrt ((F.q : ℝ) ^ ℓ * Mf / (F.p : ℝ) ^ b) := by
    intro y _
    have hR : 0 ≤ Cβ * Real.sqrt ((F.q : ℝ) ^ ℓ * Mf / (F.p : ℝ) ^ b) :=
      mul_nonneg hCβ (Real.sqrt_nonneg _)
    set W₁ := univ.filter fun w₁ : Fin b → Fin F.p => G w₁ ∧ m1 w₁ = y.1 with hW₁
    set W₂ := univ.filter fun w₂ : Fin c → Fin F.p => m2 w₂ = y.2 with hW₂
    by_cases hz : ℓ ≤ y.1.expSum + y.2.expSum ∧ W₁.Nonempty
    swap
    · have h0 : gpair y = fun _ => 0 := by
        funext v
        simp only [gpair]
        have : (univ.filter fun x : (Fin b → Fin F.p) × (Fin c → Fin F.p) =>
            (G x.1 ∧ m1 x.1 = y.1 ∧ m2 x.2 = y.2) ∧ ℓ ≤ y.1.expSum + y.2.expSum ∧
              ev (J x) v) = ∅ :=
          filter_eq_empty_iff.mpr fun x _ h =>
            hz ⟨h.2.1, ⟨x.1, mem_filter.mpr ⟨mem_univ _, h.1.1, h.1.2.1⟩⟩⟩
        rw [this, card_empty, Nat.cast_zero, mul_zero]
      rw [h0]
      unfold digitDefect topAvg
      simpa using hR
    obtain ⟨hS, w₀, hw₀⟩ := hz
    have hw₀' := (mem_filter.mp hw₀).2
    have hS₁ : ∀ w₁ ∈ W₁, F.expSum b (F.extendWord w₁) = y.1.expSum := by
      intro w₁ hw
      rw [← (mem_filter.mp hw).2.2]
      rfl
    have hS₁ℓ : y.1.expSum ≤ ℓ := hS₁ w₀ hw₀ ▸ hGS w₀ hw₀'.1
    have hMf : 0 ≤ Mf := (Nat.cast_nonneg _).trans (hM w₀ hw₀'.1)
    have hg : gpair y = fun v : ℕ => wt * (((W₁ ×ˢ W₂).filter fun x =>
        AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ ℓ (F.offset (b + c) (J x)) =
          Submodule.Quotient.mk (v : ℤ)).card : ℝ) := by
      funext v
      simp only [gpair]
      congr 3
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_product, hW₁, hW₂]
      constructor
      · rintro ⟨⟨hG, h1, h2⟩, -, hv⟩; exact ⟨⟨⟨hG, h1⟩, h2⟩, hv⟩
      · rintro ⟨⟨⟨hG, h1⟩, h2⟩, hv⟩; exact ⟨⟨hG, h1, h2⟩, hS, hv⟩
    rw [hg]
    refine (digitDefect_le_sqrt hq hℓ _).trans ?_
    obtain ⟨P₀, hP₀⟩ := F.exists_inv_mod hF b ℓ
    set a : ℕ → ℂ := fun ξ => ∑ w₁ ∈ W₁, (((((F.p : ℝ) ^ b)⁻¹ : ℝ)) : ℂ) *
      charAt F.q ℓ ξ (F.offset b (F.extendWord w₁)) with ha
    have hcoef : ∀ ξ : ℕ, ¬ (F.q : ℤ) ∣ (ξ : ℤ) →
        ‖fourierCoeffN (F.q ^ ℓ) (fun v => wt * (((W₁ ×ˢ W₂).filter fun x =>
          AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ ℓ (F.offset (b + c) (J x)) =
            Submodule.Quotient.mk (v : ℤ)).card : ℝ)) ξ‖ ≤ Cβ * ‖a ξ‖ := by
      intro ξ hξ
      rw [fourierCoeffN_count hq ℓ (W₁ ×ˢ W₂) (fun x => F.offset (b + c) (J x)) wt ξ]
      have hsplit : ∀ x ∈ W₁ ×ˢ W₂, charAt F.q ℓ ξ (F.offset (b + c) (J x)) =
          charAt F.q ℓ ξ (F.offset b (F.extendWord x.1)) *
            charAt F.q (ℓ - y.1.expSum) (ξ * P₀) (F.offset c (F.extendWord x.2)) := by
        intro x hx
        rw [F.offset_joinSeq, charAt_add hq, hS₁ x.1 (mem_product.mp hx).1,
          F.charAt_qpow_inv_mul hF hS₁ℓ hP₀]
      rw [sum_congr rfl hsplit, sum_product]
      dsimp only
      rw [← sum_mul_sum]
      have hcopr : ¬ (F.q : ℤ) ∣ (ξ : ℤ) * P₀ := by
        intro h
        apply hξ
        have h1 : (F.q : ℤ) ∣ (F.p : ℤ) ^ b * P₀ - 1 :=
          (dvd_pow_self _ (by omega : ℓ ≠ 0)).trans hP₀
        have := dvd_sub (h.mul_right ((F.p : ℤ) ^ b)) (h1.mul_left (ξ : ℤ))
        convert this using 1
        ring
      have hβ' := hβ w₀ hw₀'.1 ((ξ : ℤ) * P₀) hcopr y.2
      rw [hS₁ w₀ hw₀, ← sum_filter] at hβ'
      have hwt' : (wt : ℂ) = (((((F.p : ℝ) ^ b)⁻¹ : ℝ)) : ℂ) * ((F.p : ℂ) ^ c)⁻¹ := by
        rw [hwt, pow_add]; push_cast; rw [mul_inv]
      calc ‖(wt : ℂ) * ((∑ w₁ ∈ W₁, charAt F.q ℓ ξ (F.offset b (F.extendWord w₁))) *
            ∑ w₂ ∈ W₂, charAt F.q (ℓ - y.1.expSum) (ξ * P₀) (F.offset c (F.extendWord w₂)))‖
          = ‖a ξ‖ * ‖((F.p : ℂ) ^ c)⁻¹ * ∑ w₂ ∈ W₂,
              charAt F.q (ℓ - y.1.expSum) (ξ * P₀) (F.offset c (F.extendWord w₂))‖ := by
            unfold a
            rw [← mul_sum, hwt', ← norm_mul]
            congr 1
            ring
        _ ≤ ‖a ξ‖ * Cβ := mul_le_mul_of_nonneg_left hβ' (norm_nonneg _)
        _ = Cβ * ‖a ξ‖ := mul_comm _ _
    have hM' : ∀ x ∈ W₁, ((W₁.filter fun z =>
        AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ ℓ (F.offset b (F.extendWord z)) =
          AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ ℓ (F.offset b (F.extendWord x))).card :
            ℝ) ≤ Mf := by
      intro x hx
      refine le_trans ?_ (hM x (mem_filter.mp hx).2.1)
      exact_mod_cast card_le_card fun z hz => by
        obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
        obtain ⟨-, hG, -⟩ := mem_filter.mp hz1
        exact mem_filter.mpr ⟨mem_univ _, hG, by rw [hS₁ z hz1, hS₁ x hx], hz2⟩
    have hW : (W₁.card : ℝ) ≤ (F.p : ℝ) ^ b := by
      have := card_le_univ W₁
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
      exact_mod_cast this
    have hpb : 0 < (F.p : ℝ) ^ b := by positivity
    have hsum : ∑ ξ ∈ (range (F.q ^ ℓ)).filter (fun ξ : ℕ => ¬ (F.q : ℤ) ∣ (ξ : ℤ)),
        ‖fourierCoeffN (F.q ^ ℓ) (fun v => wt * (((W₁ ×ˢ W₂).filter fun x =>
          AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ ℓ (F.offset (b + c) (J x)) =
            Submodule.Quotient.mk (v : ℤ)).card : ℝ)) ξ‖ ^ 2 ≤
        Cβ ^ 2 * ((F.q : ℝ) ^ ℓ * Mf / (F.p : ℝ) ^ b) := by
      calc _ ≤ ∑ ξ ∈ (range (F.q ^ ℓ)).filter (fun ξ : ℕ => ¬ (F.q : ℤ) ∣ (ξ : ℤ)),
            Cβ ^ 2 * ‖a ξ‖ ^ 2 := sum_le_sum fun ξ hξ => by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (hcoef ξ (mem_filter.mp hξ).2) 2
        _ ≤ ∑ ξ ∈ range (F.q ^ ℓ), Cβ ^ 2 * ‖a ξ‖ ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = Cβ ^ 2 * ∑ ξ ∈ range (F.q ^ ℓ), ‖a ξ‖ ^ 2 := by rw [mul_sum]
        _ ≤ Cβ ^ 2 * (((F.q ^ ℓ : ℕ) : ℝ) * ((((F.p : ℝ) ^ b)⁻¹) ^ 2 * W₁.card * Mf)) :=
            mul_le_mul_of_nonneg_left (sum_norm_sq_charSum_le hq ℓ W₁
              (fun w₁ => F.offset b (F.extendWord w₁)) _ Mf hM') (sq_nonneg _)
        _ ≤ Cβ ^ 2 * ((F.q : ℝ) ^ ℓ * Mf / (F.p : ℝ) ^ b) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            have h1 : (((F.p : ℝ) ^ b)⁻¹) ^ 2 * W₁.card ≤ ((F.p : ℝ) ^ b)⁻¹ := by
              rw [sq, mul_assoc]
              exact mul_le_of_le_one_right (inv_nonneg.mpr hpb.le)
                (inv_mul_le_one_of_le₀ hW hpb.le)
            push_cast
            rw [div_eq_mul_inv, mul_assoc _ Mf, mul_comm Mf]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hMf) (by positivity)
    calc Real.sqrt _ ≤ Real.sqrt (Cβ ^ 2 * ((F.q : ℝ) ^ ℓ * Mf / (F.p : ℝ) ^ b)) :=
          Real.sqrt_le_sqrt hsum
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCβ]
  -- Claim F: the bad first parts
  have hwt0 : 0 ≤ wt := by positivity
  have hF' : ∑ μ ∈ Mn, digitDefect F.q ℓ (bad μ) ≤
      2 * ((univ.filter fun w₁ => ¬ G w₁).card : ℝ) / (F.p : ℝ) ^ b := by
    have hcount := sum_sum_card_le hq ℓ Mn
      (fun x : (Fin b → Fin F.p) × (Fin c → Fin F.p) => ¬ G x.1 ∧ ℓ ≤ F.expSum (b + c) (J x))
      (fun x => F.marks k 0 (b + c) 1 (J x)) (fun x => F.offset (b + c) (J x))
    have hsub : (univ.filter fun x : (Fin b → Fin F.p) × (Fin c → Fin F.p) =>
        ¬ G x.1 ∧ ℓ ≤ F.expSum (b + c) (J x)).card ≤
        (univ.filter fun x : (Fin b → Fin F.p) × (Fin c → Fin F.p) => ¬ G x.1).card :=
      card_le_card fun x hx => by
        simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.1
    have hprod : ((univ.filter fun x : (Fin b → Fin F.p) × (Fin c → Fin F.p) =>
        ¬ G x.1).card : ℝ) = ((univ.filter fun w₁ => ¬ G w₁).card : ℝ) * (F.p : ℝ) ^ c := by
      have : (univ.filter fun x : (Fin b → Fin F.p) × (Fin c → Fin F.p) => ¬ G x.1) =
          (univ.filter fun w₁ => ¬ G w₁) ×ˢ (univ : Finset (Fin c → Fin F.p)) := by
        ext x; simp
      rw [this, card_product, card_univ, Fintype.card_fun]
      simp only [Fintype.card_fin]
      push_cast; ring
    calc ∑ μ ∈ Mn, digitDefect F.q ℓ (bad μ)
        ≤ ∑ μ ∈ Mn, 2 * ∑ v ∈ range (F.q ^ ℓ), bad μ v :=
          sum_le_sum fun μ _ => digitDefect_le_two_mul hq hℓ _ fun v =>
            mul_nonneg hwt0 (Nat.cast_nonneg _)
      _ = 2 * wt * ((∑ μ ∈ Mn, ∑ v ∈ range (F.q ^ ℓ),
            (univ.filter fun x : (Fin b → Fin F.p) × (Fin c → Fin F.p) =>
              (¬ G x.1 ∧ ℓ ≤ F.expSum (b + c) (J x)) ∧
              F.marks k 0 (b + c) 1 (J x) = μ ∧ ev (J x) v).card : ℕ) : ℝ) := by
          push_cast
          simp only [bad, mul_sum]
          refine sum_congr rfl fun μ _ => sum_congr rfl fun v _ => ?_
          ring
      _ ≤ 2 * wt * ((univ.filter fun x : (Fin b → Fin F.p) × (Fin c → Fin F.p) =>
            ¬ G x.1).card : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast hcount.trans hsub
      _ = _ := by
          rw [hprod, hwt, pow_add]
          field_simp
  -- assembly
  have hmaps : ∀ y ∈ Mb ×ˢ Mc, combineMarks k y.1 y.2 ∈ Mn := by
    intro y hy
    obtain ⟨h1, h2⟩ := mem_product.mp hy
    obtain ⟨w₁, -, hw₁⟩ := mem_image.mp h1
    obtain ⟨w₂, -, hw₂⟩ := mem_image.mp h2
    refine mem_image.mpr ⟨Fin.append w₁ w₂, mem_univ _, ?_⟩
    rw [← hw₁, ← hw₂, ← F.marks_joinSeq hk]
    exact F.marks_congr k 0 1 (F.extendWord_append w₁ w₂)
  have hTV : F.oneDigitTV k (b + c) ℓ = ∑ μ ∈ Mn, digitDefect F.q ℓ (F.digitMass k (b + c) ℓ μ) :=
    rfl
  rw [hTV]
  calc ∑ μ ∈ Mn, digitDefect F.q ℓ (F.digitMass k (b + c) ℓ μ)
      ≤ ∑ μ ∈ Mn, ((∑ y ∈ T μ, digitDefect F.q ℓ (gpair y)) + digitDefect F.q ℓ (bad μ)) := by
        refine sum_le_sum fun μ _ => ?_
        have : F.digitMass k (b + c) ℓ μ = fun v => (∑ y ∈ T μ, gpair y v) + bad μ v :=
          funext (hA μ)
        rw [this]
        exact (digitDefect_add_le _ _ _ _).trans
          (add_le_add_left (digitDefect_sum_le _ _ _ _) _)
    _ = (∑ y ∈ Mb ×ˢ Mc, digitDefect F.q ℓ (gpair y)) + ∑ μ ∈ Mn, digitDefect F.q ℓ (bad μ) := by
        rw [sum_add_distrib, sum_fiberwise_of_maps_to hmaps]
    _ ≤ (∑ y ∈ Mb ×ˢ Mc, Cβ * Real.sqrt ((F.q : ℝ) ^ ℓ * Mf / (F.p : ℝ) ^ b)) +
          2 * ((univ.filter fun w₁ => ¬ G w₁).card : ℝ) / (F.p : ℝ) ^ b :=
        add_le_add (sum_le_sum hE) hF'
    _ = _ := by rw [sum_const, card_product, nsmul_eq_mul]; push_cast; ring

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
