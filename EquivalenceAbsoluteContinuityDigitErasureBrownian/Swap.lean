/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Guarded
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ErasureConverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Lemma 6: the swap-averaging bound

For an admissible table `F`, letters `a, b`, the constant `C = guardConst a b k`, `λ ≤ ℓ` with `C ξ = c q^{ℓ-λ}`, `ε > 0`, and `f` with `‖f x‖ ≤ 1`,
this file proves `|E[f(M⁰_{n,k}) e(ξ B_n / q^ℓ)]| ≤ E[cos(π ε)^Z]`
(`Table.norm_integral_marks_char_le`), where `Z = Table.availGoodCount a b k ε λ c n J` counts
the grid blocks `t = (2k+2) i`, `t + 2k + 2 ≤ n`, that are `u`- or `w`-blocks for `(a, b)` with
`S_t < λ` and `(S_t, t + 2k + 2)` not a bad pair.

The proof flips the two middle letters of each available block (`Table.blockFlip`). A flip keeps
the marks and every `S_t` on the grid, and changes `B_n` by `± C q^{S_t} p^{-(t+2k+2)}`
(`Table.flipShift`). Averaging over the flips one block at a time, on words of length `n`,
replaces the character by the product of the factors `(1 + e(ξ Δ_i / q^ℓ)) / 2`
(`Table.flipFactor`); on a good block such a factor has modulus at most `cos(π ε)`.
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

section Character

variable {q : ℕ}

/-- The value of a character from an integer representative of the level `ℓ`; the basic
computation behind every later identity for `charAt`. -/
theorem charAt_eq_of_eval (hq : 0 < q) (ℓ : ℕ) (ξ Y : ℤ) {x : QAdic q}
    (hx : AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ x = Submodule.Quotient.mk Y) :
    charAt q ℓ ξ x =
      Complex.exp (2 * Real.pi * Complex.I * (((ξ * Y : ℤ) : ℂ) / ((q : ℂ) ^ ℓ))) := by
  have hout : (Submodule.Quotient.mk (Quotient.out
      (AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ x)) :
        ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ ℓ • ⊤ : Submodule ℤ ℤ)) = Submodule.Quotient.mk Y :=
    (Quotient.out_eq _).trans hx
  rw [mk_eq_mk_iff] at hout
  obtain ⟨m, hm⟩ := hout
  unfold charAt
  generalize Quotient.out (AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ x) = z at hm ⊢
  have hz : z = Y + (q : ℤ) ^ ℓ * m := by linarith
  subst hz
  have hq0 : ((q : ℂ) ^ ℓ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne')
  have : 2 * Real.pi * Complex.I * (((ξ * (Y + (q : ℤ) ^ ℓ * m) : ℤ) : ℂ) / ((q : ℂ) ^ ℓ)) =
      2 * Real.pi * Complex.I * (((ξ * Y : ℤ) : ℂ) / ((q : ℂ) ^ ℓ)) +
        ((ξ * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Characters turn sums into products; used to split off the change of `B_n` made by a swap. -/
theorem charAt_add (hq : 0 < q) (ℓ : ℕ) (ξ : ℤ) (x y : QAdic q) :
    charAt q ℓ ξ (x + y) = charAt q ℓ ξ x * charAt q ℓ ξ y := by
  obtain ⟨X, hX⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ x)
  obtain ⟨Y, hY⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ y)
  have hXY : AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ (x + y) =
      Submodule.Quotient.mk (X + Y) := by
    change evalAdd q ℓ (x + y) = _
    rw [map_add]
    change AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ x +
      AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ y = _
    rw [← hX, ← hY, Submodule.Quotient.mk_add]
  rw [charAt_eq_of_eval hq ℓ ξ (X + Y) hXY, charAt_eq_of_eval hq ℓ ξ X hX.symm,
    charAt_eq_of_eval hq ℓ ξ Y hY.symm, ← Complex.exp_add]
  congr 1
  push_cast; ring

/-- Every character value is `e(θ)` for a real `θ`, so `‖1 + charAt‖ ≤ 2`. -/
theorem exists_charAt_eq (hq : 0 < q) (ℓ : ℕ) (ξ : ℤ) (x : QAdic q) :
    ∃ θ : ℝ, charAt q ℓ ξ x = Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) := by
  obtain ⟨X, hX⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ x)
  refine ⟨((ξ * X : ℤ) : ℝ) / (q : ℝ) ^ ℓ, ?_⟩
  rw [charAt_eq_of_eval hq ℓ ξ X hX.symm]
  congr 1
  push_cast; ring

/-- Characters have modulus one; this bounds the integrand and the flip factors by `1`. -/
theorem norm_charAt (hq : 0 < q) (ℓ : ℕ) (ξ : ℤ) (x : QAdic q) : ‖charAt q ℓ ξ x‖ = 1 := by
  obtain ⟨θ, hθ⟩ := exists_charAt_eq hq ℓ ξ x
  rw [hθ, show 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

end Character

/-- `|1 + e(θ)| = 2 |cos(π θ)|`: the modulus of the average over one fair swap. -/
theorem norm_one_add_exp (θ : ℝ) :
    ‖1 + Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ = 2 * |Real.cos (Real.pi * θ)| := by
  have h : 1 + Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) =
      Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) *
        (2 * Complex.cos ((Real.pi * θ : ℝ) : ℂ)) := by
    rw [Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add]
    have e1 : ((Real.pi * θ : ℝ) : ℂ) * Complex.I + ((Real.pi * θ : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * (θ : ℂ) := by push_cast; ring
    have e2 : ((Real.pi * θ : ℝ) : ℂ) * Complex.I + -((Real.pi * θ : ℝ) : ℂ) * Complex.I = 0 := by
      ring
    rw [e1, e2, Complex.exp_zero]; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, ← Complex.ofReal_cos,
    Complex.norm_real, Real.norm_eq_abs]
  simp

/-- A phase at distance at least `ε` from every integer gives the saving `cos(π ε)` of a
good start. -/
theorem abs_cos_le_of_forall_int {θ ε : ℝ} (hε0 : 0 ≤ ε)
    (h : ∀ j : ℤ, ε ≤ |θ - j|) : |Real.cos (Real.pi * θ)| ≤ Real.cos (Real.pi * ε) := by
  set j := round θ
  set δ := θ - j with hδdef
  have hδ : |δ| ≤ 1 / 2 := abs_sub_round θ
  have hδε : ε ≤ |δ| := h j
  have hc : Real.cos (Real.pi * θ) = (-1) ^ j * Real.cos (Real.pi * δ) := by
    rw [← Real.cos_add_int_mul_pi]; congr 1; rw [hδdef]; ring
  have hpi := Real.pi_pos
  rw [hc, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, ← Real.cos_abs (Real.pi * δ),
    abs_mul, abs_of_pos hpi]
  rw [abs_of_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [abs_nonneg δ])
    (by nlinarith))]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    (mul_le_mul_of_nonneg_left hδε hpi.le)

namespace Table

variable (F : Table)

/-- An integer inverse of `p^s` modulo `q^ℓ`, used to write the phase of a swap as a fraction. -/
theorem exists_inv_mod (hF : F.Admissible) (s ℓ : ℕ) :
    ∃ P₀ : ℤ, (F.q : ℤ) ^ ℓ ∣ (F.p : ℤ) ^ s * P₀ - 1 := by
  have hc : IsCoprime ((F.p : ℤ) ^ s) ((F.q : ℤ) ^ ℓ) :=
    (Nat.isCoprime_iff_coprime.mpr hF.coprime).pow
  obtain ⟨u, v, huv⟩ := hc
  exact ⟨u, ⟨-v, by linear_combination huv⟩⟩

/-- The level `ℓ` of the change `C q^S p^{-s}` of `B_n` made by a swap, as an integer class. -/
theorem eval_coef_mul_inv_pow (hF : F.Admissible) (C : ℤ) (S s ℓ : ℕ) {P₀ : ℤ}
    (hP₀ : (F.q : ℤ) ^ ℓ ∣ (F.p : ℤ) ^ s * P₀ - 1) :
    AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ ℓ
        ((C : QAdic F.q) * (F.q : QAdic F.q) ^ S * Ring.inverse (F.p : QAdic F.q) ^ s) =
      Submodule.Quotient.mk (C * (F.q : ℤ) ^ S * P₀) := by
  obtain ⟨m, hm⟩ := hP₀
  set u := Ring.inverse (F.p : QAdic F.q) ^ s
  have hu : (F.p : QAdic F.q) ^ s * u = 1 := by
    rw [← mul_pow, Ring.mul_inverse_cancel _ (F.isUnit_natCast_p hF), one_pow]
  have hm' : (F.p : QAdic F.q) ^ s * (P₀ : QAdic F.q) = 1 + (F.q : QAdic F.q) ^ ℓ * m := by
    have := congrArg (fun z : ℤ => (z : QAdic F.q)) hm
    push_cast at this
    linear_combination this
  have key : (C : QAdic F.q) * (F.q : QAdic F.q) ^ S * u =
      ((C * (F.q : ℤ) ^ S * P₀ : ℤ) : QAdic F.q) +
        (F.q : QAdic F.q) ^ ℓ * (-(C : QAdic F.q) * (F.q : QAdic F.q) ^ S * u * m) := by
    push_cast
    linear_combination ((C : QAdic F.q) * (F.q : QAdic F.q) ^ S * (P₀ : QAdic F.q)) * hu -
      ((C : QAdic F.q) * (F.q : QAdic F.q) ^ S * u) * hm'
  change evalAdd F.q ℓ ((C : QAdic F.q) * (F.q : QAdic F.q) ^ S * u) = _
  rw [key, map_add, evalAdd_qpow_mul_eq_zero le_rfl, add_zero]
  exact eval_intCast _ _

/-! ### Blocks and their flips -/

/-- The reversed letters `J t, …, J (t + 2k + 1)` form the block `u = a^{k+1} b a^k`. -/
def IsU {p : ℕ} (a b : Fin p) (k : ℕ) (J : ℕ → Fin p) (t : ℕ) : Prop :=
  ∀ i : Fin (2 * k + 2), J (t + i) = guardU a b k i

/-- The reversed letters `J t, …, J (t + 2k + 1)` form the block `w = a^k b a^{k+1}`. -/
def IsW {p : ℕ} (a b : Fin p) (k : ℕ) (J : ℕ → Fin p) (t : ℕ) : Prop :=
  ∀ i : Fin (2 * k + 2), J (t + i) = guardW a b k i

/-- The flip of the grid block `i` (the places `(2k+2) i, …, (2k+2) i + 2k + 1`): if this block
is a `u`-block or a `w`-block, its two middle letters (places `(2k+2) i + k` and
`(2k+2) i + k + 1`) are exchanged, turning one block into the other; otherwise `J` is kept. -/
noncomputable def blockFlip {p : ℕ} (a b : Fin p) (k i : ℕ) (J : ℕ → Fin p) : ℕ → Fin p := by
  classical
  exact if IsU a b k J ((2 * k + 2) * i) ∨ IsW a b k J ((2 * k + 2) * i) then
    swapAt J ((2 * k + 2) * i + k) else J

/-- The reverse direction of `swapAt_guardW`, needed because a flip may start from a
`w`-block. -/
theorem swapAt_guardU {p : ℕ} (a b : Fin p) (k t : ℕ) (J : ℕ → Fin p)
    (hJ : IsW a b k J t) : IsU a b k (swapAt J (t + k)) t := by
  intro i
  have hi := i.isLt
  have key : ∀ j : ℕ, (hj : j < 2 * k + 2) → J (t + j) = if j = k + 1 then b else a :=
    fun j hj => hJ ⟨j, hj⟩
  unfold swapAt guardU
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h3 <;> first
    | omega
    | (rw [show t + k + 1 = t + (k + 1) by omega, key _ (by omega), ite_eq_left rfl])
    | (rw [key _ (by omega), ite_eq_right (by omega)])

/-- A swap undone, used to turn a `w`-block back into the `u`-block it came from. -/
theorem swapAt_swapAt {p : ℕ} (J : ℕ → Fin p) (s : ℕ) : swapAt (swapAt J s) s = J := by
  funext x; simp [swapAt]

/-- Places of different grid blocks are different; this keeps flips of different blocks
apart. -/
theorem eq_of_mul_add_eq {h j i x y : ℕ} (hx : x < h) (hy : y < h) (he : h * j + x = h * i + y) :
    j = i := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := Nat.mul_le_mul_left h (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at this
    omega
  · have := Nat.mul_le_mul_left h (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at this
    omega

/-- A flip of block `i` leaves the places of every other block alone. -/
theorem blockFlip_apply_of_ne {p : ℕ} (a b : Fin p) (k : ℕ) {i j : ℕ} (hij : j ≠ i)
    (J : ℕ → Fin p) (x : Fin (2 * k + 2)) :
    blockFlip a b k i J ((2 * k + 2) * j + x) = J ((2 * k + 2) * j + x) := by
  unfold blockFlip
  split_ifs
  · unfold swapAt
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
    · intro he; exact hij (eq_of_mul_add_eq x.isLt (by omega : k < 2 * k + 2) he)
    · intro he
      exact hij (eq_of_mul_add_eq x.isLt (by omega : k + 1 < 2 * k + 2) (by rw [he]; ring))
  · rfl

/-- Flips of other blocks keep block `j` a `u`-block or not. -/
theorem isU_blockFlip_of_ne {p : ℕ} (a b : Fin p) (k : ℕ) {i j : ℕ} (hij : j ≠ i)
    (J : ℕ → Fin p) :
    IsU a b k (blockFlip a b k i J) ((2 * k + 2) * j) ↔ IsU a b k J ((2 * k + 2) * j) := by
  unfold IsU
  simp only [blockFlip_apply_of_ne a b k hij]

/-- Flips of other blocks keep block `j` a `w`-block or not. -/
theorem isW_blockFlip_of_ne {p : ℕ} (a b : Fin p) (k : ℕ) {i j : ℕ} (hij : j ≠ i)
    (J : ℕ → Fin p) :
    IsW a b k (blockFlip a b k i J) ((2 * k + 2) * j) ↔ IsW a b k J ((2 * k + 2) * j) := by
  unfold IsW
  simp only [blockFlip_apply_of_ne a b k hij]

/-- A flip keeps its own block available, so flipping twice undoes it. -/
theorem avail_blockFlip {p : ℕ} (a b : Fin p) (k i : ℕ) (J : ℕ → Fin p) :
    (IsU a b k (blockFlip a b k i J) ((2 * k + 2) * i) ∨
      IsW a b k (blockFlip a b k i J) ((2 * k + 2) * i)) ↔
    (IsU a b k J ((2 * k + 2) * i) ∨ IsW a b k J ((2 * k + 2) * i)) := by
  unfold blockFlip
  split_ifs with h
  · simp only [h, iff_true]
    rcases h with hU | hW
    · exact Or.inr (swapAt_guardW a b k _ J hU)
    · exact Or.inl (swapAt_guardU a b k _ J hW)
  · rfl

/-- The flip of a block is an involution; this pairs the words in the averaging. -/
theorem blockFlip_blockFlip {p : ℕ} (a b : Fin p) (k i : ℕ) (J : ℕ → Fin p) :
    blockFlip a b k i (blockFlip a b k i J) = J := by
  by_cases hA : IsU a b k J ((2 * k + 2) * i) ∨ IsW a b k J ((2 * k + 2) * i)
  · have e : blockFlip a b k i J = swapAt J ((2 * k + 2) * i + k) := by
      unfold blockFlip; simp only [hA, ↓reduceIte]
    have hA' := (avail_blockFlip a b k i J).mpr hA
    rw [e] at hA' ⊢
    unfold blockFlip
    simp only [hA', ↓reduceIte, swapAt_swapAt]
  · have e : blockFlip a b k i J = J := by
      unfold blockFlip; simp only [hA, ↓reduceIte]
    rw [e, e]

/-- Flips keep `S_t` at every grid time, so they keep the good/bad data of every start. -/
theorem expSum_blockFlip (a b : Fin F.p) (k i j : ℕ) (J : ℕ → Fin F.p) :
    F.expSum ((2 * k + 2) * j) (blockFlip a b k i J) = F.expSum ((2 * k + 2) * j) J := by
  unfold blockFlip
  split_ifs
  · rcases le_or_gt j i with hji | hji
    · exact F.expSum_swapAt_of_le J (by nlinarith)
    · refine F.expSum_swapAt_of_ge J ?_
      have := Nat.mul_le_mul_left (2 * k + 2) (Nat.succ_le_of_lt hji)
      rw [Nat.mul_succ] at this
      omega
  · rfl

/-- Lemma 3(i) for a flip: the marks `M⁰_{n,k}` do not change. -/
theorem marks_blockFlip (a b : Fin F.p) (k i n : ℕ) (hn : (2 * k + 2) * i + (2 * k + 2) ≤ n)
    (J : ℕ → Fin F.p) : F.marks k 0 n 1 (blockFlip a b k i J) = F.marks k 0 n 1 J := by
  unfold blockFlip
  split_ifs with h
  · rcases h with hU | hW
    · exact F.marks_swapAt_eq k 0 n 1 _ J a b hU hn (by simp)
    · have hU := swapAt_guardU a b k _ J hW
      have := F.marks_swapAt_eq k 0 n 1 _ _ a b hU hn (by simp)
      rw [swapAt_swapAt] at this
      exact this.symm
  · rfl

/-! ### The change of `B_n` made by a flip -/

/-- The change of `B_n` made by flipping the grid block `i` of `J`, with `t = (2k+2) i`:
`-C q^{S_t} p^{-(t+2k+2)}` for a `u`-block, `C q^{S_t} p^{-(t+2k+2)}` for a `w`-block and `0`
otherwise, where `C = Table.guardConst a b k`. -/
noncomputable def flipShift (a b : Fin F.p) (k i : ℕ) (J : ℕ → Fin F.p) : QAdic F.q := by
  classical
  exact if IsU a b k J ((2 * k + 2) * i) then
      ((-F.guardConst a b k : ℤ) : QAdic F.q) * (F.q : QAdic F.q) ^ F.expSum ((2 * k + 2) * i) J *
        Ring.inverse (F.p : QAdic F.q) ^ ((2 * k + 2) * i + (2 * k + 2))
    else if IsW a b k J ((2 * k + 2) * i) then
      ((F.guardConst a b k : ℤ) : QAdic F.q) * (F.q : QAdic F.q) ^ F.expSum ((2 * k + 2) * i) J *
        Ring.inverse (F.p : QAdic F.q) ^ ((2 * k + 2) * i + (2 * k + 2))
    else 0

/-- Lemma 3(ii) for a flip, in either direction. -/
theorem offset_blockFlip (hF : F.Admissible) (a b : Fin F.p) (k i n : ℕ)
    (hn : (2 * k + 2) * i + (2 * k + 2) ≤ n) (J : ℕ → Fin F.p) :
    F.offset n (blockFlip a b k i J) = F.offset n J + F.flipShift a b k i J := by
  unfold blockFlip flipShift
  by_cases hU : IsU a b k J ((2 * k + 2) * i)
  · simp only [hU, true_or, ite_true]
    have := F.offset_sub_of_guarded hF k n _ J a b hU hn
    push_cast
    linear_combination -this
  · by_cases hW : IsW a b k J ((2 * k + 2) * i)
    · simp only [hU, hW, or_true, ite_true, ite_false]
      have hU' := swapAt_guardU a b k _ J hW
      have := F.offset_sub_of_guarded hF k n _ _ a b hU' hn
      rw [swapAt_swapAt, F.expSum_swapAt_of_le J (by omega)] at this
      linear_combination this
    · simp only [hU, hW, or_self, ite_false, add_zero]

/-- A flip of another block does not change the shift of block `j`; this makes the factors of
the different blocks independent of each other. -/
theorem flipShift_blockFlip_of_ne (a b : Fin F.p) (k : ℕ) {i j : ℕ} (hij : j ≠ i)
    (J : ℕ → Fin F.p) : F.flipShift a b k j (blockFlip a b k i J) = F.flipShift a b k j J := by
  have hu := isU_blockFlip_of_ne a b k hij J
  have hw := isW_blockFlip_of_ne a b k hij J
  unfold flipShift
  by_cases h1 : IsU a b k J ((2 * k + 2) * j)
  · simp only [h1, hu.mpr h1, ↓reduceIte, expSum_blockFlip]
  · by_cases h2 : IsW a b k J ((2 * k + 2) * j)
    · simp only [h1, mt hu.mp h1, h2, hw.mpr h2, ↓reduceIte, expSum_blockFlip]
    · simp only [h1, mt hu.mp h1, h2, mt hw.mp h2, ↓reduceIte]

/-! ### The factor of one flip -/

/-- The phase of a swap at a start `(S, s)` with `S ≤ λ ≤ ℓ`: it is `c P₀ / q^{λ-S}` with `P₀`
an inverse of `p^s` modulo `q^ℓ`; this is where `C ξ = c q^{ℓ-λ}` enters. -/
theorem charAt_coef_mul_inv_pow (hF : F.Admissible) (C c ξ : ℤ) (S s ℓ lam : ℕ)
    (hlam : lam ≤ ℓ) (hS : S ≤ lam) (hc : C * ξ = c * (F.q : ℤ) ^ (ℓ - lam)) {P₀ : ℤ}
    (hP₀ : (F.q : ℤ) ^ ℓ ∣ (F.p : ℤ) ^ s * P₀ - 1) :
    charAt F.q ℓ ξ
        ((C : QAdic F.q) * (F.q : QAdic F.q) ^ S * Ring.inverse (F.p : QAdic F.q) ^ s) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((((c * P₀ : ℤ) : ℝ) / (F.q : ℝ) ^ (lam - S) : ℝ) : ℂ)) := by
  have hq : 0 < F.q := by have := hF.two_le_q; omega
  rw [charAt_eq_of_eval hq ℓ ξ _ (F.eval_coef_mul_inv_pow hF C S s ℓ hP₀)]
  congr 1
  have hq0 : (F.q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : ((ξ * (C * (F.q : ℤ) ^ S * P₀) : ℤ) : ℂ) =
      ((c * P₀ : ℤ) : ℂ) * (F.q : ℂ) ^ (ℓ - lam) * (F.q : ℂ) ^ S := by
    have : ξ * (C * (F.q : ℤ) ^ S * P₀) = c * P₀ * (F.q : ℤ) ^ (ℓ - lam) * (F.q : ℤ) ^ S := by
      linear_combination ((F.q : ℤ) ^ S * P₀) * hc
    rw [this]; push_cast; ring
  have hpow : (F.q : ℂ) ^ ℓ = (F.q : ℂ) ^ (ℓ - lam) * (F.q : ℂ) ^ S * (F.q : ℂ) ^ (lam - S) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [h1, hpow]
  push_cast
  field_simp

/-- Off the bad pairs the phase `c P₀ / q^{λ-S}` of a swap stays at distance `ε` from every
integer; the witness of badness is `z = c P₀ - j q^{λ-S}`. -/
theorem forall_int_le_of_not_badPair {ε : ℝ} {lam ℓ S s : ℕ} {c P₀ : ℤ} (hlam : lam ≤ ℓ)
    (hP₀ : (F.q : ℤ) ^ ℓ ∣ (F.p : ℤ) ^ s * P₀ - 1) (hq : 0 < F.q)
    (hbad : ¬ F.badPair ε lam c S s) (j : ℤ) :
    ε ≤ |((c * P₀ : ℤ) : ℝ) / (F.q : ℝ) ^ (lam - S) - j| := by
  by_contra hlt
  push Not at hlt
  apply hbad
  have hQ : (0 : ℝ) < (F.q : ℝ) ^ (lam - S) := by positivity
  refine ⟨c * P₀ - j * (F.q : ℤ) ^ (lam - S), ?_, ?_⟩
  · have hdvd : (F.q : ℤ) ^ (lam - S) ∣ (F.p : ℤ) ^ s * P₀ - 1 :=
      (pow_dvd_pow _ (by omega)).trans hP₀
    have : (c * P₀ - j * (F.q : ℤ) ^ (lam - S)) * (F.p : ℤ) ^ s - c =
        c * ((F.p : ℤ) ^ s * P₀ - 1) - (F.q : ℤ) ^ (lam - S) * (j * (F.p : ℤ) ^ s) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd _) (dvd_mul_right _ _)
  · have : ((c * P₀ - j * (F.q : ℤ) ^ (lam - S) : ℤ) : ℝ) =
        (F.q : ℝ) ^ (lam - S) * (((c * P₀ : ℤ) : ℝ) / (F.q : ℝ) ^ (lam - S) - j) := by
      push_cast; field_simp
    rw [this, abs_mul, abs_of_pos hQ, mul_comm ε]
    exact mul_lt_mul_of_pos_left hlt hQ

/-- The average `(1 + e(ξ Δ_i / q^ℓ)) / 2` over the flip of the grid block `i` of `J`, where
`Δ_i = flipShift a b k i J` is the change of `B_n` made by that flip. Averaging the character
over all flips leaves the product of these factors. -/
noncomputable def flipFactor (a b : Fin F.p) (k ℓ : ℕ) (ξ : ℤ) (i : ℕ) (J : ℕ → Fin F.p) : ℂ :=
  (1 + charAt F.q ℓ ξ (F.flipShift a b k i J)) / 2

/-- The trivial bound, used on the blocks that are not good. -/
theorem norm_flipFactor_le_one (hF : F.Admissible) (a b : Fin F.p) (k ℓ : ℕ) (ξ : ℤ) (i : ℕ)
    (J : ℕ → Fin F.p) : ‖F.flipFactor a b k ℓ ξ i J‖ ≤ 1 := by
  have hq : 0 < F.q := by have := hF.two_le_q; omega
  unfold flipFactor
  have := norm_add_le (1 : ℂ) (charAt F.q ℓ ξ (F.flipShift a b k i J))
  rw [norm_one, norm_charAt hq] at this
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_one (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- The grid block `i` of `J` is available and good for `(a, b, k, ε, λ, c)`: with
`t = (2k+2) i`, the letters `J t, …, J (t + 2k + 1)` form a `u`- or `w`-block for `(a, b)`,
`S_t < λ`, and `(S_t, t + 2k + 2)` is not a bad pair for `(ε, λ, c)`. -/
def IsAvailGood (a b : Fin F.p) (k : ℕ) (ε : ℝ) (lam : ℕ) (c : ℤ) (J : ℕ → Fin F.p)
    (i : ℕ) : Prop :=
  (IsU a b k J ((2 * k + 2) * i) ∨ IsW a b k J ((2 * k + 2) * i)) ∧
    F.expSum ((2 * k + 2) * i) J < lam ∧
    ¬ F.badPair ε lam c (F.expSum ((2 * k + 2) * i) J) ((2 * k + 2) * i + (2 * k + 2))

/-- The number `Z` of grid blocks `i` (`t = (2k+2) i` with `t + 2k + 2 ≤ n`) of `J` that are
available and good (`IsAvailGood`): a `u`- or `w`-block for `(a, b)` with `S_t < λ` and
`(S_t, t + 2k + 2)` not a bad pair for `(ε, λ, c)`. -/
noncomputable def availGoodCount (a b : Fin F.p) (k : ℕ) (ε : ℝ) (lam : ℕ) (c : ℤ) (n : ℕ)
    (J : ℕ → Fin F.p) : ℕ := by
  classical
  exact ((Finset.range (n / (2 * k + 2))).filter fun i => F.IsAvailGood a b k ε lam c J i).card

/-- The saving `cos(π ε)` of one good block, the heart of Lemma 6. -/
theorem norm_flipFactor_le_cos (hF : F.Admissible) {a b : Fin F.p} {k ℓ lam : ℕ} {ξ c : ℤ}
    (hlam : lam ≤ ℓ) (hc : F.guardConst a b k * ξ = c * (F.q : ℤ) ^ (ℓ - lam)) {ε : ℝ}
    (hε0 : 0 ≤ ε) {i : ℕ} {J : ℕ → Fin F.p} (hg : F.IsAvailGood a b k ε lam c J i) :
    ‖F.flipFactor a b k ℓ ξ i J‖ ≤ Real.cos (Real.pi * ε) := by
  have hq : 0 < F.q := by have := hF.two_le_q; omega
  obtain ⟨hA, hS, hbad⟩ := hg
  obtain ⟨P₀, hP₀⟩ := F.exists_inv_mod hF ((2 * k + 2) * i + (2 * k + 2)) ℓ
  have hint := F.forall_int_le_of_not_badPair hlam hP₀ hq hbad
  have key : ∃ θ : ℝ, (∀ j : ℤ, ε ≤ |θ - j|) ∧ charAt F.q ℓ ξ (F.flipShift a b k i J) =
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) := by
    unfold flipShift
    by_cases hU : IsU a b k J ((2 * k + 2) * i)
    · refine ⟨(((-c) * P₀ : ℤ) : ℝ) / (F.q : ℝ) ^ (lam - F.expSum ((2 * k + 2) * i) J),
        fun j => ?_, ?_⟩
      · have h := hint (-j)
        rw [show (((-c) * P₀ : ℤ) : ℝ) / (F.q : ℝ) ^ (lam - F.expSum ((2 * k + 2) * i) J) - j =
          -(((c * P₀ : ℤ) : ℝ) / (F.q : ℝ) ^ (lam - F.expSum ((2 * k + 2) * i) J) -
            ((-j : ℤ) : ℝ)) by push_cast; ring, abs_neg]
        exact h
      · simp only [hU, ↓reduceIte]
        exact F.charAt_coef_mul_inv_pow hF _ _ ξ _ _ ℓ lam hlam hS.le
          (by linear_combination -hc) hP₀
    · have hW := hA.resolve_left hU
      refine ⟨((c * P₀ : ℤ) : ℝ) / (F.q : ℝ) ^ (lam - F.expSum ((2 * k + 2) * i) J), hint, ?_⟩
      simp only [hU, hW, ↓reduceIte]
      exact F.charAt_coef_mul_inv_pow hF _ _ ξ _ _ ℓ lam hlam hS.le hc hP₀
  obtain ⟨θ, hθ, he⟩ := key
  unfold flipFactor
  rw [he, norm_div, norm_one_add_exp, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have := abs_cos_le_of_forall_int hε0 hθ
  linarith

/-- A flip of another block keeps the factor of block `j`. -/
theorem flipFactor_blockFlip_of_ne (a b : Fin F.p) (k ℓ : ℕ) (ξ : ℤ) {i j : ℕ} (hij : j ≠ i)
    (J : ℕ → Fin F.p) :
    F.flipFactor a b k ℓ ξ j (blockFlip a b k i J) = F.flipFactor a b k ℓ ξ j J := by
  unfold flipFactor
  rw [F.flipShift_blockFlip_of_ne a b k hij]

/-- The grid block `i < n / (2k+2)` ends by time `n`. -/
theorem grid_le {k i n : ℕ} (hi : i < n / (2 * k + 2)) : (2 * k + 2) * i + (2 * k + 2) ≤ n :=
  le_trans (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi) (Nat.mul_div_le n _)

/-- The product of the factors is bounded by `cos(π ε)^Z`: each good block saves `cos(π ε)`. -/
theorem norm_prod_flipFactor_le (hF : F.Admissible) {a b : Fin F.p} {k ℓ lam : ℕ} {ξ c : ℤ}
    (hlam : lam ≤ ℓ) (hc : F.guardConst a b k * ξ = c * (F.q : ℤ) ^ (ℓ - lam)) {ε : ℝ}
    (hε0 : 0 ≤ ε) (n : ℕ) (J : ℕ → Fin F.p) :
    ‖∏ i ∈ range (n / (2 * k + 2)), F.flipFactor a b k ℓ ξ i J‖ ≤
      Real.cos (Real.pi * ε) ^ F.availGoodCount a b k ε lam c n J := by
  classical
  rw [norm_prod]
  calc ∏ i ∈ range (n / (2 * k + 2)), ‖F.flipFactor a b k ℓ ξ i J‖
      ≤ ∏ i ∈ range (n / (2 * k + 2)),
          (if F.IsAvailGood a b k ε lam c J i then Real.cos (Real.pi * ε) else 1) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
          split_ifs with h
          · exact F.norm_flipFactor_le_cos hF hlam hc hε0 h
          · exact F.norm_flipFactor_le_one hF a b k ℓ ξ i J
    _ = _ := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        rfl

/-! ### Averaging over the flips -/

/-- The flip of block `i` acting on words of length `n`: the involution along which the sum
over words is averaged. -/
noncomputable def flipW (a b : Fin F.p) (k i n : ℕ) (w : Fin n → Fin F.p) : Fin n → Fin F.p :=
  fun x => blockFlip a b k i (F.extendWord w) x

/-- Flips and the extension of words commute, since a flip of a block inside the first `n`
places moves no later letter. -/
theorem extendWord_flipW (a b : Fin F.p) (k i n : ℕ) (hi : (2 * k + 2) * i + (2 * k + 2) ≤ n)
    (w : Fin n → Fin F.p) :
    F.extendWord (F.flipW a b k i n w) = blockFlip a b k i (F.extendWord w) := by
  funext x
  by_cases hx : x < n
  · simp [extendWord, flipW, hx]
  · rw [show F.extendWord (F.flipW a b k i n w) x = F.extendWord w x by simp [extendWord, hx]]
    unfold blockFlip
    split_ifs
    · unfold swapAt
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    · rfl

/-- The flip of a word is an involution, so it permutes the words. -/
theorem flipW_flipW (a b : Fin F.p) (k i n : ℕ) (hi : (2 * k + 2) * i + (2 * k + 2) ≤ n) :
    Function.Involutive (F.flipW a b k i n) := by
  intro w
  funext x
  show blockFlip a b k i (F.extendWord (F.flipW a b k i n w)) x = w x
  rw [F.extendWord_flipW a b k i n hi w, blockFlip_blockFlip]
  simp [extendWord]

/-- One step of the averaging: the flip of block `m` replaces the product of the first `m`
factors by the product of the first `m + 1`. -/
theorem sum_mul_prod_succ (a b : Fin F.p) (k ℓ : ℕ) (ξ : ℤ) (n m : ℕ)
    (hm : (2 * k + 2) * m + (2 * k + 2) ≤ n) (G : (ℕ → Fin F.p) → ℂ)
    (hG : ∀ J, G (blockFlip a b k m J) = G J * charAt F.q ℓ ξ (F.flipShift a b k m J)) :
    ∑ w : Fin n → Fin F.p, G (F.extendWord w) *
        ∏ i ∈ range m, F.flipFactor a b k ℓ ξ i (F.extendWord w) =
      ∑ w : Fin n → Fin F.p, G (F.extendWord w) *
        ∏ i ∈ range (m + 1), F.flipFactor a b k ℓ ξ i (F.extendWord w) := by
  set Φ : (Fin n → Fin F.p) → ℂ := fun w =>
    G (F.extendWord w) * ∏ i ∈ range m, F.flipFactor a b k ℓ ξ i (F.extendWord w) with hΦ
  have h1 : ∑ w, Φ w = ∑ w, Φ (F.flipW a b k m n w) :=
    (Equiv.sum_comp (F.flipW_flipW a b k m n hm).toPerm Φ).symm
  have h2 : ∀ w, Φ (F.flipW a b k m n w) =
      Φ w * charAt F.q ℓ ξ (F.flipShift a b k m (F.extendWord w)) := by
    intro w
    simp only [hΦ, F.extendWord_flipW a b k m n hm, hG]
    rw [Finset.prod_congr rfl fun i hi =>
      F.flipFactor_blockFlip_of_ne a b k ℓ ξ (Nat.ne_of_lt (mem_range.mp hi)) _]
    ring
  calc ∑ w, Φ w = (∑ w, Φ w + ∑ w, Φ (F.flipW a b k m n w)) / 2 := by rw [← h1]; ring
    _ = ∑ w, Φ w * F.flipFactor a b k ℓ ξ m (F.extendWord w) := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [h2, flipFactor]; ring
    _ = _ := by
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [hΦ, Finset.prod_range_succ]; ring

/-- Iterating the averaging over the blocks `0, …, m - 1`. -/
theorem sum_eq_sum_mul_prod (a b : Fin F.p) (k ℓ : ℕ) (ξ : ℤ) (n : ℕ) (G : (ℕ → Fin F.p) → ℂ)
    (hG : ∀ m, (2 * k + 2) * m + (2 * k + 2) ≤ n → ∀ J,
      G (blockFlip a b k m J) = G J * charAt F.q ℓ ξ (F.flipShift a b k m J)) :
    ∀ m ≤ n / (2 * k + 2), ∑ w : Fin n → Fin F.p, G (F.extendWord w) =
      ∑ w : Fin n → Fin F.p, G (F.extendWord w) *
        ∏ i ∈ range m, F.flipFactor a b k ℓ ξ i (F.extendWord w) := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt : m < n / (2 * k + 2) := hm
    rw [ih hlt.le, F.sum_mul_prod_succ a b k ℓ ξ n m (grid_le hlt) G (hG m (grid_le hlt))]

/-! ### From the integral to words -/

/-- The first `n` letters are uniform on the words of length `n`; this turns the expectation
into a finite average over words. -/
theorem integral_comp_restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ) (g : (Fin n → Fin F.p) → E) :
    ∫ J, g (fun i : Fin n => J i) ∂F.letters = ((F.p : ℝ) ^ n)⁻¹ • ∑ w, g w := by
  have hcyl : ∀ w : Fin n → Fin F.p,
      F.letters ((fun (J : ℕ → Fin F.p) (i : Fin n) => J i) ⁻¹' {w}) =
        ((F.p : ℝ≥0∞) ^ n)⁻¹ := by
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
  rw [← integral_map (μ := F.letters) (φ := fun (J : ℕ → Fin F.p) (i : Fin n) => J i) (f := g)
    (F.measurable_restrict n).aemeasurable StronglyMeasurable.of_discrete.aestronglyMeasurable,
    integral_fintype, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Measure.real, Measure.map_apply (F.measurable_restrict n) (measurableSet_singleton w),
    hcyl w, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  exact .of_finite

/-- The count `Z` depends only on the first `n` letters. -/
theorem availGoodCount_congr (a b : Fin F.p) (k : ℕ) (ε : ℝ) (lam : ℕ) (c : ℤ) {n : ℕ}
    {J J' : ℕ → Fin F.p} (h : ∀ i < n, J i = J' i) :
    F.availGoodCount a b k ε lam c n J = F.availGoodCount a b k ε lam c n J' := by
  classical
  unfold availGoodCount
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  have hle := grid_le (mem_range.mp hi)
  have hS : F.expSum ((2 * k + 2) * i) J = F.expSum ((2 * k + 2) * i) J' :=
    F.expSum_congr h _ (by omega)
  have hU : IsU a b k J ((2 * k + 2) * i) ↔ IsU a b k J' ((2 * k + 2) * i) := by
    unfold IsU
    exact forall_congr' fun x => by rw [h _ (by have := x.isLt; omega)]
  have hW : IsW a b k J ((2 * k + 2) * i) ↔ IsW a b k J' ((2 * k + 2) * i) := by
    unfold IsW
    exact forall_congr' fun x => by rw [h _ (by have := x.isLt; omega)]
  unfold IsAvailGood
  rw [hS, hU, hW]

/-! ### Lemma 6, conditional part -/

/-- **Lemma 6, the swap-averaging bound.** For an admissible table `F`, let `a, b` be letters, `C = guardConst a b k` and
`λ ≤ ℓ` with `C ξ = c q^{ℓ-λ}`. For every `ε > 0` and every `f` with `|f| ≤ 1` on the marks,
`|E[f(M⁰_{n,k}) e(ξ B_n / q^ℓ)]| ≤ E[cos(π ε)^Z]`, where `Z = availGoodCount a b k ε λ c n J`
is the number of grid blocks of the first `n` letters that are `u`- or `w`-blocks for `(a, b)`
with `S_t < λ` and `(S_t, t + 2k + 2)` not a bad pair. Conditionally on the marks and on the
set of available blocks, the flips of those blocks are independent fair swaps; each changes
`B_n` by `± C q^{S_t} p^{-(t+2k+2)}`, and on a good block its average has modulus at most
`cos(π ε)`. -/
theorem norm_integral_marks_char_le (hF : F.Admissible) {a b : Fin F.p}
    (k n ℓ lam : ℕ) (ξ c : ℤ) (hlam : lam ≤ ℓ)
    (hc : F.guardConst a b k * ξ = c * (F.q : ℤ) ^ (ℓ - lam))
    {ε : ℝ} (hε0 : 0 < ε) (f : Marks F.p k → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖∫ J, f (F.marks k 0 n 1 J) * charAt F.q ℓ ξ (F.offset n J) ∂F.letters‖ ≤
      ∫ J, Real.cos (Real.pi * ε) ^ (F.availGoodCount a b k ε lam c n J) ∂F.letters := by
  have hq : 0 < F.q := by have := hF.two_le_q; omega
  set G : (ℕ → Fin F.p) → ℂ := fun J => f (F.marks k 0 n 1 J) * charAt F.q ℓ ξ (F.offset n J)
    with hGdef
  have hGr : ∀ J : ℕ → Fin F.p, G J = G (F.extendWord fun i : Fin n => J i) := fun J => by
    have h : ∀ i < n, J i = F.extendWord (fun i : Fin n => J i) i :=
      fun i hi => (F.extendWord_restrict J i hi).symm
    simp only [hGdef, F.marks_congr k 0 1 h, F.offset_congr h]
  have hCr : ∀ J : ℕ → Fin F.p, F.availGoodCount a b k ε lam c n J =
      F.availGoodCount a b k ε lam c n (F.extendWord fun i : Fin n => J i) := fun J =>
    F.availGoodCount_congr a b k ε lam c fun i hi => (F.extendWord_restrict J i hi).symm
  have hG : ∀ m, (2 * k + 2) * m + (2 * k + 2) ≤ n → ∀ J,
      G (blockFlip a b k m J) = G J * charAt F.q ℓ ξ (F.flipShift a b k m J) := by
    intro m hm J
    simp only [hGdef, F.marks_blockFlip a b k m n hm, F.offset_blockFlip hF a b k m n hm,
      charAt_add hq]
    ring
  have hG1 : ∀ J, ‖G J‖ ≤ 1 := fun J => by
    simp only [hGdef, norm_mul, norm_charAt hq, mul_one]; exact hf _
  have e1 : (∫ J, G J ∂F.letters) =
      ∫ J, G (F.extendWord fun i : Fin n => J i) ∂F.letters :=
    integral_congr_ae (ae_of_all _ hGr)
  have e2 : (∫ J, Real.cos (Real.pi * ε) ^ (F.availGoodCount a b k ε lam c n J) ∂F.letters) =
      ∫ J, Real.cos (Real.pi * ε) ^
        (F.availGoodCount a b k ε lam c n (F.extendWord fun i : Fin n => J i)) ∂F.letters :=
    integral_congr_ae (ae_of_all _ fun J => congrArg _ (hCr J))
  rw [e1, e2, F.integral_comp_restrict n (fun w => G (F.extendWord w)),
    F.integral_comp_restrict n
      (fun w => Real.cos (Real.pi * ε) ^ (F.availGoodCount a b k ε lam c n (F.extendWord w))),
    F.sum_eq_sum_mul_prod a b k ℓ ξ n G hG _ le_rfl, norm_smul, smul_eq_mul,
    Real.norm_of_nonneg (by have := F.p_pos_real; positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_))
    (by have := F.p_pos_real; positivity)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hG1 _)).trans
    (F.norm_prod_flipFactor_le hF hlam hc hε0.le n _)

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
