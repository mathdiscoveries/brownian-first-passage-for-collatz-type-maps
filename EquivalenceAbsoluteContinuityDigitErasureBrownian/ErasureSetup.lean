/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Singular
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Set-up for the Fourier argument (§2 of the written proof)

* `Table.dstar`: the largest exponent `d* = max_j d_j`.
* `charAt q ℓ ξ x`: the additive character `e(ξ x / q^ℓ)` of `ℤ_q`.
* `Table.badPair`, `Table.goodStartCount`: the bad pairs of the set-up for a character and the
  number of good starts on the grid `hℤ_{≥0}`, `h = 2k + 2`.
* `Table.ManyGoodStarts F k` (the conclusion of Lemma 5) and `Table.MarkedCharacterBound F k`
  (the conclusion of Lemma 6), stated once so that the later lemmas can refer to them.
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology

/-- The additive character `x ↦ e(ξ x / q^ℓ) = exp(2πi ξ x / q^ℓ)` of `ℤ_q`, computed from an
integer representative of `x mod q^ℓ` (the value does not depend on the representative). -/
noncomputable def charAt (q ℓ : ℕ) (ξ : ℤ) (x : QAdic q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    (((ξ * Quotient.out (AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ ℓ x) : ℤ) : ℂ) /
      ((q : ℂ) ^ ℓ)))

namespace Table

/-- The largest exponent `d* = max_j d_j`. -/
def dstar (F : Table) : ℕ := Finset.univ.sup F.d

/-- A pair `(i, s)` is bad for the level `λ`, the integer `c` and the threshold `ε` if some
integer `z ≡ c p^{-s} (mod q^{λ-i})` has `|z| < ε q^{λ-i}`, that is, `z p^s ≡ c`. -/
def badPair (F : Table) (ε : ℝ) (lam : ℕ) (c : ℤ) (i s : ℕ) : Prop :=
  ∃ z : ℤ, (F.q : ℤ) ^ (lam - i) ∣ z * (F.p : ℤ) ^ s - c ∧
    |(z : ℝ)| < ε * (F.q : ℝ) ^ (lam - i)

/-- The number of grid times `t = h j` (`h = 2k + 2`) with `t + h ≤ τ λ`, `S_t < λ` and
`(S_t, t + h)` not bad: the good starts of Lemma 5. -/
noncomputable def goodStartCount (F : Table) (k : ℕ) (ε τ : ℝ) (lam : ℕ) (c : ℤ)
    (J : ℕ → Fin F.p) : ℕ := by
  classical
  exact ((Finset.range (⌊τ * lam⌋₊ + 1)).filter fun j =>
    ((((2 * k + 2) * j + (2 * k + 2) : ℕ) : ℝ) ≤ τ * lam) ∧
      F.expSum ((2 * k + 2) * j) J < lam ∧
      ¬ F.badPair ε lam c (F.expSum ((2 * k + 2) * j) J) ((2 * k + 2) * j + (2 * k + 2))).card

/-- The conclusion of Lemma 5 for the word length `k`: for every `K ≥ (2k+2) max(1, d*)` and
`ε > 0` with `2 ε p^K q^K < 1`, and every `A, K₀ > 0`, there are `τ ∈ (0, 1/μ)`, `λ₀` and `C`
with `P(#good starts < K₀ log λ) ≤ C λ^{-A}` for every `λ ≥ λ₀` and every `c` with `q ∤ c`. -/
def ManyGoodStarts (F : Table) (k : ℕ) : Prop :=
  ∀ (K : ℕ) (ε : ℝ), (2 * k + 2) * max 1 F.dstar ≤ K → 0 < ε →
    2 * ε * (F.p : ℝ) ^ K * (F.q : ℝ) ^ K < 1 →
    ∀ A K₀ : ℝ, 0 < A → 0 < K₀ → ∃ τ : ℝ, 0 < τ ∧ τ < 1 / F.mu ∧ ∃ lam₀ : ℕ, ∃ C : ℝ,
      ∀ lam : ℕ, lam₀ ≤ lam → ∀ c : ℤ, ¬ (F.q : ℤ) ∣ c →
        F.letters.real {J | (F.goodStartCount k ε τ lam c J : ℝ) < K₀ * Real.log lam} ≤
          C * (lam : ℝ) ^ (-A)

/-- The conclusion of Lemma 6 for the word length `k`: for every `E > 0` there are
`τ_E ∈ (0, 1/μ)` and `C_E` such that `|E[f(M⁰_{n,k}) e(ξ B_n / q^ℓ)]| ≤ C_E ℓ^{-E}` for all
`ℓ ≥ 1`, all `n ≥ τ_E ℓ`, every integer `ξ` with `q ∤ ξ` and every `f` with `|f| ≤ 1` on the
marks. The marks `M⁰_{n,k}` are `F.marks k 0 n 1`, whose reversed prefix is empty. -/
def MarkedCharacterBound (F : Table) (k : ℕ) : Prop :=
  ∀ E : ℝ, 0 < E → ∃ τ : ℝ, 0 < τ ∧ τ < 1 / F.mu ∧ ∃ C : ℝ, ∀ ℓ n : ℕ, 1 ≤ ℓ → τ * ℓ ≤ n →
    ∀ ξ : ℤ, ¬ (F.q : ℤ) ∣ ξ → ∀ f : Marks F.p k → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      ‖∫ J, f (F.marks k 0 n 1 J) * charAt F.q ℓ ξ (F.offset n J) ∂F.letters‖ ≤
        C * (ℓ : ℝ) ^ (-E)

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
