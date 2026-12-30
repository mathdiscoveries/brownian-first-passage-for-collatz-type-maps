/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ErasureSetup
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Singular

/-!
# The one-digit distance of Lemma 7, in finite form

Step 1 of Lemma 7 bounds `Θ_ℓ(n) = TV((M⁰, E_ℓ U_n), (M⁰, E_{ℓ-1} U_n))`. The Lean works with
`Table.oneDigitTV k n ℓ`, the unhalved `ℓ¹` sum, which is `2 Θ_ℓ(n)`; the bounds below are stated
for it. Given the letters,
`E_ℓ U_n` and `E_{ℓ-1} U_n` have the same law when `S_n < ℓ`, so only the words with `S_n ≥ ℓ`
contribute, and on them the distance is that between the law of `B_n mod q^ℓ` and its average
over the top digit.

* `Table.digitMass k n ℓ μ v`: the probability that the marks `M⁰_{n,k}` (`Table.marks k 0 n 1`,
  whose reversed prefix is empty) equal `μ`, that `S_n ≥ ℓ` and that `B_n ≡ v (mod q^ℓ)`, as an
  average over the words of length `n`.
* `Table.oneDigitTV k n ℓ`: the sum over the marks `μ` taken by words of length `n` and over
  `v ∈ {0, …, q^ℓ - 1}` of `|ν(μ, v) − (1/q) Σ_{j<q} ν(μ, (v mod q^{ℓ-1}) + j q^{ℓ-1})|`, with
  `ν = Table.digitMass k n ℓ`.
* `Table.OneDigitBound k`: the conclusion of Step 1 of Lemma 7, `Table.oneDigitTV k n ℓ ≤ C_A ℓ^{-A}` for all
  `n ≥ 1`, `ℓ ≥ 2`.
* `Table.MiddleRangeBound k`: the conclusion of Steps (1c)–(1d) of Lemma 7: for every `A > 0`
  some `η > 0` and `C` give `Table.oneDigitTV k n ℓ ≤ C ℓ^{-A}` for `ℓ ≥ 2` and
  `(1 − η) ℓ / μ ≤ n ≤ ⌈2 ℓ / μ⌉`.
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

namespace Table

variable (F : Table)

/-- `ν(μ, v) = P(M⁰_{n,k} = μ, S_n ≥ ℓ, B_n ≡ v mod q^ℓ)`, as the number of words `w` of length
`n` with these properties divided by `p^n`. -/
noncomputable def digitMass (k n ℓ : ℕ) (μ : Marks F.p k) (v : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun w : Fin n → Fin F.p =>
    F.marks k 0 n 1 (F.extendWord w) = μ ∧ ℓ ≤ F.expSum n (F.extendWord w) ∧
      AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ ℓ (F.offset n (F.extendWord w)) =
        Submodule.Quotient.mk (v : ℤ)).card : ℝ) / (F.p : ℝ) ^ n

/-- `2 Θ_ℓ(n)` (the unhalved `ℓ¹` one-digit discrepancy) in finite form: the sum over the marks `μ` of
the words of length `n` and over
`v < q^ℓ` of `|ν(μ, v) − (1/q) Σ_{j<q} ν(μ, (v mod q^{ℓ-1}) + j q^{ℓ-1})|`, `ν = digitMass`. -/
noncomputable def oneDigitTV (k n ℓ : ℕ) : ℝ := by
  classical
  exact ∑ μ ∈ Finset.univ.image (fun w : Fin n → Fin F.p => F.marks k 0 n 1 (F.extendWord w)),
    ∑ v ∈ Finset.range (F.q ^ ℓ),
      |F.digitMass k n ℓ μ v - (∑ j ∈ Finset.range F.q,
        F.digitMass k n ℓ μ (v % F.q ^ (ℓ - 1) + j * F.q ^ (ℓ - 1))) / F.q|

/-- The conclusion of Step 1 of Lemma 7 for the word length `k`: for every `A > 0` there is `C`
with `Table.oneDigitTV k n ℓ ≤ C ℓ^{-A}` (that is, `2 Θ_ℓ(n) ≤ C ℓ^{-A}`) for all `n ≥ 1` and `ℓ ≥ 2`. -/
def OneDigitBound (k : ℕ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ n ℓ : ℕ, 1 ≤ n → 2 ≤ ℓ → F.oneDigitTV k n ℓ ≤ C * (ℓ : ℝ) ^ (-A)

/-- The conclusion of Steps (1c)–(1d) of Lemma 7 for the word length `k`: for every `A > 0` there
are `η > 0` and `C` with `Table.oneDigitTV k n ℓ ≤ C ℓ^{-A}` (that is, `2 Θ_ℓ(n) ≤ C ℓ^{-A}`) for all
`ℓ ≥ 2` and all `n` with
`(1 − η) ℓ / μ ≤ n ≤ ⌈2 ℓ / μ⌉`. -/
def MiddleRangeBound (k : ℕ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ η C : ℝ, 0 < η ∧ ∀ ℓ n : ℕ, 2 ≤ ℓ → (1 - η) * ℓ / F.mu ≤ n →
    n ≤ ⌈2 * ℓ / F.mu⌉₊ → F.oneDigitTV k n ℓ ≤ C * (ℓ : ℝ) ^ (-A)

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
