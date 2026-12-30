/-
Copyright (c) 2026 Tyler B. Hughes (adaptations).
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for Lean 4.35 from Javier Cobos del Álamo and the lean-matveev-theorem contributors,
https://github.com/jcobosmeta/lean-matveev-theorem at f01066a577bb91287ca1b2005abcf399ddfd05b8.
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Matveev.PsiRecurrence
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Matveev.PsiTable


/-!
# The Rosser–Schoenfeld bound for `ψ`

`rosser_schoenfeld_psi` proves the weak inequality `ψ(n) ≤ 1.03883 n` for natural
numbers, with `ψ` defined by Mathlib's `Chebyshev.psi`. J. B. Rosser and L. Schoenfeld,
*Approximate formulas for some functions of prime numbers*, Illinois J. Math. 6
(1962), 64–94, Theorem 12, give the strict bound `ψ(x) < 1.03883 x` for real `x > 0`.

* `n ≤ 524288`: `Matveev/PsiFinite.lean` and `Matveev/PsiTable.lean`, by kernel computation.
* All `n`: `Matveev/PsiRecurrence.lean`, with the weights of `Matveev/RS12Weights.lean`.

The bound was first proved in Lean in hakonlonmo's fork of PrimeNumberTheoremAnd, ported to
teorth/IEANTN (`RosserSchoenfeld1962.v1`) by Akula. The strategy and the weights are theirs; see
`docs/blueprint/rosser-schoenfeld.md` for what differs.

It is the analytic half of [M] Lemma 8.1 (8.2); the algebraic half is `Matveev/LcmHasse.lean`.
-/

@[expose] public section

namespace Matveev

/-- **Rosser–Schoenfeld**: `ψ(n) ≤ 1.03883 n`. -/
theorem rosser_schoenfeld_psi (n : ℕ) : Chebyshev.psi n ≤ 1.03883 * n :=
  RS12.psi_le_of_finite (fun m hm ↦ PsiFinite.psi_finite m (hm.trans (by norm_num))) n

end Matveev
