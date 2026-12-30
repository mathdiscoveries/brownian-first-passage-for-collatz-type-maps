/-
Copyright (c) 2026 Tyler B. Hughes (adaptations).
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for Lean 4.35 from Javier Cobos del Álamo and the lean-matveev-theorem contributors,
https://github.com/jcobosmeta/lean-matveev-theorem at f01066a577bb91287ca1b2005abcf399ddfd05b8.
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Matveev.KummerProof


/-!
# Linear independence of square roots (Kummer theory)

✅ **Formerly cited, now proved: the consequence for square roots stated below**
(`Matveev/KummerProof.lean`, 2026-11-30). [M] Lemma 18.1 rests on [15] Lemma 3 (Kummer theory for one radical
at a time, used inductively); neither is proved here. We need the classical consequence for exponent 2 that
is used in (18.3)–(18.4):

Let `f : K →+* F` be an embedding of fields of characteristic zero, and let `β_c ∈ F` (`c ∈ C`)
be nonzero with `β_c² ∈ f(K)` and `β_c ∉ f(K)·β_{c'}` for `c ≠ c'`. Then the `β_c` are
linearly independent over `K`: `Σ_{c∈S} f(a_c)β_c = 0` forces `a_c = 0`.

(It follows from the degree statement `[K(B) : K] = |B K^×/K^×|` for a group `B` of square roots, e.g.
Lang, *Algebra*, Ch. VI §8, which is not proved here; for `p = 2` it is [15] Lemma 3 applied inductively. Mathlib v4.36's
`FieldTheory/KummerExtension.lean` treats a single radical.)
-/

@[expose] public section

namespace Matveev

/-- **Square roots in distinct classes are linearly independent** (Kummer theory; proved in
`Matveev/KummerProof.lean`). -/
theorem kummer_sqrt_indep {K F : Type*} [Field K] [Field F] [CharZero F] (f : K →+* F)
    {C : Type*} [DecidableEq C] (β : C → F) (hβ0 : ∀ c, β c ≠ 0)
    (hsq : ∀ c, ∃ a : K, β c ^ 2 = f a)
    (hdist : ∀ c c', c ≠ c' → ∀ a : K, β c ≠ f a * β c')
    (S : Finset C) (a : C → K) (hrel : ∑ c ∈ S, f (a c) * β c = 0) :
    ∀ c ∈ S, a c = 0 :=
  KummerProof.kummer_sqrt_indep' f β hβ0 hsq hdist S a hrel

end Matveev
