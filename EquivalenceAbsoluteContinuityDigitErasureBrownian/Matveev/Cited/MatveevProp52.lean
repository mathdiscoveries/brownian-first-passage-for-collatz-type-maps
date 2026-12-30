/-
Copyright (c) 2026 Tyler B. Hughes (adaptations).
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for Lean 4.35 from Javier Cobos del Álamo and the lean-matveev-theorem contributors,
https://github.com/jcobosmeta/lean-matveev-theorem at f01066a577bb91287ca1b2005abcf399ddfd05b8.
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Matveev.MahlerBound


/-!
# A lower bound for a single logarithm ([M] (5.3))

`matveev_53` proves inequality (5.3) of E. M. Matveev, Izv. Math. 64:6 (2000)
([M], §5, p. 1228). It applies `MahlerBound.one_div_max_le`, proved independently in
`Matveev/MahlerBound.lean`. For a number field of degree `D` and a nonzero logarithm
`ℓ` of `σ α`, it takes `A = max{D h(α), |ℓ|}` in

`1/A ≤ 1.5 D ln(eD)`        (5.3).

Increasing `A` preserves the inequality. Here `D h(α) = logHeight₁ α`.

For `α ∈ K*` of degree `d > 1`, (5.3) is a weaker consequence of Proposition 5.2.
The proposition gives `max{d h(α), |ln α|} ≥ 8/(9 d ln(2.2 d))`. The comparison uses
`D h(α) ≥ d h(α)` and `(9/8) d ln(2.2 d) ≤ 1.5 D ln(eD)` since `d ≤ D`.
Every logarithm has modulus at least that of the principal logarithm.
The proof here establishes only (5.3).
For one logarithm, [M] credits [11] (Matveev 1996, Corollary 4) with a somewhat more precise estimate.
See the excerpt from [M], Russian edition, pp. 136–137, in `sources/references-checked.md`.

For `d = 1`, including `D = 1`, the bound follows separately. If `α = ±1`, then
`ℓ ∈ iπℤ ∖ 0` gives `|ℓ| ≥ π`. Otherwise `D h(α) ≥ ln 2 > 2/3`.
-/

@[expose] public section

open NumberField Height Real

namespace Matveev

/-- ✅ **[M] (5.3)** (see the module docstring): `1/max{D h(α), |ℓ|} ≤ 1.5 D ln(eD)` for a
nonzero logarithm `ℓ` of `σα`. -/
theorem matveev_53 {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) (x : K) (ℓ : ℂ)
    (hℓ : Complex.exp ℓ = σ x) (hℓ0 : ℓ ≠ 0) :
    1 / max (logHeight₁ x) ‖ℓ‖ ≤
      1.5 * Module.finrank ℚ K * log (exp 1 * Module.finrank ℚ K) :=
  MahlerBound.one_div_max_le σ x ℓ hℓ hℓ0

end Matveev
