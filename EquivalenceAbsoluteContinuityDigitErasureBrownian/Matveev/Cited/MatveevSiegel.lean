/-
Copyright (c) 2026 Tyler B. Hughes (adaptations).
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for Lean 4.35 from Javier Cobos del Álamo and the lean-matveev-theorem contributors,
https://github.com/jcobosmeta/lean-matveev-theorem at f01066a577bb91287ca1b2005abcf399ddfd05b8.
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Matveev.SiegelWeighted
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs


/-!
# Siegel's lemma for restricted weights (Matveev, Part II, Lemma 13.1)

In Part II [M] (Izv. Math. 64:6, 2000), Lemma 13.1 is the corrected version of
Theorem 3 of [8] (Matveev, 1993). The original Theorem 3 gives
`γ ≤ ½√n |Δ(K)|^{1/(2D)}` for `n ≥ 4` unknowns. Part II writes `J` for the number of
unknowns and drops the factor of one half in (13.2), as explained in Remark 13.1.

`Matveev/SiegelWeighted.lean` proves (13.1) with the corrected constant (13.2) for
restricted weights only. Each unknown has one positive weight, the same at every
archimedean place, with trivial weights at the finite places.

Let `K` be a number field of degree `D` with discriminant `Δ(K)`.
Let `a_i · p = 0` (`1 ≤ i ≤ I`) be a system of linear equations over `K` in `J > I` unknowns. Let
the weights be `q_j > 0`, `q = (q₁ ⋯ q_J)^{1/J}`, and let `𝒬'` be the reciprocal weights. Then
there is a solution `p ∈ K^J ∖ 0` with

`‖p‖_𝒬 ≤ γ (q^{−J} ∏_{i=1}^{I} max{q, ‖a_i‖_{𝒬'}})^{1/(J−I)}`,        (13.1)

and one may always take `γ = √J |Δ(K)|^{1/(2D)}` (13.2), whatever the rank of the system.

Transcription notes.
* For these weights, as in [M] (15.1), the geometric mean
  `(∏_σ q_{j,σ})^{1/D}` equals `q_j`.
* `‖p‖_𝒬` uses the weights `q_j^{−1}` (`‖p‖^{(σ)} = (Σ|p_j|²_σ q_j^{−2})^{1/2}`), and
  `‖a‖_{𝒬'}` uses `q_j`. With `q_j = q` constant, (13.1) is the usual
  `‖p‖ ≤ γ (∏ max{1, ‖a_i‖})^{1/(J−I)}`.
* `wLen` is the `D`-th power of [M]'s length, hence the exponents `1/D`.
* The original transcription followed [M] because [8] was then unavailable.
  `sources/references-checked.md` now records both Russian texts, [8] p. 30 and [M] p. 154.
-/

@[expose] public section

open NumberField Real

namespace Matveev

/-- [M] Lemma 13.1 with the corrected constant (13.2) for restricted weights. -/
theorem matveev_lemma131 {K : Type*} [Field K] [NumberField K] {I J : Type*} [Fintype I]
    [Fintype J] (hIJ : Fintype.card I < Fintype.card J) (a : I → J → K) (q : J → ℝ)
    (hq : ∀ j, 0 < q j) :
    ∃ p : J → K, p ≠ 0 ∧ (∀ i, ∑ j, a i j * p j = 0) ∧
      wLen (fun j ↦ (q j)⁻¹) p ^ (1 / (Module.finrank ℚ K : ℝ)) ≤
        √(Fintype.card J : ℝ) * |(discr K : ℝ)| ^ (1 / (2 * (Module.finrank ℚ K : ℝ))) *
          ((∏ j, q j)⁻¹ * ∏ i, max ((∏ j, q j) ^ (1 / (Fintype.card J : ℝ)))
              (wLen q (a i) ^ (1 / (Module.finrank ℚ K : ℝ)))) ^
            (1 / ((Fintype.card J : ℝ) - Fintype.card I)) :=
  SiegelBV.siegel_weighted hIJ a q hq

end Matveev
