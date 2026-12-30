/-
Copyright (c) 2026 Tyler B. Hughes (adaptations).
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for Lean 4.35 from Javier Cobos del Álamo and the lean-matveev-theorem contributors,
https://github.com/jcobosmeta/lean-matveev-theorem at f01066a577bb91287ca1b2005abcf399ddfd05b8.
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Matveev.Lemma161
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Matveev.SmallCircle
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Matveev.InterpFormula
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp


/-!
# Bounds from [M] (16.1) and Lemma 16.1 (16.3)

`interp_bound` proves the estimate from the Hermite interpolation formula (16.1)
for entire functions with interpolation nodes in arithmetic progression.
`lemma161_small_circle` proves the estimate for `P` underlying (16.3).
The references are to E. M. Matveev, Izv. Math. 64:6 (2000) ([M]), §16, p. 1250.

Let `P(z) = ∏_{x∈𝒳}(z − x)` and `Q = P^{T+1}`. The classical formula (16.1)
expresses `f(z)` in terms of a contour integral and the derivatives of `f` at the nodes.

Take `f` entire (`Differentiable ℂ f`) and `𝒳 = {apPt X δ k : k < X}` with `δ > 0`.
Suppose:
* `|Q(z)/Q(ζ)||f(ζ)| ≤ B₁` on `|ζ| = R`, and `|Q(z)/Q(ξ)| ≤ B₂` on the circles `|ξ − x| = r`;
* `0 < r ≤ δ/2`, `|z| < R`, the discs `|ξ − x| ≤ r` lie inside `|ξ| < R`, and `|z − x| ≥ 2r`.

Then
`|f(z)| ≤ (R/(R − |z|)) B₁ + Σ_{x∈𝒳} Σ_{τ≤T} (|f^{(τ)}(x)|/τ!) r^τ B₂`.
On each small circle, `|ζ − z| ≥ |z − x| − r ≥ r`.

For (16.3), take `X ≥ 1` and the symmetric progression `c_k = (k − (X − 1)/2)δ`
for `0 ≤ k < X`. Let `z ∈ ℝ ∖ 𝒳`, `z₀ = max(|z|, ½δX)` and
`r = ½ min(δ, min_x |z − x|)`. For `ζ` on any circle `|ζ − x| = r`,
`lemma161_small_circle` gives `|P(z)/P(ζ)| ≤ (2ez₀/(δX))^X`. Raising this bound
to the power `T + 1` gives (16.3) for `Q`. Similarly, `norm_apP_le` gives the
bound for `P` underlying (16.2).

Transcription notes.
* (16.3) was checked numerically for `X ≤ 15`, `δ ∈ {0.7, 1, 2}` and a grid of `z` (worst
  ratio `0.74`).
* [M] quotes (16.3) from [1] Lemma 9.1. The proof of the bound for `P` in
  `Matveev/SmallCircle.lean` was found without [1] (blueprint `docs/blueprint/small-circle.md`).
* `Matveev/InterpFormula.lean` derives the bound directly from
  `InterpFormula.circle_eq_sum`, a residue theorem for `F/W` with `F` entire and
  `W` a product of linear factors.
-/

@[expose] public section

open Finset

namespace Matveev

/-- **The bound from the interpolation formula (16.1)** (proved in `Matveev/InterpFormula.lean`).
Here `Q = (apPc X δ)^{T+1}`. -/
theorem interp_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) (X T : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} {r R B₁ B₂ : ℝ} (hr : 0 < r) (hrδ : r ≤ δ / 2) (hzR : ‖z‖ < R)
    (hdisc : ∀ k < X, |apPt X δ k| + r < R) (hz : ∀ k < X, 2 * r ≤ ‖z - (apPt X δ k : ℂ)‖)
    (hB₁ : ∀ ζ : ℂ, ‖ζ‖ = R →
      ‖apPc X δ z ^ (T + 1)‖ * ‖f ζ‖ ≤ B₁ * ‖apPc X δ ζ ^ (T + 1)‖)
    (hB₂ : ∀ k < X, ∀ ξ : ℂ, ‖ξ - (apPt X δ k : ℂ)‖ = r →
      ‖apPc X δ z ^ (T + 1)‖ ≤ B₂ * ‖apPc X δ ξ ^ (T + 1)‖) :
    ‖f z‖ ≤ R / (R - ‖z‖) * B₁ +
      ∑ k ∈ range X, ∑ τ ∈ range (T + 1),
        ‖iteratedDeriv τ f (apPt X δ k : ℂ)‖ / τ.factorial * r ^ τ * B₂ :=
  InterpFormula.interp_bound' hf X T hδ hr hrδ hzR hdisc hz hB₁ hB₂

/-- The bound for `P` giving [M] Lemma 16.1, (16.3), on raising to the power `T + 1`. -/
theorem lemma161_small_circle (X : ℕ) (hX : 1 ≤ X) {δ : ℝ} (hδ : 0 < δ) {z : ℝ}
    (hz : ∀ k < X, z ≠ apPt X δ k) (k : ℕ) (hk : k < X) {ξ : ℂ}
    (hξ : ‖ξ - (apPt X δ k : ℂ)‖ =
      1 / 2 * min δ ((range X).inf' (nonempty_range_iff.mpr (by omega)) fun j ↦ |z - apPt X δ j|)) :
    ‖apPc X δ (z : ℂ)‖ ≤
      (2 * Real.exp 1 * max |z| ((X : ℝ) / 2 * δ) / (δ * X)) ^ X * ‖apPc X δ ξ‖ :=
  SmallCircle.small_circle X hX hδ hz k hk hξ

end Matveev
