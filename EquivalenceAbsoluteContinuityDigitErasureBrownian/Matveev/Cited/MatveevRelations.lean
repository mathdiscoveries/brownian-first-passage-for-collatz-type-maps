/-
Copyright (c) 2026 Tyler B. Hughes (adaptations).
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for Lean 4.35 from Javier Cobos del Álamo and the lean-matveev-theorem contributors,
https://github.com/jcobosmeta/lean-matveev-theorem at f01066a577bb91287ca1b2005abcf399ddfd05b8.
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Matveev.SmallRelations


/-!
# Small integer relations among logarithms (the last bound of [M] (21.5))

`matveev_small_relations` proves the last bound of (21.5), `∏ X_i ≤ 4 √n (n R)^{r/2} A₁ ⋯ Aₙ`, for nonzero
logarithms and every `r < n`, by the argument in `Matveev/SmallRelations.lean`. The sharper first bound of
(21.5) is not proved. The following ingredients describe Matveev's own
derivation in Izv. Math. 64:6 (2000), 1217–1269 ([M]), §21, p. 1264.

* Lemma 4.3 (= [8]: Matveev 1993, Theorem 2), inequality (4.1): a lattice
  `M = ⟨v₁, …, vₙ⟩_ℤ` of rank `r < n` with `0 < ‖v_j‖ ≤ A_j` has `n − r` independent integer
  relations `Σ_j m_{i,j} v_j = 0` with
  `∏_i max_j{|m_{i,j}| A_j} ≤ (n choose r)^{1/2} B(‖·‖, r)/Vol_r M · A₁ ⋯ Aₙ`;
* Lemma 5.3, (5.7) (proved in [M] §22, via (5.5) and Prop. 5.2, for which [M] credits a sharper
  estimate to [11]: Matveev 1996, Cor. 4):
  `B(‖·‖, r)/Vol_r M ≤ 2.2 (r/2)! (3/π)^{r/2} ((9/8) D^{3/2} ln(eD))^r`;
* the numerical bound `… ≤ 4 √n (n R)^{r/2} A₁ ⋯ Aₙ`, `R = D³ ln²(eD)` (`Crel`).

Transcription notes.
* [M] applies Lemma 4.3 in the space `E_κ(K)` of §5 to the images `v_j` of `α_j` (with the fixed
  logarithms `ln α_j`), with the norm `H_κ(v_j) = max{D h(α_j), |ln α_j|} ≤ A_j`. A relation
  `Σ m_j v_j = 0` holds iff `Σ m_j ln α_j = 0` (then `∏ α_j^{m_j} = 1`, so the other coordinates
  vanish too), and the rank of `M` is the dimension `r` of the `ℚ`-span of the `ln α_j`.
* [M] states (21.5) for `1 < r < n`. We also use it for `r = 1` (for the rank `r − 1` of the
  logarithms other than an essential one). There the first inequality of (21.5) gives
  `2.2 · √3 · √n · (9/8) D^{3/2} ln(eD) · Γ(3/2)/√π · Ω ≈ 2.14 √n √R Ω ≤ 4 √n (n R)^{1/2} Ω`.
* [M] states (5.7) for `K ≠ ℚ`. For `K = ℚ`, [M] uses (5.6),
  `Vol_r M ≥ P₁ ⋯ P_r` (logarithms of primes, with `π` inserted). (21.5) is written without
  distinguishing the two cases, and for `D = 1` (`R = 1`) the bound `4 √n n^{r/2}` follows from
  (5.6) by the same estimate.
-/

@[expose] public section

open NumberField Height Real

namespace Matveev

/-- ✅ **Small relations** (the last bound of [M] (21.5); see the module docstring). For nonzero logarithms
`ℓ_j` of `σ α_j` with `A_j ≥ max{D h(α_j), |ℓ_j|}` and `ℚ`-span of dimension `r < n`,
there are `n − r` independent integer relations whose weighted
sizes `X_i ≥ max_j |m_{i,j}| A_j` have product at most `4 √n (n R)^{r/2} A₁ ⋯ Aₙ`. -/
theorem matveev_small_relations {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hℓ0 : ∀ j, ℓ j ≠ 0)
    (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j)
    (r : ℕ) (hr : Module.finrank ℚ (Submodule.span ℚ (Set.range ℓ)) = r)
    (hrn : r < Fintype.card ι) :
    ∃ (m : Fin (Fintype.card ι - r) → ι → ℤ) (X : Fin (Fintype.card ι - r) → ℝ),
      LinearIndependent ℤ m ∧ (∀ i, ∑ j, (m i j : ℂ) * ℓ j = 0) ∧
      (∀ i, 0 ≤ X i) ∧ (∀ i j, (|m i j| : ℝ) * A j ≤ X i) ∧
      ∏ i, X i ≤ Crel (Fintype.card ι) r (Module.finrank ℚ K) * ∏ j, A j :=
  SmallRelations.small_relations σ α ℓ hℓ hℓ0 A hA r hr hrn

end Matveev
