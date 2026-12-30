/-
Copyright (c) 2026 Tyler B. Hughes (adaptations).
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for Lean 4.35 from Javier Cobos del Álamo and the lean-matveev-theorem contributors,
https://github.com/jcobosmeta/lean-matveev-theorem at f01066a577bb91287ca1b2005abcf399ddfd05b8.
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Matveev.BlichfeldtProof


/-!
# Blichfeldt's theorem, counting form ([M] §10)

`blichfeldt_count` proves the weak counting bound for lattices containing `ℤⁿ`
with finite index (`Matveev/BlichfeldtProof.lean`).
[M] §10 cites Blichfeldt's theorem from [7] (Cassels, *An introduction to the geometry
of numbers*, Ch. 3, Theorem 1). For a lattice `Λ ⊆ ℝⁿ` of covolume `d` and a bounded
measurable set `S`, some translate `Λ + v₀` meets `S` in at least `vol(S)/d` points.

Here `Λ ⊇ ℤⁿ` has finite index `N = [Λ : ℤⁿ]`, so `d = 1/N` and the bound is `N vol(S)`. [M]
states it with a strict `>`; the `≥` form suffices for §10, where it gives
`|L₀| ≥ (½nη)^{−κ}(N/Ω) Lⁿ`.
-/

@[expose] public section

open MeasureTheory

namespace Matveev

/-- **Blichfeldt** (counting form; proved in `Matveev/BlichfeldtProof.lean`). -/
theorem blichfeldt_count {ι : Type*} [Fintype ι] (Λ : AddSubgroup (ι → ℝ))
    (hΛ : intLattice ι ≤ Λ) (hN : (intLattice ι).relIndex Λ ≠ 0) (S : Set (ι → ℝ))
    (hS : MeasurableSet S) (hSb : Bornology.IsBounded S) :
    ∃ (v₀ : ι → ℝ) (P : Finset (ι → ℝ)), (↑P ⊆ S) ∧ (∀ p ∈ P, p - v₀ ∈ Λ) ∧
      ((intLattice ι).relIndex Λ : ENNReal) * volume S ≤ P.card :=
  BlichfeldtProof.blichfeldt_count' Λ hΛ hN S hS hSb

end Matveev
