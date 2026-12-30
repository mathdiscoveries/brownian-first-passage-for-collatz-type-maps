/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TerminalMarginal

/-!
# Disintegration of the terminal marginal over reversed prefixes
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- The expectation of the shell weight at a single time given a fixed
prefix of length b. The suffix length is n−b, used only for n ≥ b. -/
noncomputable def shellSlice (Δ r : ℝ) (b n : ℕ) (J : ℕ → Fin F.p) : ℝ :=
  ∑ u : Fin (n-b) → Fin F.p, ((F.p : ℝ)^(n-b))⁻¹ *
    shellWeight (F.idealDecrease b J + F.idealDecrease (n-b) (F.extendWord u) - Δ - r)

/-- Prefix contribution including the probability of the prefix and
the inverse height factor. The factor 1/v is applied after summing in time. -/
noncomputable def prefixWeight (Y : ℝ) (m a b y : ℕ) (J : ℕ → Fin F.p) : ℝ :=
  if ∀ i, 1 ≤ i → i ≤ a → Real.log (Y/y) < F.idealDecrease i J then
    ((F.p : ℝ)^b)⁻¹ * residueDensity F.q m y (F.offset b J) / y
  else 0

/-- Separate the crossing constraint and the residue class from the shell test. -/
theorem front_join (X Y : ℝ) (m y : ℕ) {a b : ℕ} (ha : a ≤ b)
    (l : ℕ) (J U : ℕ → Fin F.p) :
    let Z := joinSeq b J U
    F.frontTest X Y (b+l) a (fun _ _ => 1) Z y * ((F.p : ℝ)^(b+l))⁻¹ *
      residueDensity F.q m y (F.offset b Z) / y =
    F.prefixWeight Y m a b y J * (((F.p : ℝ)^l)⁻¹ *
      shellWeight (F.idealDecrease b J + F.idealDecrease l U - Real.log (X/Y) - Real.log (Y/y))) := by
  dsimp only
  have hh : (∀ i, 1 ≤ i → i ≤ a → Real.log (Y/y) < F.idealDecrease i (joinSeq b J U)) ↔
      (∀ i, 1 ≤ i → i ≤ a → Real.log (Y/y) < F.idealDecrease i J) := by
    refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi => ?_
    rw [idealDecrease,idealDecrease,F.expSum_joinSeq_le (hi.trans ha)]
  have hd : F.idealDecrease (b+l) (joinSeq b J U) =
      F.idealDecrease b J + F.idealDecrease l U := by
    simp only [idealDecrease,F.expSum_joinSeq,Nat.cast_add]
    ring
  have ho : F.offset b (joinSeq b J U) = F.offset b J :=
    F.offset_congr fun i hi => by simp [joinSeq,hi]
  simp only [frontTest,prefixWeight,hh,hd,ho,pow_add,mul_inv]
  split <;> ring

/-- Exchange the sums over letters and heights at one time. -/
theorem bandForm_split (X Y : ℝ) (m : ℕ) (S : Finset ℕ) {a b n : ℕ}
    (ha : a ≤ b) (hb : b ≤ n) :
    F.bandForm S n (F.frontTest X Y n a (fun _ _ => 1)) (fun _ => m) (F.offset b) =
      ∑ w : Fin b → Fin F.p, ∑ y ∈ S, F.prefixWeight Y m a b y (F.extendWord w) *
        F.shellSlice (Real.log (X/Y)) (Real.log (Y/y)) b n (F.extendWord w) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hb
  let g := fun J => ∑ y ∈ S, F.frontTest X Y (b+l) a (fun _ _ => 1) J y *
    ((F.p : ℝ)^(b+l))⁻¹ * residueDensity F.q m y (F.offset b J) / y
  have hg (J U : ℕ → Fin F.p) (he : ∀ i < b+l, J i = U i) : g J = g U := by
    refine sum_congr rfl fun y _ => ?_
    have hh (i) (hi : i ≤ b+l) : F.idealDecrease i J = F.idealDecrease i U := by
      rw [idealDecrease,idealDecrease,F.expSum_congr he i hi]
    have ho := F.offset_congr (n := b) (J := J) (J' := U) fun i hi => he i (by omega)
    have hc : (∀ i, 1 ≤ i → i ≤ a → Real.log (Y/y) < F.idealDecrease i J) ↔
        (∀ i, 1 ≤ i → i ≤ a → Real.log (Y/y) < F.idealDecrease i U) := by
      refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi => ?_
      rw [hh i (by omega)]
    simp only [frontTest,hc,hh _ le_rfl,ho]
  change (∑ w : Fin (b+l) → Fin F.p, g (F.extendWord w)) = _
  rw [F.sum_words_split b l g hg]
  refine sum_congr rfl fun w _ => ?_
  unfold g
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have h := sum_congr (s₁ := (univ : Finset (Fin l → Fin F.p))) rfl
    (fun u _ => F.front_join X Y m y ha l (F.extendWord w) (F.extendWord u))
  rw [shellSlice, show b+l-b = l by omega, mul_sum]
  exact h
end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
