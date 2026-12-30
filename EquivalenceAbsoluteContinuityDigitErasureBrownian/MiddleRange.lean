/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.SplitMass
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.SplitScale
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.DigitEstimate
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ErasureSteps

/-!
# Uniform marked erasure from the good starts of Lemma 5
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Lemma 7, middle range. Fix the truncation and mark losses before invoking Lemma 6.
The resulting time fraction determines how much of the digit range we can cover. -/
theorem middleRangeBound_of_markedCharacterBound (hF : F.Admissible) (hv : 0 < F.v)
    {k : ℕ} (hk : 1 ≤ k) (hchar : F.MarkedCharacterBound k) : F.MiddleRangeBound k := by
  classical
  intro A hA
  have hμ := F.mu_pos hF
  have hp : 0 < Real.log F.p := Real.log_pos (by exact_mod_cast F.hp)
  have hq := F.log_q_pos hF
  let α := Real.log F.q / Real.log F.p
  let γ := (1 - F.mu * α) / 2
  have hg : 0 < γ := by
    have h : F.mu * α < 1 := by
      unfold α
      rw [← mul_div_assoc, div_lt_iff₀ hp]
      unfold v at hv
      linarith
    unfold γ
    linarith
  let δ := F.v / Real.log F.q
  have hδ : 0 < δ := by unfold δ; positivity
  have hslope : (F.mu + δ) * Real.log F.q ≤ Real.log F.p := by
    rw [add_mul, show δ * Real.log F.q = F.v from div_mul_cancel₀ _ hq.ne']
    unfold v
    linarith
  let D := 2 / F.mu + 1
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨K, hK, hbad⟩ := F.split_bad_mass hF hδ hA hD
  let u := K * Real.log F.q
  have hu : 0 < u := mul_pos hK hq
  let d : ℝ := 1 + (F.p ^ k : ℕ)
  have hd : 0 < d := by unfold d; positivity
  let E := A + d + d + (1 + u)
  have hE : 0 < E := by unfold E; positivity
  obtain ⟨τ, hτ, ht, C, hC⟩ := hchar E hE
  rw [lt_div_iff₀ hμ] at ht
  let η := (1 - τ * F.mu) * γ
  have hη := mul_pos (sub_pos.mpr ht) hg
  obtain ⟨W, hW⟩ := hbad η hη
  obtain ⟨M, hM, hmarks⟩ := F.marks_growth hD k
  let R := ∑ j, |(F.r j : ℝ)|
  have hR : 0 ≤ R := by unfold R; positivity
  have hr : ∀ j, |(F.r j : ℝ)| ≤ R := fun j =>
    single_le_sum (f := fun i => |(F.r i : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ j)
  let B := max C 0 * γ ^ (-E)
  have hB : 0 ≤ B := mul_nonneg (le_max_right _ _) (by positivity)
  refine ⟨η, W + M * M * B * (2 * D * R + F.p), hη, fun ℓ n hℓ hn hn' => ?_⟩
  have hl : 1 ≤ ℓ := by omega
  have hl1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < ℓ := by linarith
  obtain ⟨b, hb, hscale⟩ := F.split_scale hF ℓ
  have hcut : F.mu * b ≤ (1 - 2 * γ) * ℓ := by
    change (b : ℝ) ≤ α * ℓ at hb
    unfold γ
    linarith only [mul_le_mul_of_nonneg_left hb hμ.le]
  obtain ⟨hbn, hmargin⟩ := cut_margin hμ hτ ht hg hl0 hcut hn
  have hnb : b ≤ n := by exact_mod_cast hbn
  let c := n - b
  have heq : n = b + c := by unfold c; omega
  have hnD : (n : ℝ) ≤ D * ℓ := by
    have hx := Nat.ceil_lt_add_one (show 0 ≤ 2 * (ℓ : ℝ) / F.mu by positivity)
    have hy : (n : ℝ) ≤ (⌈2 * (ℓ : ℝ) / F.mu⌉₊ : ℝ) := by exact_mod_cast hn'
    unfold D
    rw [add_mul, div_mul_eq_mul_div]
    linarith
  have hbD := hbn.trans hnD
  have hcD : (c : ℝ) ≤ D * ℓ := le_trans (by exact_mod_cast (show c ≤ n from Nat.sub_le _ _)) hnD

  let G := fun w : Fin b → Fin F.p =>
    (∀ i < b, (F.expSum i (F.extendWord w) : ℝ) ≤ (F.mu + δ) * i + K * Real.log ℓ) ∧
      |(F.expSum b (F.extendWord w) : ℝ) - F.mu * b| ≤ η * ℓ
  have hGS : ∀ w, G w → F.expSum b (F.extendWord w) ≤ ℓ := by
    intro w hw
    have h := (hmargin _ hw.2).1
    exact_mod_cast (show (F.expSum b (F.extendWord w) : ℝ) ≤ ℓ by
      linarith [mul_pos hg hl0])
  let T := (b : ℝ) * ((F.p : ℝ) ^ b * (ℓ : ℝ) ^ u * R)
  have hT : ∀ w, G w → |(F.realP b (F.extendWord w) : ℝ)| ≤ T :=
    fun w hw => F.numerator_bound hF hslope hr hl _ hw.1
  have hf := F.fibre_card_bound hF (ℓ := ℓ) G hT
  rw [heq, add_mul]
  refine (F.oneDigitTV_le_split hF hk b c ℓ hl G hGS (B * (ℓ : ℝ) ^ (-E))
    (by positivity) ?_ _ (fun x _ => hf x)).trans ?_
  · intro w hw ξ hξ m
    let L := ℓ - F.expSum b (F.extendWord w)
    have hcast : (L : ℝ) = ℓ - (F.expSum b (F.extendWord w) : ℝ) := Nat.cast_sub (hGS w hw)
    have hcc : (c : ℝ) = n - (b : ℝ) := Nat.cast_sub hnb
    obtain ⟨hL, hc⟩ := hmargin _ hw.2
    rw [← hcast] at hL
    rw [← hcast, ← hcc] at hc
    have hL' : 1 ≤ L := by exact_mod_cast (lt_of_lt_of_le (mul_pos hg hl0) hL)
    refine (F.character_indicator m (hC L c hL' hc ξ hξ)).trans ?_
    unfold B
    rw [mul_assoc, ← Real.mul_rpow hg.le hl0.le]
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_nonpos (mul_pos hg hl0)
      hL (neg_nonpos.mpr hE.le)) (by positivity) (le_max_right _ _)
  · refine add_le_add (le_trans (le_of_eq ?_) (hW ℓ b hl hbD)) ?_
    · congr 4; ext; simp [G, η]
    rw [← split_growth (A := A) (d := d) (u := u) hl0]
    exact mul_le_mul (mul_le_mul (hmarks ℓ b hl hbD) (hmarks ℓ c hl hcD)
      (Nat.cast_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (F.fibre_growth hD hR hu.le hF hl hbD hscale)
        (by positivity)) (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (by positivity)

/-- From the good-start estimate of Lemma 5 to the full marked erasure estimate at length k. -/
theorem uniform_erasure_of_manyGoodStarts (hF : F.Admissible) (hv : 0 < F.v)
    {k : ℕ} (hk : 1 ≤ k) (h : F.ManyGoodStarts k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      F.markedTV k δ n m ≤ C * (m : ℝ) ^ (-A) :=
  F.uniform_erasure_of_oneDigitBound hF k (F.oneDigitBound_of_middleRangeBound hF k
    (F.middleRangeBound_of_markedCharacterBound hF hv hk
      (F.markedCharacterBound_of_manyGoodStarts hF k h)))

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
