/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Repetition
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WindowStep

/-!
# Good starts at every prescribed polynomial order
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Convert an initial segment of the grid into starts whose whole block fits. -/
theorem gridCount_le_goodStartCount (k : ℕ) (ε x : ℝ) (hx : 0 < x) (n : ℕ) (c : ℤ)
    (J : ℕ → Fin F.p) :
    let h := 2 * k + 2
    F.gridCount ε h n c ⌊x * n⌋₊ J ≤ F.goodStartCount k ε (h * x) n c J := by
  classical
  intro h
  apply card_le_card
  intro i hi
  obtain ⟨hi, hgood⟩ := mem_filter.mp hi
  have hlt : i + 1 ≤ ⌊x * n⌋₊ := mem_range.mp hi
  have hle : ((h * i + h : ℕ) : ℝ) ≤ h * x * n := by
    rw [← Nat.mul_succ, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hlt).trans (Nat.floor_le (by positivity)))
      (by positivity)
  refine mem_filter.mpr ⟨mem_range.mpr ?_, hle, hgood⟩
  apply Nat.lt_succ_of_le
  have hh : 0 < h := by unfold h; omega
  exact le_trans (by nlinarith : i ≤ h * i + h) (Nat.le_floor hle)

/-- Lemma 5. The window endpoints depend on the two requested orders but are
chosen before the level and numerator. -/
theorem manyGoodStarts (hF : F.Admissible) (hv : 0 < F.v) (k : ℕ) : F.ManyGoodStarts k := by
  intro K ε hK hε0 hε A K₀ _hA _hK₀
  let h := 2 * k + 2
  have hh : 0 < h := by unfold h; omega
  have hKh : h ≤ K := by
    simpa only [mul_one] using (Nat.mul_le_mul_left h (le_max_left 1 F.dstar)).trans hK
  have hKd := (Nat.mul_le_mul_left h (le_max_right 1 F.dstar)).trans hK
  have hμ := F.mu_pos hF
  have hh' : (0 : ℝ) < h := by positivity
  obtain ⟨a, κ, B, ha, hκ, hB, hs⟩ := F.window_step hF hv hε hε0 hh hKh hKd
  let P := fun (x T : ℝ) (n : ℕ) (c : ℤ) =>
    F.letters.real {J | (F.gridCount ε h n c ⌊x * n⌋₊ J : ℝ) < T * Real.log n}
  have hzero : ∀ x n c, P x 0 n c ≤ 0 := by
    intro x n c
    simp [P, not_lt_of_ge (Nat.cast_nonneg (α := ℝ) _)]
  have hone : ∀ x T n c, P x T n c ≤ 1 := fun _ _ _ _ => measureReal_le_one
  have hmono : ∀ x y T n c, x ≤ y → P y T n c ≤ P x T n c := by
    intro x y T n c hxy
    refine measureReal_mono ?_
    intro J hJ
    change (F.gridCount ε h n c ⌊y * n⌋₊ J : ℝ) < T * Real.log n at hJ
    exact lt_of_le_of_lt (Nat.cast_le.mpr (F.gridCount_mono ε h n c
      (Nat.floor_mono (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg n))) J)) hJ
  obtain ⟨j, hj⟩ := exists_nat_gt (K₀ / κ)
  obtain ⟨l, hl⟩ := exists_nat_gt (A / a)
  rw [div_lt_iff₀ hκ] at hj
  rw [div_lt_iff₀ ha] at hl
  obtain ⟨x, C, hx, hx', hC, hbound⟩ := repeat_windows P (fun c => ¬ (F.q : ℤ) ∣ c)
    hμ hh' ha hB hzero hone hmono hs j l
  obtain ⟨n₀, hn⟩ := eventually_atTop.1 (hbound.and (eventually_ge_atTop 1))
  refine ⟨h * x, by positivity, (lt_div_iff₀ hμ).mpr (by rwa [mul_comm]), n₀, C, ?_⟩
  intro n hnn c hc
  obtain ⟨hbound', hn'⟩ := hn n hnn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  refine le_trans (b := P x (j * κ) n c) (measureReal_mono ?_)
    ((hbound' c hc).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hl.le)) hC))
  intro J hJ
  change (F.goodStartCount k ε (h * x) n c J : ℝ) < K₀ * Real.log n at hJ
  exact lt_of_le_of_lt (Nat.cast_le.mpr (F.gridCount_le_goodStartCount k ε x hx n c J))
    (lt_of_lt_of_le hJ (mul_le_mul_of_nonneg_right hj.le (Real.log_nonneg h1)))

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
