/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ShellSlice

/-!
# Total mass of the entrance weights
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
theorem prefixWeight_nonneg (Y : ℝ) (m a b y : ℕ) (J : ℕ → Fin F.p) :
    0 ≤ F.prefixWeight Y m a b y J := by
  have := residueDensity_nonneg F.q m y (F.offset b J)
  unfold prefixWeight
  split <;> positivity

/-- Integrate the majorant in Lemma 15 over the landing band, then
average over the first b letters. No dependence on the source remains. -/
theorem prefix_total (hq : 0 < F.q) {Y : ℝ} (hY : 0 < Y) {m : ℕ}
    (hm : (F.q : ℝ)^m ≤ Y) (a b : ℕ) (A : Set Height) :
    (∑ w : Fin b → Fin F.p, ∑ y ∈ F.heightBand Y A,
      F.prefixWeight Y m a b y (F.extendWord w)) ≤ 4 * F.p := by
  have hp := F.p_pos_real
  have hs (y) (hy : y ∈ F.heightBand Y A) : Y / (2 * F.p) ≤ (y:ℝ) ∧ (y:ℝ) ≤ Y :=
    ⟨(F.mem_heightBand.mp hy).1,(F.mem_heightBand.mp hy).2.1⟩
  calc
    _ ≤ ∑ _w : Fin b → Fin F.p, ((F.p : ℝ)^b)⁻¹ * (4 * F.p) := by
      refine sum_le_sum fun w _ => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (F.residueDensity_band hq hY hs hm (F.offset b (F.extendWord w))) (by positivity))
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      have := residueDensity_nonneg F.q m y (F.offset b (F.extendWord w))
      rw [prefixWeight,← mul_div_assoc]
      split
      · exact le_rfl
      · positivity
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      field_simp
end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
