/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WeightedErasure

/-!
# The contribution of one inverse word to a landing band
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
local notation:max "𝓔" q:max => AdicCompletion.eval (Ideal.span {((q : ℕ) : ℤ)}) ℤ

open scoped Classical

theorem residueDensity_nonneg (q t y : ℕ) (x : QAdic q) : 0 ≤ residueDensity q t y x := by
  unfold residueDensity
  split <;> positivity

/-- Each word selects just one residue in a period, also at depth zero. -/
theorem residueDensity_total {q : ℕ} (hq : 0 < q) (t : ℕ) (x : QAdic q) :
    ∑ y ∈ range (q^t), residueDensity q t y x = ((q^t : ℕ) : ℝ) := by
  let b := ((Quotient.out (𝓔 q t x) : ℤ) % (q : ℤ)^t).toNat
  have hb : 𝓔 q t (b : QAdic q) = 𝓔 q t x := by rw [eval_natCast]; exact mk_toNat_out_emod hq _
  have hblt : b < q ^ t := toNat_out_emod_lt hq _
  rw [sum_eq_single_of_mem b (mem_range.mpr hblt)]
  · rw [residueDensity,ite_eq_left hb.symm,Nat.cast_pow]
  · intro y hy hne
    exact ite_eq_right (fun h => hne (natCast_eq_of_eval_eq (mem_range.mp hy) hblt
      (h.symm.trans hb.symm)))

theorem residueDensity_band (hq : 0 < F.q) {Y : ℝ} {S : Finset ℕ} (hY : 0 < Y)
    (hS : ∀ y ∈ S, Y / (2 * F.p) ≤ (y : ℝ) ∧ (y : ℝ) ≤ Y)
    {t : ℕ} (ht : (F.q : ℝ)^t ≤ Y) (x : QAdic F.q) :
    ∑ y ∈ S, residueDensity F.q t y x / y ≤ 4 * F.p := by
  have hs := F.periodic_average_le (c := 1) hY hS (pow_pos hq t) (by exact_mod_cast ht)
    (fun y => residueDensity F.q t y x) (fun y => residueDensity_nonneg ..)
  rw [← mul_one (4 * (F.p : ℝ))]
  apply hs
  · intro y
    unfold residueDensity
    rw [eval_natCast_mod le_rfl y]
  · rw [residueDensity_total hq,mul_one]

/-- For R1 and R3, charge a bad word before averaging over the words. -/
theorem word_test_band (hq : 0 < F.q) {Y : ℝ} {S : Finset ℕ} (hY : 0 < Y)
    (hS : ∀ y ∈ S, Y / (2 * F.p) ≤ (y : ℝ) ∧ (y : ℝ) ≤ Y)
    {t : ℕ} (ht : (F.q : ℝ)^t ≤ Y) (x : QAdic F.q) (f : ℕ → ℝ)
    (hf : ∀ y, |f y| ≤ 2) (n : ℕ) :
    |∑ y ∈ S, f y * ((F.p : ℝ)^n)⁻¹ * residueDensity F.q t y x / y| ≤
      8 * F.p / (F.p : ℝ)^n := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ y ∈ S, (2 * ((F.p : ℝ)^n)⁻¹) * (residueDensity F.q t y x / y) := by
      refine sum_le_sum fun y _ => ?_
      rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (residueDensity_nonneg ..),
        abs_of_nonneg (show (0 : ℝ) ≤ y by positivity),
        abs_of_nonneg (show 0 ≤ ((F.p : ℝ)^n)⁻¹ by positivity), ← mul_div_assoc]
      gcongr
      · exact residueDensity_nonneg ..
      · exact hf y
    _ ≤ 2 * ((F.p : ℝ)^n)⁻¹ * (4 * F.p) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (F.residueDensity_band hq hY hS ht x) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
