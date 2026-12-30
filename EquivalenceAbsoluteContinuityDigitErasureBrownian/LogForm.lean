/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Elementary

/-!
# Nonvanishing of the phase in Lemma 11
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- The nonvanishing step of Lemma 11 allows the nearest integer to have either sign. -/
theorem log_form_ne (hF : F.Admissible) {a : ℕ} (ha : 0 < a) (b : ℤ) :
    (a : ℝ) * Real.log F.p - b * Real.log F.q ≠ 0 := by
  have hp := F.hp
  have hq := hF.two_le_q
  have hp₁ : 1 < (F.p : ℝ) := by exact_mod_cast (show 1 < F.p by omega)
  have hq₁ : 1 < (F.q : ℝ) := by exact_mod_cast (show 1 < F.q by omega)
  intro he
  have hb : (0 : ℝ) < b := pos_of_mul_pos_left
    (show 0 < (b : ℝ) * Real.log F.q from
      by rw [← sub_eq_zero.mp he]; exact mul_pos (by positivity) (Real.log_pos hp₁))
    (Real.log_pos hq₁).le
  have hb' : 0 < b := by exact_mod_cast hb
  have hlog : Real.log ((F.p : ℝ) ^ a) = Real.log ((F.q : ℝ) ^ b.toNat) := by
    rw [Real.log_pow, Real.log_pow, show (b.toNat : ℝ) = b by exact_mod_cast Int.toNat_of_nonneg hb'.le]
    exact sub_eq_zero.mp he
  have hp₀ : (0:ℝ) < F.p := by linarith
  have hq₀ : (0:ℝ) < F.q := by linarith
  have heq : F.p ^ a = F.q ^ b.toNat := by
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity)) hlog
    exact_mod_cast this
  have hc : Nat.Coprime (F.q ^ b.toNat) F.q := by
    rw [← heq]; exact Nat.Coprime.pow_left _ hF.coprime
  have h1 : F.q = 1 := by
    have := Nat.Coprime.coprime_dvd_left (dvd_pow_self F.q (by omega)) hc
    simpa using this
  omega

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
