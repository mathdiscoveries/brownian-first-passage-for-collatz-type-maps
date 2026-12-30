/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RecordFrequency

/-!
# Locating an exceptional record before the deadline
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Express a deadline miss without extended naturals, for concatenating orbit segments. -/
theorem late_iff {x : ℕ} {y L : ℝ} :
    (F.tau y x = ⊤ ∨ L < ((F.tau y x).toNat : ℝ)) ↔
      ∀ i : ℕ, (i : ℝ) ≤ L → y < ((F.T^[i] x : ℕ) : ℝ) := by
  classical
  by_cases h : ∃ i : ℕ, ((F.T^[i] x : ℕ) : ℝ) ≤ y
  · have ht : F.tau y x = (Nat.find h : ℕ) :=
      F.tau_eq_coe (Nat.find_spec h) fun _ hi => lt_of_not_ge (Nat.find_min h hi)
    rw [ht, ENat.toNat_natCast, or_iff_right (by simp : (↑(Nat.find h) : ℕ∞) ≠ ⊤)]
    constructor
    · intro hl i hi
      exact lt_of_not_ge (Nat.find_min h (by exact_mod_cast hi.trans_lt hl))
    · exact fun he => lt_of_not_ge fun hi => (he _ hi).not_ge (Nat.find_spec h)
  · have he : ∀ i, y < ((F.T^[i] x : ℕ) : ℝ) :=
      fun i => lt_of_not_ge fun hi => h ⟨i,hi⟩
    exact iff_of_true (Or.inl (F.tau_eq_top he)) fun i _ => he i

/-- Follow the first successful descent of each good record. The potential
`(a/b) log x` pays for the time spent before the next record. -/
theorem find_bad_record (hF : F.Admissible) {a b y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hy : 1 ≤ y) (x : ℕ)
    (hlate : ∀ i : ℕ, (i : ℝ) ≤ a / b * Real.log x → y < ((F.T^[i] x : ℕ) : ℝ)) :
    ∃ t : ℕ, (t : ℝ) ≤ a / b * Real.log x ∧
      F.T^[t] x ∈ F.badRecords a b ∧ y < ((F.T^[t] x : ℕ) : ℝ) ∧
      ∀ i < t, F.T^[t] x ≤ F.T^[i] x := by
  classical
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have hl : 0 ≤ Real.log x := by
      by_cases hx : x = 0
      · simp [hx]
      · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
    have hc : (↑(0 : ℕ) : ℝ) ≤ a / b * Real.log x := by simp; positivity
    have hx : 1 < (x : ℝ) := hy.trans_lt (hlate 0 hc)
    have hx0 := zero_lt_one.trans hx
    have hx' : 0 < x := by exact_mod_cast hx0
    by_cases h : x ∈ F.badRecords a b
    · exact ⟨0,hc,h,hlate 0 hc,by simp⟩
    change ¬ ∀ i : ℕ, (i : ℝ) ≤ a * Real.log x →
      (x : ℝ) ^ (1 - b) < ((F.T^[i] x : ℕ) : ℝ) at h
    push Not at h
    let n := Nat.find h
    let z := F.T^[n] x
    have hz : (z : ℝ) ≤ (x : ℝ) ^ (1-b) := (Nat.find_spec h).2
    have hzx : z < x := by
      have hlt : (x : ℝ) ^ (1-b) < x := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt hx (show 1-b < 1 by linarith)
      exact_mod_cast hz.trans_lt hlt
    have hz0 : 0 < z := F.iterate_T_pos hF hx' n
    have hlog := Real.log_le_log (by exact_mod_cast hz0 : (0 : ℝ) < z) hz
    rw [Real.log_rpow hx0] at hlog
    have hn : (n : ℝ) ≤ a * Real.log x := (Nat.find_spec h).1
    have hbudget : (n : ℝ) + a / b * Real.log z ≤ a / b * Real.log x := by
      have he : a / b * b = a := div_mul_cancel₀ _ hb.ne'
      linarith [mul_le_mul_of_nonneg_left hlog (div_pos ha hb).le,
        congrArg (· * Real.log x) he]
    have hlate' (i : ℕ) (hi : (i : ℝ) ≤ a / b * Real.log z) :
        y < ((F.T^[i] z : ℕ) : ℝ) := by
      unfold z
      rw [← Function.iterate_add_apply]
      exact hlate _ (by push_cast; linarith)
    obtain ⟨t,ht,htb,hty,htmin⟩ := ih z hzx hlate'
    refine ⟨t+n,by push_cast; linarith,?_⟩
    rw [Function.iterate_add_apply]
    refine ⟨htb,hty,fun i hi => ?_⟩
    by_cases hin : i < n
    · have hzt : F.T^[t] z ≤ z := by
        by_cases he : t = 0
        · simp [he]
        · exact htmin 0 (by omega)
      have hi' : (i : ℝ) ≤ a * Real.log x := (Nat.cast_le.mpr hin.le).trans hn
      have he : (x : ℝ) ^ (1-b) < ((F.T^[i] x : ℕ) : ℝ) :=
        lt_of_not_ge fun he => Nat.find_min h hin ⟨hi',he⟩
      exact hzt.trans (by exact_mod_cast (hz.trans_lt he).le)
    · have he : F.T^[i-n] z = F.T^[i] x := by
        unfold z
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      exact (htmin (i-n) (by omega)).trans_eq he

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
