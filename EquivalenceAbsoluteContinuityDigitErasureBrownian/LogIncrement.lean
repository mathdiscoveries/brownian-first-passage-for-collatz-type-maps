/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Elementary

/-!
# Log increments of the map (Lemma 1(b) of the written proof)

`Table.abs_log_T_sub_le`: for an admissible table, there is `C > 0` with
`|log T(x) − log x + log p − d_j log q| ≤ C / x` for every positive integer `x ≡ j (mod p)`.
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

namespace Table

/-- The elementary logarithm bound used in Lemma 1(b). -/
theorem abs_log_one_add_le {z : ℝ} (hz : |z| ≤ 1 / 2) : |Real.log (1 + z)| ≤ 2 * |z| := by
  have h1 : 1 / 2 ≤ 1 + z := by have := neg_abs_le z; linarith
  have h0 : 0 < 1 + z := by linarith
  have hu := Real.log_le_sub_one_of_pos h0
  have hl := Real.one_sub_inv_le_log_of_pos h0
  have hinv : 1 - (1 + z)⁻¹ = z / (1 + z) := by field_simp; ring
  rw [hinv] at hl
  have hd : |z / (1 + z)| ≤ 2 * |z| := by
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
    nlinarith [abs_nonneg z]
  rw [abs_le] at hd ⊢
  constructor
  · linarith [hd.1]
  · linarith [le_abs_self z]

/-- The log increment of `T` at a positive integer `x`. -/
noncomputable def logIncrementError (F : Table) (x : ℕ) : ℝ :=
  Real.log (F.T x) - Real.log x + Real.log F.p - F.d (F.res x) * Real.log F.q

/-- The identity behind Lemma 1(b), from `T_spec`. -/
theorem logIncrementError_eq (F : Table) (hF : F.Admissible) {x : ℕ} (hx : 0 < x) :
    F.logIncrementError x =
      Real.log (1 + (F.r (F.res x) : ℝ) / ((F.q : ℝ) ^ F.d (F.res x) * x)) := by
  obtain ⟨h1, h2⟩ := F.T_spec hF x hx
  have hq : (0 : ℝ) < F.q := by have := hF.two_le_q; exact_mod_cast (by omega : 0 < F.q)
  have hp := F.p_pos_real
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hT : (0 : ℝ) < F.T x := by exact_mod_cast h2
  have hqx : (0 : ℝ) < (F.q : ℝ) ^ F.d (F.res x) * x := by positivity
  have h1' : (F.p : ℝ) * F.T x = (F.q : ℝ) ^ F.d (F.res x) * x + F.r (F.res x) := by
    exact_mod_cast h1
  have hval : 1 + (F.r (F.res x) : ℝ) / ((F.q : ℝ) ^ F.d (F.res x) * x) =
      F.p * F.T x / ((F.q : ℝ) ^ F.d (F.res x) * x) := by
    rw [h1']; field_simp
  rw [hval, Real.log_div (by positivity) hqx.ne', Real.log_mul hp.ne' hT.ne',
    Real.log_mul (by positivity) hx'.ne', Real.log_pow]
  unfold logIncrementError
  ring

/-- Lemma 1(b): `|log T(x) − log x + log p − d_j log q| ≤ C / x` for every positive integer `x`
with `x ≡ j (mod p)`. -/
theorem abs_log_T_sub_le (F : Table) (hF : F.Admissible) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 0 < x → |F.logIncrementError x| ≤ C / x := by
  set R : ℕ := ∑ j, (F.r j).natAbs with hR
  set B : ℝ := ∑ x ∈ Finset.range (2 * R + 1), |F.logIncrementError x| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 * R + (2 * R + 1) * B + 1, by positivity, fun x hx => ?_⟩
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hq : (1 : ℝ) ≤ F.q := by have := hF.two_le_q; exact_mod_cast (by omega : 1 ≤ F.q)
  have hrR : |(F.r (F.res x) : ℝ)| ≤ R := by
    have : |(F.r (F.res x) : ℝ)| = ((F.r (F.res x)).natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [this, hR]
    push_cast
    exact Finset.single_le_sum (f := fun j => ((F.r j).natAbs : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ _)
  rcases lt_or_ge x (2 * R + 1) with hsmall | hlarge
  · have hle : |F.logIncrementError x| ≤ B :=
      Finset.single_le_sum (f := fun x => |F.logIncrementError x|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hsmall)
    rw [le_div_iff₀ hx']
    have hxs : (x : ℝ) ≤ 2 * R + 1 := by exact_mod_cast hsmall.le
    have := abs_nonneg (F.logIncrementError x)
    nlinarith
  · rw [F.logIncrementError_eq hF hx]
    have hqd : (1 : ℝ) ≤ (F.q : ℝ) ^ F.d (F.res x) := one_le_pow₀ hq
    have hz : |(F.r (F.res x) : ℝ) / ((F.q : ℝ) ^ F.d (F.res x) * x)| ≤ R / x := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < (F.q : ℝ) ^ F.d (F.res x) * x by positivity)]
      rw [div_le_div_iff₀ (by positivity) hx']
      nlinarith [mul_le_mul_of_nonneg_right hrR hx'.le,
        mul_le_mul_of_nonneg_left hqd (by positivity : (0 : ℝ) ≤ R * x)]
    have hxl : (2 * R + 1 : ℝ) ≤ x := by exact_mod_cast hlarge
    have hz2 : (R : ℝ) / x ≤ 1 / 2 := by
      rw [div_le_iff₀ hx']; linarith
    refine (abs_log_one_add_le (hz.trans hz2)).trans ?_
    calc 2 * |(F.r (F.res x) : ℝ) / ((F.q : ℝ) ^ F.d (F.res x) * x)|
        ≤ 2 * (R / x) := by gcongr
      _ = (2 * R) / x := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) hx'.le
end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
