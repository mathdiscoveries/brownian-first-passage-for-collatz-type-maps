/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkLattice

/-!
# Linear interpolation for monotone potentials
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Approximate linearity at mesh points by telescoping first differences. -/
theorem mesh_linear {U : ℝ → ℝ} {z E : ℝ}
    (he : 0 ≤ E)
    (hs : ∀ x, |(U (x+z+z) - U (x+z)) - (U (x+z) - U x)| ≤ E)
    (x : ℝ) (i : ℤ) :
    |U (x+i*z) - U x - i*(U (x+z) - U x)| ≤ (i:ℝ)^2 * E := by
  let f := fun y => U (y+z) - U y
  have hh : ∀ x, |f (x+z) - f x| ≤ E := hs
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h := period_int hh n x
    unfold f at h
    push_cast at h ih ⊢
    rw [abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at h
    rw [add_mul (n:ℝ) 1 z,one_mul,← add_assoc]
    rw [abs_le] at h ih ⊢
    constructor <;> linarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) he]
  | pred n ih =>
    have h := period_int hh (-(n:ℤ)-1) x
    unfold f at h
    push_cast at h ih ⊢
    rw [abs_of_nonpos (by linarith : -(n:ℝ)-1 ≤ 0),
      show x + (-(n:ℝ)-1)*z + z = x + -(n:ℝ)*z by ring] at h
    rw [abs_le] at h ih ⊢
    constructor <;> linarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) he]

/-- Monotonicity fills the gaps between adjacent mesh points. -/
theorem mesh_interpolate {U : ℝ → ℝ} (hm : Monotone U)
    {z P : ℝ} (hP : 4 ≤ P) (hl : (P^2)⁻¹ ≤ z)
    (hs : ∀ x, |(U (x+z+z) - U (x+z)) - (U (x+z) - U x)| ≤ (P^8)⁻¹)
    (x y : ℝ) (hy : |y| ≤ P/2) :
    let M := (U (x+z) - U x) / z
    |U (x+y) - U x - y*M| ≤ z*(M+1) := by
  have h0 : 0 < P := by linarith
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hl
  let i : ℤ := ⌊y/z⌋
  have h1 : (i:ℝ)*z ≤ y := (le_div_iff₀ hz).mp (Int.floor_le _)
  have h2 : y < (i+1:ℝ)*z := (div_lt_iff₀ hz).mp (Int.lt_floor_add_one _)
  let M := (U (x+z) - U x) / z
  have hM : 0 ≤ M := div_nonneg (sub_nonneg.mpr (hm (by linarith))) hz.le
  have h3 : z*M = U (x+z) - U x := mul_div_cancel₀ _ hz.ne'
  have h4 : |y/z| ≤ P^3 / 2 := by
    rw [abs_div,abs_of_pos hz,div_le_iff₀ hz]
    refine hy.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hl (by positivity)))
    field_simp
  have h5 : 1 ≤ P^3 / 2 := by
    have := pow_le_pow_right₀ (show 1 ≤ P by linarith) (show 1 ≤ 3 by decide)
    rw [pow_one] at this
    linarith
  have hb (j : ℤ) (hj : |(j:ℝ)| ≤ P^3) :
      |U (x+j*z) - U x - j*(z*M)| ≤ z := by
    rw [h3]
    refine (mesh_linear (by positivity) hs x j).trans (le_trans ?_ hl)
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr (hj.trans (le_abs_self _))) (by positivity)).trans_eq (by ring)
  have hi : (i:ℝ) ≤ y/z := Int.floor_le _
  have hi' : y/z < (i:ℝ)+1 := Int.lt_floor_add_one _
  rw [abs_le] at h4
  have lo := (abs_le.mp (hb i (abs_le.mpr (by constructor <;> linarith)))).1
  have up := (abs_le.mp (hb (i+1) (abs_le.mpr (by push_cast; constructor <;> linarith)))).2
  push_cast at up
  change |U (x+y) - U x - y*M| ≤ _
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith [hm (add_le_add_right h1 x),mul_le_mul_of_nonneg_right h2.le hM]
  · linarith [hm (add_le_add_right h2.le x),mul_le_mul_of_nonneg_right h1 hM]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
