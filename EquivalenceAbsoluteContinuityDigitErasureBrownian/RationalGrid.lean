/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.InverseWeight

/-!
# Translated rational grids and the periodic exponential
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Periodic exponential with a single downward jump. Its difference
with a translate recovers the shell weight. -/
noncomputable def sawExp (A x : ℝ) : ℝ :=
  Real.exp (A * Int.fract x) / (Real.exp A - 1)

/-- One-sided estimate for the perturbation of a grid point.
The jumps in the other direction need no separate exceptional set. -/
theorem sawExp_forward {A x y : ℝ} (hA : 0 < A) (hxy : x ≤ y) :
    sawExp A y - sawExp A x ≤
      Real.exp A * A / (Real.exp A - 1) * (y-x) := by
  have h := Real.add_one_le_exp (A * Int.fract x - A * Int.fract y)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h
  have hf : Int.fract y - Int.fract x ≤ y-x := by
    unfold Int.fract
    have hh : ((⌊x⌋:ℤ) : ℝ) ≤ ⌊y⌋ := by exact_mod_cast Int.floor_mono hxy
    linarith
  have he : Real.exp (A * Int.fract y) ≤ Real.exp A :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right hA.le (Int.fract_lt_one y).le)
  unfold sawExp
  rw [← sub_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by linarith [Real.add_one_le_exp A])
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf hA.le) (Real.exp_pos (A * Int.fract y)).le
  linarith [mul_le_mul_of_nonneg_right he (mul_nonneg hA.le (sub_nonneg.mpr hxy))]

/-- Reindex one rational block by increasing fractional part. -/
theorem rational_grid (r : ℚ) (x : ℝ) (f : ℝ → ℝ) :
    ∑ i ∈ range r.den, f (Int.fract (i * (r:ℝ) + x)) =
    ∑ i ∈ range r.den, f (((i:ℝ) + Int.fract (x * r.den)) / r.den) := by
  have : NeZero r.den := ⟨r.pos.ne'⟩
  let u := ⌊x * r.den⌋
  let j (i : ℕ) := ((i : ZMod r.den) * r.num + u).val
  have hj : ∀ i, j i < r.den := fun _ => ZMod.val_lt _
  have hu : IsUnit (r.num : ZMod r.den) := by
    have ha := (ZMod.isUnit_iff_coprime _ _).mpr r.reduced
    rcases Int.natAbs_eq r.num with h|h
    · rw [h, Int.cast_natCast]; exact ha
    · rw [h, Int.cast_neg, Int.cast_natCast]; exact ha.neg
  have hinj : Set.InjOn j (range r.den) := by
    intro a ha b hb hab
    have e := congrArg (fun k : ℕ => (k : ZMod r.den)) hab
    simp only [j, ZMod.natCast_zmod_val, add_left_inj] at e
    have eq := congrArg ZMod.val (hu.mul_left_inj.mp e)
    rwa [ZMod.val_natCast_of_lt (mem_range.mp ha), ZMod.val_natCast_of_lt (mem_range.mp hb)] at eq
  have him : (range r.den).image j = range r.den := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun i _ => mem_range.mpr (hj i))
    · exact (card_image_of_injOn hinj).ge
  conv_rhs => rw [← him, sum_image hinj]
  refine sum_congr rfl fun i _ => congrArg f ?_
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.pos
  have he : (j i : ℤ) = ((i:ℤ)*r.num + u) % r.den := by
    rw [← ZMod.val_intCast]; simp [j]
  let v := ((i:ℤ)*r.num + u) / r.den
  have eq : (j i : ℤ) + r.den * v = (i:ℤ)*r.num + u := by
    rw [he]; exact Int.emod_add_mul_ediv _ _
  have e : (j i : ℝ) + r.den * v = (i:ℝ)*r.num + u := by exact_mod_cast eq
  have hx : (i:ℝ) * r + x = ((j i:ℝ) + Int.fract (x * r.den)) / r.den + v := by
    rw [Rat.cast_def, Int.fract]
    change _ = ((j i:ℝ) + (x*r.den - u)) / r.den + v
    field_simp
    linarith
  rw [hx, Int.fract_add_intCast, Int.fract_eq_self.mpr]
  constructor
  · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)) hd.le
  · rw [div_lt_one hd]
    have hh : (j i:ℝ) + 1 ≤ r.den := by exact_mod_cast hj i
    linarith [Int.fract_lt_one (x * r.den)]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
