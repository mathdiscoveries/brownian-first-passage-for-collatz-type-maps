/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.LocalScale

/-!
# Exponent arithmetic for the accumulated errors
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Upper exponent at infinity, allowing arbitrary subpower factors. -/
def GrowthBound (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ c : ℝ, a < c → ∀ᶠ L : ℝ in atTop, |f L| ≤ L^c

namespace GrowthBound
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem bound (h : GrowthBound f a) {c : ℝ} (hc : a < c) :
    ∀ᶠ L : ℝ in atTop, f L ≤ L^c := (h c hc).mono fun _ hl => (le_abs_self _).trans hl

theorem pow (a : ℝ) : GrowthBound (fun L => L^a) a := by
  intro c hc
  filter_upwards [eventually_ge_atTop 1] with L hl
  rw [abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ L) a)]
  exact Real.rpow_le_rpow_of_exponent_le hl hc.le

theorem nested (a b : ℝ) : GrowthBound (fun L => (L^a)^b) (a*b) := by
  intro c hc
  filter_upwards [eventually_ge_atTop 0,pow (a*b) c hc] with L hl he
  rwa [← Real.rpow_mul hl]

theorem const (x : ℝ) : GrowthBound (fun _ => x) 0 :=
  fun _ hc => (tendsto_rpow_atTop hc).eventually_ge_atTop _

theorem log : GrowthBound Real.log 0 := by
  intro c hc
  filter_upwards [(isLittleO_log_rpow_atTop hc).bound (by norm_num : (0:ℝ) < 1),
    eventually_ge_atTop 0] with L h hl
  simpa only [Real.norm_eq_abs,one_mul,abs_of_nonneg (Real.rpow_nonneg hl c)] using h

theorem mul (hf : GrowthBound f a) (hg : GrowthBound g b) :
    GrowthBound (fun L => f L * g L) (a+b) := by
  intro c hc
  let t := (c-a-b)/2
  filter_upwards [hf (a+t) (by unfold t; linarith),hg (b+t) (by unfold t; linarith),
    eventually_gt_atTop 0] with L h h' hl
  rw [abs_mul]
  refine (mul_le_mul h h' (abs_nonneg _) (by positivity)).trans ?_
  rw [← Real.rpow_add hl,show a+t+(b+t)=c by unfold t; ring]

theorem add (hf : GrowthBound f a) (hg : GrowthBound g b) :
    GrowthBound (fun L => f L + g L) (max a b) := by
  intro c hc
  obtain ⟨t,h,h'⟩ := exists_between hc
  filter_upwards [hf t (lt_of_le_of_lt (le_max_left ..) h),
    hg t (lt_of_le_of_lt (le_max_right ..) h),eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr h')).eventually_ge_atTop 2] with L ha hb hl he
  calc
    _ ≤ L^t + L^t := (abs_add_le ..).trans (add_le_add ha hb)
    _ = 2*L^t := by ring
    _ ≤ L^(c-t)*L^t := by gcongr
    _ = _ := by rw [← Real.rpow_add hl,sub_add_cancel]

theorem sqrt (hf : GrowthBound f a) : GrowthBound (fun L => Real.sqrt (f L)) (a/2) := by
  intro c hc
  filter_upwards [hf.bound (show a < 2*c by linarith),eventually_ge_atTop 0] with L h hl
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (Real.sqrt_le_sqrt h).trans ?_
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hl,show 2*c*(1/2) = c by ring]

end GrowthBound

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
