/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Periodic

/-!
# Factoring the shortened crossing test through the marks
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped Classical

/-- The test after cutting the inequalities at depth a. The other arguments
of the test may include all retained marks. -/
noncomputable def frontTest (X Y : ℝ) (n a : ℕ) (f : (ℕ → Fin F.p) → ℕ → ℝ)
    (J : ℕ → Fin F.p) (y : ℕ) : ℝ :=
  if ∀ i, 1 ≤ i → i ≤ a → Real.log (Y/y) < F.idealDecrease i J then
    f J y * shellWeight (F.idealDecrease n J - Real.log (X/Y) - Real.log (Y/y))
  else 0

theorem frontTest_le (X Y : ℝ) (n a : ℕ) (f : (ℕ → Fin F.p) → ℕ → ℝ)
    (hf : ∀ J y, |f J y| ≤ 1) (J : ℕ → Fin F.p) (y : ℕ) :
    |F.frontTest X Y n a f J y| ≤ 2 := by
  have hs : ∀ u, |shellWeight u| ≤ 2 := by
    intro u
    unfold shellWeight
    split
    · rename_i h
      rw [abs_of_pos (Real.exp_pos _)]
      exact (Real.exp_lt_exp.mpr h.2).le.trans_eq (Real.exp_log (by norm_num))
    · norm_num
  unfold frontTest
  split
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf J y)).trans (hs _)
  · norm_num

/-- The shortened test is well defined on the marks, including the reversed prefix. -/
theorem frontTest_factor (X Y : ℝ) {k n m a : ℕ} {δ : ℝ} (ha : a ≤ min n ⌊δ * m⌋₊)
    (f : ℕ → Marks F.p k → ℝ) (hf : ∀ y z, |f y z| ≤ 1) :
    ∃ g : ℕ → Marks F.p k → ℝ, (∀ y z, |g y z| ≤ 2) ∧
      ∀ J y, g y (F.marks k δ n m J) =
      F.frontTest X Y n a (fun W u => f u (F.marks k δ n m W)) J y := by
  let M := F.marks k δ n m
  let t := F.frontTest X Y n a (fun W u => f u (M W))
  let g := fun y z => if h : ∃ J, M J = z then t h.choose y else 0
  refine ⟨g,?_,?_⟩
  · intro y z
    unfold g
    split
    · exact F.frontTest_le X Y n a _ (fun J u => hf u (M J)) _ _
    · norm_num
  intro J y
  have h : ∃ W, M W = M J := ⟨J,rfl⟩
  unfold g
  rw [dite_eq_left h]
  have hm := h.choose_spec
  have he : F.expSum n h.choose = F.expSum n J := congrArg Marks.expSum hm
  have hpre : (fun i : Fin (min n ⌊δ * m⌋₊) => h.choose i) =
      (fun i : Fin (min n ⌊δ * m⌋₊) => J i) :=
    List.ofFn_inj.mp (congrArg Marks.pre hm)
  have hi : ∀ i, 1 ≤ i → i ≤ a → F.idealDecrease i h.choose = F.idealDecrease i J := by
    intro i _ hil
    have e : ∀ j < min n ⌊δ * m⌋₊, h.choose j = J j :=
      fun j hj => congrFun hpre ⟨j,hj⟩
    unfold idealDecrease
    rw [F.expSum_congr e i (hil.trans ha)]
  have htest : (∀ i, 1 ≤ i → i ≤ a → Real.log (Y/y) < F.idealDecrease i h.choose) ↔
      ∀ i, 1 ≤ i → i ≤ a → Real.log (Y/y) < F.idealDecrease i J := by
    constructor <;> intro H i h1 h2
    · rw [← hi i h1 h2]; exact H i h1 h2
    · rw [hi i h1 h2]; exact H i h1 h2
  unfold t frontTest
  beta_reduce
  rw [htest,hm,show F.idealDecrease n h.choose = F.idealDecrease n J by
    unfold idealDecrease; rw [he]]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
