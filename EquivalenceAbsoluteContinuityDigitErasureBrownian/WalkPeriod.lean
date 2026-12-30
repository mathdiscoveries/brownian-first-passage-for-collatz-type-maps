/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkLattice
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.DirichletPhase

/-!
# Choice of a small displacement for the renewal sum
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Dirichlet approximation supplies a short displacement. The lower
bound on linear forms prevents it from being too short for telescoping. -/
theorem period_choice (hF : F.Admissible) :
    ∃ K c D : ℝ, 0 < K ∧ 0 < c ∧ 0 < D ∧ ∀ H : ℕ, 0 < H → ∃ z : ℝ,
      c * (H:ℝ)^(-K) ≤ z ∧ z ≤ D/H ∧
      ∀ f : ℝ → ℝ, ∀ E : ℝ, 0 ≤ E →
        (∀ k x, |f (x+F.branchStep k) - f x| ≤ E) →
        ∀ x, |f (x+z) - f x| ≤ D*H*E := by
  obtain ⟨i,j,hd⟩ : ∃ i j, F.d i < F.d j := by
    obtain ⟨i,j,h⟩ := hF.nonconst
    rcases lt_or_gt_of_ne h with h|h
    · exact ⟨i,j,h⟩
    · exact ⟨j,i,h⟩
  let h := F.d j - F.d i
  have hh : 0 < h := Nat.sub_pos_of_lt hd
  let A := (h:ℝ)*Real.log F.q
  let β := F.branchStep i / A
  have hA : 0 < A := by have := F.log_q_pos hF; unfold A; positivity
  obtain ⟨K,c,hK,hc,hs⟩ := F.phase_separation hF (F.d i) h hh
  let D := A + 3 + 2*|β|
  refine ⟨K,c*A,D,hK,by positivity,by unfold D; positivity,fun H hH => ?_⟩
  obtain ⟨r,hr,hdn⟩ := Real.exists_rat_abs_sub_le_and_den_le β hH
  have hn : (0:ℝ) < r.den := by exact_mod_cast r.pos
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hn' : (r.den:ℝ) ≤ H := by exact_mod_cast hdn
  have hH0 : (0:ℝ) < H := by linarith
  have he : |(r.den:ℝ)*β - r.num| ≤ 1/(H:ℝ) := by
    have hu : |β - (r:ℝ)| ≤ 1 / ((H : ℝ) * r.den) :=
      hr.trans (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) hn.le))
    rw [← div_div, le_div_iff₀ hn,← abs_of_pos hn,← abs_mul,sub_mul,Rat.cast_def,
      div_mul_cancel₀ _ hn.ne',mul_comm] at hu
    exact hu
  have ha : |(r.num:ℝ)| ≤ (H:ℝ)*|β| + 1 := by
    have h1 := abs_sub_abs_le_abs_sub (r.num:ℝ) (r.den*β)
    rw [abs_sub_comm,abs_mul,abs_of_pos hn] at h1
    linarith [one_div_le_one_div_of_le zero_lt_one hH',
      mul_le_mul_of_nonneg_right hn' (abs_nonneg β)]
  have eq : |(r.den:ℝ)*β - r.num| * A =
      |(r.den:ℝ)*F.branchStep i - r.num*A| := by
    nth_rw 1 [← abs_of_pos hA]
    rw [← abs_mul,sub_mul,show (r.den:ℝ)*β*A = r.den*F.branchStep i by
      unfold β; field_simp]
  refine ⟨|(r.den:ℝ)*F.branchStep i - r.num*A|,?_,?_,fun f E hE hp x => ?_⟩
  · have hu := (Real.rpow_le_rpow_of_nonpos hn hn' (neg_nonpos.mpr hK.le))
    have hl : c*(H:ℝ)^(-K) ≤ |(r.den:ℝ)*β - r.num| :=
      (mul_le_mul_of_nonneg_left hu hc.le).trans (hs _ r.num r.pos)
    have hm := mul_le_mul_of_nonneg_right hl hA.le
    rw [eq] at hm
    linarith
  · have hm := mul_le_mul_of_nonneg_right he hA.le
    rw [eq] at hm
    refine hm.trans ?_
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by unfold D; linarith [abs_nonneg β]) hH0.le
  · exact (F.walk_period hd hp r.den r.num x).trans
      (mul_le_mul_of_nonneg_right (by unfold D; nlinarith) hE)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
