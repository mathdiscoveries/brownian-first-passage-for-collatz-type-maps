/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TransportSeparation

/-!
# Bounded tests for finite transport
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I]

/-- It suffices to compare tests taking values in the unit interval.
Normalize a separating functional at its least expensive source. -/
theorem plan_dual {p : I → ℝ} {q : J → ℝ} {c : I → J → ℝ} {ε : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1)
    (hc : ∀ i j, c i j ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ (f : I → ℝ) (g : J → ℝ), (∀ i, f i ∈ Set.Icc (0:ℝ) 1) →
      (∀ j, g j ∈ Set.Icc (0:ℝ) 1) → (∀ i j, f i ≤ g j + c i j) →
      ∑ i, p i * f i ≤ (∑ j, q j * g j) + ε) :
    ∃ r ≤ ε, (p,r) ∈ convexHull ℝ (Set.range (planPoint q c)) := by
  classical
  by_contra he
  obtain ⟨a,b,hb,h⟩ := plan_separate p q c ε he
  obtain ⟨i₀,_,hmin⟩ := exists_min_image univ a univ_nonempty
  have hm (i) := hmin i (mem_univ _)
  have hb' : 0 < b := by
    by_contra! h0
    have hz := le_antisymm h0 hb
    have h1 := h (fun _ => i₀)
    simp only [hz,zero_mul,add_zero,← sum_mul,hq1,one_mul] at h1
    have h2 := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hm i) (hp i)
    rw [← sum_mul,hp1,one_mul] at h2
    exact h1.not_ge h2
  choose d _ hd' using fun j => exists_min_image univ
    (fun i => a i + b*c i j) univ_nonempty
  let m := a i₀ + b
  let f := fun i => max 0 ((m-a i)/b)
  let g := fun j => (m-(a (d j) + b*c (d j) j))/b
  have hf (i) : f i ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨le_max_left ..,max_le zero_le_one ((div_le_iff₀ hb').mpr ?_)⟩
    unfold m; linarith [hm i]
  have hg (j) : g j ∈ Set.Icc (0:ℝ) 1 := by
    have hu := hd' j i₀ (mem_univ _)
    change a (d j) + b*c (d j) j ≤ a i₀ + b*c i₀ j at hu
    unfold g m
    exact ⟨div_nonneg (by nlinarith [(hc i₀ j).2]) hb,
      (div_le_iff₀ hb').mpr (by nlinarith [hm (d j),(hc (d j) j).1])⟩
  have hfg (i j) : f i ≤ g j + c i j := by
    refine max_le (add_nonneg (hg j).1 (hc i j).1) ?_
    have hu := hd' j i (mem_univ _)
    change a (d j) + b*c (d j) j ≤ a i + b*c i j at hu
    rw [div_le_iff₀ hb']
    unfold g
    rw [add_mul,div_mul_cancel₀ _ hb'.ne']
    linarith
  have hl : m - (∑ i, p i * a i) ≤ b * ∑ i, p i * f i := by
    calc
      _ = ∑ i, p i * (m-a i) := by simp only [mul_sub,sum_sub_distrib,← sum_mul,hp1,one_mul]
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        rw [mul_left_comm b]
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hb').mp
          (le_max_right 0 ((m-a i)/b)) |>.trans_eq (mul_comm ..)) (hp i)
  have hr : b * (∑ j, q j * g j) =
      m - ∑ j, q j * (a (d j) + b*c (d j) j) := by
    rw [mul_sum]
    simp_rw [mul_left_comm b (q _),g,mul_div_cancel₀ _ hb'.ne',mul_sub]
    rw [sum_sub_distrib,← sum_mul,hq1,one_mul]
  have he := mul_le_mul_of_nonneg_left (hd f g hf hg hfg) hb
  rw [mul_add,hr] at he
  linarith [h d]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
