/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Defs
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Separation of finite transport plans for the coupling argument
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

variable {I J : Type} [Fintype I] [Fintype J]

/-- A deterministic choice of a source index for each target cell.
The last coordinate records the expected cost. -/
noncomputable def planPoint (q : J → ℝ) (c : I → J → ℝ) (d : J → I) :
    (I → ℝ) × ℝ := by
  classical
  exact ∑ j, q j • (Pi.single (d j) (1:ℝ),c (d j) j)

theorem plan_separate (p : I → ℝ) (q : J → ℝ) (c : I → J → ℝ) (ε : ℝ)
    (h : ¬ ∃ r ≤ ε, (p,r) ∈ convexHull ℝ (Set.range (planPoint q c))) :
    ∃ (a : I → ℝ) (b : ℝ), 0 ≤ b ∧ ∀ d : J → I,
      (∑ i, p i * a i) + b * ε < ∑ j, q j * (a (d j) + b * c (d j) j) := by
  classical
  let S : Set ((I → ℝ) × ℝ) := {p} ×ˢ Set.Iic ε
  have hd : Disjoint S (convexHull ℝ (Set.range (planPoint q c))) := by
    rw [Set.disjoint_left]
    rintro ⟨x,r⟩ ⟨hx,hr⟩ hr'
    exact h ⟨r,hr,(show x = p from hx) ▸ hr'⟩
  obtain ⟨L,u,v,hl,hu,hr⟩ := geometric_hahn_banach_closed_compact
    ((convex_singleton p).prod (convex_Iic ε)) (isClosed_singleton.prod isClosed_Iic)
    (convex_convexHull ℝ _) ((Set.finite_range _).isCompact_convexHull ℝ) hd
  let b := L (0,1)
  let a := fun i => L (Pi.single i 1,0)
  have he (x : I → ℝ) (r : ℝ) : L (x,r) = (∑ i, x i * a i) + b*r := by
    have hh : (x,r) = (∑ i, x i • (Pi.single i (1:ℝ), (0:ℝ))) + r • (0,1) := by
      ext i
      · simp [Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [hh,map_add,map_sum]
    simp only [map_smul,smul_eq_mul,a,b,mul_comm (L (0,1))]
  have hle (r : ℝ) (h : r ≤ ε) : (∑ i, p i * a i) + b*r < u := by
    rw [← he]; exact hl (p,r) ⟨rfl,h⟩
  have hb : 0 ≤ b := by
    by_contra! hb
    let t := u - ∑ i, p i * a i
    have ht : b*ε < t := by unfold t; linarith [hle ε le_rfl]
    have hh := hle (t/b) ((div_le_iff_of_neg hb).mpr (by linarith))
    rw [mul_div_cancel₀ _ hb.ne] at hh
    unfold t at hh
    linarith
  refine ⟨a,b,hb,fun d => ?_⟩
  have hh := hr (planPoint q c d) (subset_convexHull ℝ _ (Set.mem_range_self d))
  refine (hle ε le_rfl).trans (hu.trans (hh.trans_le (le_of_eq ?_)))
  rw [planPoint,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,he]
  simp [Pi.single_apply]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
