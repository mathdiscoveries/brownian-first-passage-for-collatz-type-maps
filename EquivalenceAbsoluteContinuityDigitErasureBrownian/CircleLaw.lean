/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WordConcentration

/-!
# Local distributions of a circular word
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- The representative of an integer index on the circle of length 2k+1. -/
def cyclicIndex (k : ℕ) (i : ℤ) : Fin (2*k+1) :=
  ⟨(i % (2*(k:ℤ)+1)).toNat, by
    have := Int.emod_lt_of_pos i (show 0 < 2*(k:ℤ)+1 by omega)
    omega⟩

theorem cyclicIndex_inj {k : ℕ} {i j : ℤ} (hlt : i-j ≤ 2*(k:ℤ)) (hgt : j-i ≤ 2*(k:ℤ))
    (h : cyclicIndex k i = cyclicIndex k j) : i = j := by
  have he := congrArg Fin.val h
  simp only [cyclicIndex] at he
  have h0 : 0 < 2*(k:ℤ)+1 := by omega
  have h1 := Int.emod_nonneg i h0.ne'
  have h2 := Int.emod_nonneg j h0.ne'
  have hm : i ≡ j [ZMOD 2*(k:ℤ)+1] := by unfold Int.ModEq; omega
  rcases lt_trichotomy i j with h'|h'|h'
  · have := Int.le_of_dvd (by omega : 0 < j-i) hm.dvd
    omega
  · exact h'
  · have := Int.le_of_dvd (by omega : 0 < i-j) hm.symm.dvd
    omega

/-- The law of the circular word, obtained from independent letters. -/
noncomputable def circleLaw (k : ℕ) : Measure (Fin (2*k+1) → Fin F.p) :=
  F.lettersZ.map (fun I i => I i.val)

instance (k : ℕ) : IsProbabilityMeasure (F.circleLaw k) :=
  by unfold circleLaw; infer_instance

/-- Translate a circular word before reading its letters. -/
def circleRead (k : ℕ) (i : ℤ) (u : Fin (2*k+1) → Fin F.p) (j : ℤ) : Fin F.p :=
  u (cyclicIndex k (i+j))

theorem circle_restrict (k : ℕ) (i b : ℤ) :
    let T := Ico b (b + 2*(k:ℤ))
    IdentDistrib (fun u (j : T) => F.circleRead k i u j.val)
      (fun (I : ℤ → Fin F.p) (j : T) => I j.val) (F.circleLaw k) F.lettersZ := by
  intro T
  refine ⟨(measurable_of_finite _).aemeasurable,(Measurable.of_eval (fun j : T => measurable_pi_apply j.val)).aemeasurable,?_⟩
  let f := fun j : T => ((cyclicIndex k (i+j.val)).val : ℤ)
  have hf : Function.Injective f := by
    intro x y he
    have hx := mem_Ico.mp x.property
    have hy := mem_Ico.mp y.property
    have h : cyclicIndex k (i+x.val) = cyclicIndex k (i+y.val) :=
      Fin.ext (by unfold f at he; omega)
    have := cyclicIndex_inj (by omega) (by omega) h
    exact Subtype.ext (by omega)
  unfold circleLaw
  rw [Measure.map_map (measurable_of_finite _) (by fun_prop)]
  have h := F.iIndepFun_lettersZ.precomp hf
  have h' := F.iIndepFun_lettersZ.precomp (g := fun j : T => j.val) Subtype.val_injective
  refine (h.map_fun_eq_pi_map (by intro j; exact (measurable_pi_apply _).aemeasurable)).trans ?_
  refine Eq.trans ?_ (h'.map_fun_eq_pi_map
    (by intro j; exact (measurable_pi_apply _).aemeasurable)).symm
  congr 1
  funext j
  unfold lettersZ
  exact (measurePreserving_eval_infinitePi _ _).map_eq.trans
    (measurePreserving_eval_infinitePi (fun _ : ℤ => uniformOn (Set.univ : Set (Fin F.p))) j.val).map_eq.symm

/-- Each lag occurs once as the second origin ranges around the circle. -/
theorem circle_lags (k : ℕ) (i : ℤ) (f : Fin (2*k+1) → ℝ) :
    ∑ a ∈ Icc (-(k:ℤ)) k, f (cyclicIndex k (i+a)) = ∑ j, f j := by
  let T := Icc (-(k:ℤ)) k
  let g := fun a : ℤ => cyclicIndex k (i+a)
  have hi : Set.InjOn g T := by
    intro a ha b hb he
    have h1 := mem_Icc.mp ha
    have h2 := mem_Icc.mp hb
    unfold g at he
    have := cyclicIndex_inj (by omega) (by omega) he
    omega
  have heq : T.image g = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn hi,card_univ,Fintype.card_fin,Int.card_Icc]
    omega
  exact (sum_image hi).symm.trans (congrArg (fun s => ∑ j ∈ s, f j) heq)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
