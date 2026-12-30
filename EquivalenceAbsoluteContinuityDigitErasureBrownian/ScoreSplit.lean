/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Score

/-!
# Independence of projected statistics across a window gap
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

variable {k : ℕ} (θ : Option (Fin k → Fin F.p) → ℝ)

/-- Split the score process before the discarded gap and after it.
The first test may use any functional of the scores through index l. -/
theorem score_split (hk : 1 ≤ k) (l n : ℕ) (f : (ℕ → ℝ) → ℝ)
    (hf : ∀ x y, (∀ j ≤ l, x j = y j) → f x = f y) :
    IndepFun (fun I => f (fun j => F.score θ j I))
      (fun I => ∑ j ∈ Ico (l+1+k) n, F.score θ j I) F.lettersZ := by
  let A := Ico (0:ℤ) ((l:ℤ)+1+k)
  let B := Ico ((l:ℤ)+1+k) ((n:ℤ)+k)
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro a ha hb
    exact ((mem_Ico.mp ha).2.not_ge (mem_Ico.mp hb).1)
  let fill (T : Finset ℤ) (a : T → Fin F.p) (j : ℤ) :=
    if h : j ∈ T then a ⟨j,h⟩ else F.res 0
  have heq (T : Finset ℤ) (I : ℤ → Fin F.p) (j : ℕ)
      (hj : Ico (j:ℤ) ((j:ℤ)+k) ⊆ T) :
      F.score θ j (fill T (fun a => I a.val)) = F.score θ j I :=
    F.score_local hk θ _ (fun a ha => by simp [fill,hj ha])
  have hi := F.iIndepFun_lettersZ.indepFun_finset A B hd (fun _ => measurable_pi_apply _)
  refine (hi.comp (measurable_of_finite (fun a => f (fun j => F.score θ j (fill A a))))
    (measurable_of_finite (fun b => ∑ j ∈ Ico (l+1+k) n, F.score θ j (fill B b)))).congr
    (ae_of_all _ fun I => hf _ _ (fun j hj => heq _ _ _ ?_))
    (ae_of_all _ fun I => sum_congr rfl fun j hj => heq _ _ _ ?_)
  · intro a ha
    have := mem_Ico.mp ha
    exact mem_Ico.mpr (by omega)
  · intro a ha
    have := mem_Ico.mp ha
    have := mem_Ico.mp hj
    exact mem_Ico.mpr (by omega)

theorem score_indep_quad (hk : 1 ≤ k) (i n : ℕ) :
    IndepFun (fun I => F.score θ i I ^ 2/2 +
      F.score θ i I * ∑ j ∈ Ico (i+1) (i+1+k), F.score θ j I)
      (fun I => ∑ j ∈ Ico (i+1+2*k) n, F.score θ j I) F.lettersZ := by
  rw [show i+1+2*k = i+k+1+k by omega]
  refine F.score_split θ hk (i+k) n
    (fun x => x i ^ 2/2 + x i * ∑ j ∈ Ico (i+1) (i+1+k), x j) ?_
  intro x y h
  simp only [h i (by omega)]
  rw [sum_congr (s₁ := Ico (i+1) (i+1+k)) rfl
    (fun j hj => h j (by have := mem_Ico.mp hj; omega))]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
