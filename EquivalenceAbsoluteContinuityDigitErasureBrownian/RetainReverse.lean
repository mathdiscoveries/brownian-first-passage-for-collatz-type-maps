/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainComparison
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.LocalCounts

/-!
# The forward sample for a retained inverse word
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Read a forward sample in the order of the inverse word. -/
def reversedWindow (n : ℕ) (I : ℤ → Fin F.p) : Fin n → Fin F.p :=
  fun i => I (i.rev.val : ℤ)

theorem reversedWindow_law (a n : ℕ) :
    F.lettersZ.map (F.reversedWindow n) = F.letters.map (F.middleWord a n) := by
  have h := F.iIndepFun_lettersZ.precomp (g := fun i : Fin n => (i.rev.val : ℤ))
    (by intro i j hij; exact Fin.revPerm.injective (Fin.ext (by change i.rev.val = j.rev.val; change (i.rev.val:ℤ) = (j.rev.val:ℤ) at hij; exact_mod_cast hij)))
  have h' := F.iIndepFun_letters.precomp (g := fun i : Fin n => a+i.val)
    (by intro i j hij; exact Fin.ext (by dsimp at hij; omega))
  refine (h.map_fun_eq_pi_map (by intro i; exact (measurable_pi_apply _).aemeasurable)).trans ?_
  refine Eq.trans ?_ (h'.map_fun_eq_pi_map
    (by intro i; exact (measurable_pi_apply _).aemeasurable)).symm
  congr 1
  funext i
  unfold letters lettersZ
  exact (measurePreserving_eval_infinitePi _ _).map_eq.trans
    (measurePreserving_eval_infinitePi (fun _ : ℕ => uniformOn (Set.univ : Set (Fin F.p)))
      (a+i.val)).map_eq.symm

theorem reversedWindow_string (n : ℕ) (I : ℤ → Fin F.p) :
    F.forwardString n (F.extendWord (F.reversedWindow n I)) = List.ofFn (F.windowZ n 0 I) := by
  apply List.ext_getElem?
  intro y
  by_cases h : y < n
  · simp [F.forwardString_getElem?,extendWord,reversedWindow,windowZ,h,
      show n-1-y<n by omega,Fin.val_rev]
    congr 1; omega
  · simp [F.forwardString_getElem?,h]

theorem reversedWindow_sum (n : ℕ) (I : ℤ → Fin F.p) :
    F.wordSum (F.reversedWindow n I) = ∑ i ∈ range n, F.d (I (i:ℤ)) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Equiv.sum_comp Fin.revPerm (fun i : Fin n => F.d (I (i.val:ℤ)))

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
