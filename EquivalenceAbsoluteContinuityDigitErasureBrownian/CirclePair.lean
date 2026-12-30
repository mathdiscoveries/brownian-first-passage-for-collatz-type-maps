/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.CircleLaw

/-!
# Two windows on the circle have the prescribed lag law
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Evaluate the local pair of coordinates entirely inside a single arc. -/
theorem circle_pair {k : ℕ} (hk : 1 ≤ k) (i : ℤ) {a : ℤ}
    (ha : a ∈ Icc (-(k:ℤ)) k) (o o' : Option (Fin k → Fin F.p)) :
    (∫ I, F.Yvec k 0 I o * F.Yvec k a I o' ∂F.lettersZ) =
      ∫ u, F.Yvec k 0 (F.circleRead k i u) o *
        F.Yvec k a (F.circleRead k i u) o' ∂F.circleLaw k := by
  let b := min 0 a
  let T := Ico b (b + 2*(k:ℤ))
  let fill := fun (x : T → Fin F.p) (j : ℤ) =>
    if h : j ∈ T then x ⟨j,h⟩ else F.res 0
  let f := fun x => F.Yvec k 0 (fill x) o * F.Yvec k a (fill x) o'
  have hf (I : ℤ → Fin F.p) :
      f (fun j => I j.val) = F.Yvec k 0 I o * F.Yvec k a I o' := by
    have hw (d : ℤ) (hd : d = 0 ∨ d = a) :
        F.windowZ k d (fill (fun j => I j.val)) = F.windowZ k d I := by
      funext l
      have hm : d + (l.val:ℤ) ∈ T := by
        have h := mem_Icc.mp ha
        apply mem_Ico.mpr
        unfold b
        omega
      simp [fill,windowZ,hm]
    unfold f
    simp only [F.Yvec_center hk,hw 0 (Or.inl rfl),hw a (Or.inr rfl)]
  have h := ((F.circle_restrict k i b).comp (measurable_of_finite f)).integral_eq
  exact (integral_congr_ae (ae_of_all _ (fun I => (hf I).symm))).trans
    (h.symm.trans (integral_congr_ae (ae_of_all _ (fun u => hf (F.circleRead k i u)))))

theorem circle_translate (k : ℕ) (i a : ℤ) (u : Fin (2*k+1) → Fin F.p)
    (o : Option (Fin k → Fin F.p)) :
    F.Yvec k a (F.circleRead k i u) o =
      F.Yvec k 0 (F.circleRead k (cyclicIndex k (i+a)).val u) o := by
  have he : F.circleRead k ((cyclicIndex k (i+a)).val:ℤ) u =
      fun j => F.circleRead k i u (a+j) := by
    funext j
    have hn := Int.emod_nonneg (i+a) (by omega : 2*(k:ℤ)+1 ≠ 0)
    unfold circleRead
    congr 1
    apply Fin.ext
    simp only [cyclicIndex,Int.toNat_of_nonneg hn,Int.emod_add_emod,add_assoc]
  rw [he]
  cases o <;> simp [Yvec]

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
