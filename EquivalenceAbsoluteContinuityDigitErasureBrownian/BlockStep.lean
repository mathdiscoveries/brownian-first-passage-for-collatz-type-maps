/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BlockSplice
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BlockBase
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MotionEndpoint

/-!
# Prepending one independently sampled Gaussian segment
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Extend the coupling backwards. First adjoin an independent motion,
then pull back this entire product law along the transport map. -/
theorem prepend_law {k : ℕ} (hk : 1 ≤ k) {μ : Measure Height}
    {y R T T' l D d K M E r e p b c c' : ℝ} (hy : 0 < y) (hl : 0 < l)
    (hy' : y ≤ Real.exp (R-l)) (hD : l ≤ D) (hd : D ≤ l+d)
    (hT : T-D = R-l) (hT' : T'-d = R-l) (hd' : 0 ≤ d) (hM : 0 ≤ M)
    (hE : K * (Real.sqrt D * Real.log D) + Real.sqrt l * M ≤ E)
    (he0 : 0 ≤ e)
    (he1 : Fintype.card (Option (Fin k → Fin F.p)) * (4*(k : ℝ)) +
      (Real.sqrt D * r + Real.sqrt d * M) + K * (Real.sqrt d * Real.log d) ≤ e)
    (ht : 0 ≤ T) (ht' : 0 ≤ T')
    (hc : (shell (Real.exp T)).real {x | ¬ F.LocalPassage k K T D x} ≤ c)
    (hc' : (shell (Real.exp T')).real {x | ¬ F.LocalPassage k K T' d x} ≤ c')
    (hb : F.BlockTail k M b) (hm : F.BlockMatch k D T' T r)
    (hg : F.BlockLaw k μ y (R-l) T' E p) :
    F.BlockLaw k μ y R T (E+e) (r+(c+(c'+(b+p)))) := by
  obtain ⟨Ω,m,P,N,Z,G,hP,hn,hz,hG,hi,hgood⟩ := hg
  have hs := F.sigma_posSemidef hk
  obtain ⟨Ξ,n,Q,W,hQ,hw⟩ := motion_exists hs
  have hW := motion_endpoint hw hs hl
  have := isProbabilityMeasure_shell (Real.one_le_exp ht)
  have := isProbabilityMeasure_shell (Real.one_le_exp ht')
  have hx : MeasurePreserving (N ∘ Prod.fst) (P.prod Q) (shell (Real.exp T')) :=
    hn.comp measurePreserving_fst
  let U := fun ξ => (Real.sqrt l)⁻¹ • W l ξ
  have hu : Measurable (U ∘ (Prod.snd : Ω × Ξ → Ξ)) := hW.measurable.comp measurable_snd
  have hu' : (P.prod Q).map (Prod.map N U) =
      (shell (Real.exp T')).prod (multivariateGaussian 0 (F.SigmaCov k)) := by
    rw [← Measure.map_prod_map _ _ hn.measurable hW.measurable,hn.map_eq,hW.map_eq]
  obtain ⟨Λ,mΛ,A,J,S,hA,hj,hS,hpair⟩ := hm (P.prod Q) hx hu hu'
  have ha := hG.join hw hl.le
  refine ⟨Λ,mΛ,A,J,Z ∘ Prod.fst ∘ S,(fun t => motionJoin l G W t ∘ S),hA,hj,
    (hz.comp measurePreserving_fst).comp hS,ha.pull hS,independent_pull
      (hz.measurable.comp measurable_fst) (Measurable.of_eval ha.meas)
      (independent_join hz.measurable hG hw hi l) hS,?_⟩
  apply charge_bad hpair
  apply charge_bad (pull_bad hj hc)
  apply charge_bad (pull_bad (hx.comp hS) hc')
  apply charge_bad (pull_bad (measurePreserving_snd.comp hS) (hb Q hw l hl))
  refine (measureReal_mono ?_).trans (pull_bad (measurePreserving_fst.comp hS) hgood)
  rintro ω ⟨hw',hx',hx'',hpr,hbad⟩
  by_contra h
  have hw'' (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ l) : ‖W t (S ω).2‖ ≤ Real.sqrt l * M :=
    le_of_not_gt fun h' => hw' ⟨t,h0,h1,h'⟩
  apply hbad
  exact F.prepend_good hk (G := fun t => G t (S ω).1) (W := fun t => W t (S ω).2)
    hy hl hy' hD hd hT hT' hd' hM hE (not_not.mp h) (not_not.mp hx'') (not_not.mp hx')
    hw'' (not_not.mp fun e => hpr (Or.inl e)) (le_of_not_gt fun e => hpr (Or.inr e))
    (fun t h0 h1 => by simpa only [hG.zero,zero_add] using hw'' t h0 h1) he0 he1

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
