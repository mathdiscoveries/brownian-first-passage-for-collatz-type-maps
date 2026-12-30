/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BlockFull

/-!
# Return to the unit interval
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Convert logarithmic time to the unit interval, keeping the independent
landing and the original source variable on the same space. -/
theorem joint_of_blocks (hF : F.Admissible) (hv : 0 < F.v)
    {ν : ℝ → Measure Height} (hν : F.IsEntranceLimit ν)
    {k : ℕ} (hk : 1 ≤ k) {B : ℝ} (hB : 0 < B) :
    F.JointCoupling k B ν := by
  obtain ⟨c,hc,h⟩ := F.full_law hF hv hν hk hB
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually h)
  refine ⟨c,1,max 3 X₀,hc,one_pos,le_max_left ..,?_⟩
  intro X hx
  obtain ⟨h3,hx'⟩ := max_le_iff.mp hx
  have hx0 : 0 < X := by linarith
  let L := Real.log X
  have hl : 0 < L := Real.log_pos (by linarith)
  obtain ⟨Ω,m,P,N,Z,G,hP,hn,hz,hg,hi,he⟩ := hX₀ X hx'
  rw [Real.exp_log hx0] at hn
  refine ⟨Ω,m,P,N,unitMotion G L,Z,hP,hn.hasLaw,hg.unit hl,hz.hasLaw,?_,?_⟩
  · have hm : Measurable (fun f : ℝ → EuclideanSpace ℝ (Option (Fin k → Fin F.p)) =>
        fun t : unitInterval => (Real.sqrt L)⁻¹ • f (L*t)) :=
      Measurable.of_eval fun t => by fun_prop
    exact hi.comp measurable_id hm
  · rw [one_mul]
    refine (measureReal_mono ?_).trans he
    rintro ω (h'|h'|⟨t,ht⟩) hgood
    · exact hgood.1 h'
    · exact h' hgood.2.1
    · have ht0 : 0 ≤ (t:ℝ) := t.2.1
      have ht1 : (t:ℝ) ≤ 1 := t.2.2
      have hu := hgood.2.2 (L*t) (by positivity) (mul_le_of_le_one_right hl.le ht1)
      rw [Real.rpow_def_of_pos hx0 (1-(t:ℝ)),unitMotion,smul_inv_smul₀
        (Real.sqrt_pos.mpr hl).ne'] at ht
      rw [Real.exp_log hx0,show Real.log X - L*t = Real.log X*(1-t) by unfold L; ring] at hu
      exact ht.not_ge hu

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
