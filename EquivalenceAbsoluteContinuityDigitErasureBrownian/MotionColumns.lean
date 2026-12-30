/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MotionLine

/-!
# Vector Brownian motion by covariance factorization
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
open scoped MatrixOrder Matrix.Norms.L2Operator NNReal ProbabilityTheory
variable {ι Ω Ξ : Type} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {X : ℝ → Ω → EuclideanSpace ℝ ι} {Y : ℝ → Ξ → EuclideanSpace ℝ ι}
  {C D : ℝ → ℝ → ι → ι → ℝ} {S : Matrix ι ι ℝ}

/-- Assemble independent scalar motions by adjoining one factor at a time. -/
theorem motion_columns (A : Matrix ι ι ℝ) (I : Finset ι) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ ι),
      IsProbabilityMeasure P ∧
      MotionData X (fun s t i j => max (min s t) 0 * ∑ l ∈ I, A i l * A j l) P := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using motion_line (0 : EuclideanSpace ℝ ι)
  | @insert l I hl ih =>
    obtain ⟨Ω,m,P,X,hp,h⟩ := ih
    obtain ⟨Ξ,n,Q,Y,hq,g⟩ := motion_line (WithLp.toLp 2 (fun i => A i l))
    refine ⟨Ξ × Ω,inferInstance,Q.prod P,(fun t ω => Y t ω.1 + X t ω.2),inferInstance,?_⟩
    simpa only [Finset.sum_insert hl,mul_add,WithLp.ofLp_toLp] using g.add h

/-- Existence for singular as well as nonsingular covariance. -/
theorem motion_exists [DecidableEq ι] (hs : S.PosSemidef) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ ι),
      IsProbabilityMeasure P ∧ MotionData X (motionCov S) P := by
  have h : (CFC.sqrt S) * Matrix.conjTranspose (CFC.sqrt S) = S := by
    rw [show Matrix.conjTranspose (CFC.sqrt S) = CFC.sqrt S from (CFC.sqrt_nonneg S).isSelfAdjoint,
      CFC.sqrt_mul_sqrt_self _ hs.nonneg]
  have he (i j) : ∑ l, CFC.sqrt S i l * CFC.sqrt S j l = S i j := by
    simpa [Matrix.mul_apply] using congrArg (fun A => A i j) h
  unfold motionCov
  simpa only [he] using motion_columns (CFC.sqrt S) Finset.univ

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
