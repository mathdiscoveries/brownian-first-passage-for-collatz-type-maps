/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ScorePhase
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.LocalPrefix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Diagonal normalization of window scores and their Gaussian target
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped Matrix RealInnerProductSpace

/-- Diagonally scaled, normalized sum of n overlapping scores. -/
noncomputable def scaledPrefix {k : ℕ} (D : Option (Fin k → Fin F.p) → ℝ) (n : ℕ)
    (I : ℤ → Fin F.p) : EuclideanSpace ℝ (Option (Fin k → Fin F.p)) :=
  WithLp.toLp 2 fun o => D o * F.prefixVec k n I o / Real.sqrt n

theorem scaledPrefix_meas {k : ℕ} (hk : 1 ≤ k) (D : Option (Fin k → Fin F.p) → ℝ)
    (n : ℕ) : Measurable (F.scaledPrefix D n) := by
  refine (MeasurableEquiv.toLp 2 (_ → ℝ)).measurable.comp ?_
  exact Measurable.of_eval fun o => (measurable_const.mul
    (Finset.measurable_fun_sum (range n) fun i _ => F.Yvec_meas hk (0+(i:ℤ)) o)).div_const _

theorem scaledPrefix_inner {k : ℕ} (D : Option (Fin k → Fin F.p) → ℝ)
    (n : ℕ) (I : ℤ → Fin F.p) (x : EuclideanSpace ℝ (Option (Fin k → Fin F.p))) :
    ⟪F.scaledPrefix D n I,x⟫ =
      ∑ i ∈ range n, F.score (fun o => x o * D o / Real.sqrt n) i I := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,scaledPrefix,
    WithLp.ofLp_toLp,prefixVec,zero_add,dotProduct,score]
  rw [sum_comm (s := range n)]
  refine sum_congr rfl fun o _ => ?_
  rw [← mul_sum]
  ring

theorem scaledPrefix_phase {k : ℕ} (hk : 1 ≤ k) (D : Option (Fin k → Fin F.p) → ℝ)
    (n : ℕ) (x : EuclideanSpace ℝ (Option (Fin k → Fin F.p))) :
    charFun (F.lettersZ.map (F.scaledPrefix D n)) x =
      ∫ I, unitPhase (∑ i ∈ range n, F.score (fun o => x o * D o / Real.sqrt n) i I)
        ∂F.lettersZ := by
  rw [charFun_apply,integral_map (F.scaledPrefix_meas hk D n).aemeasurable
    (by fun_prop)]
  simp only [F.scaledPrefix_inner,unitPhase,mul_comm _ Complex.I]

theorem projected_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ι → ℝ) (M : Matrix ι ι ℝ) (x : ι → ℝ) {n : ℕ} (hn : 0 < n) :
    let θ := fun o => x o * D o / Real.sqrt n
    (n:ℝ) * (θ ⬝ᵥ (M *ᵥ θ)) =
      x ⬝ᵥ ((Matrix.diagonal D * M * (Matrix.diagonal D).transpose) *ᵥ x) := by
  intro θ
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := Real.sq_sqrt hn'.le
  simp only [dotProduct,Matrix.mulVec,Matrix.diagonal_transpose,
    Matrix.mul_diagonal,Matrix.diagonal_mul,mul_sum]
  refine sum_congr rfl fun o _ => sum_congr rfl fun j _ => ?_
  unfold θ
  field_simp
  rw [hs]
  ring

theorem projected_gaussian {k : ℕ} (hk : 1 ≤ k) (D : Option (Fin k → Fin F.p) → ℝ)
    {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Option (Fin k → Fin F.p))) :
    let θ := fun o => x o * D o / Real.sqrt n
    charFun (multivariateGaussian 0
      (Matrix.diagonal D * F.Gamma k * (Matrix.diagonal D).transpose)) x =
        (Real.exp (-(n:ℝ)*((θ ⬝ᵥ (F.Gamma k *ᵥ θ))/2)):ℂ) := by
  intro θ
  have hM : (Matrix.diagonal D * F.Gamma k * (Matrix.diagonal D).transpose).PosSemidef :=
    by simpa using (F.gamma_posSemidef hk).mul_mul_conjTranspose_same (Matrix.diagonal D)
  rw [charFun_multivariateGaussian hM, inner_zero_right, ← projected_diagonal D _ _ hn,
    Complex.ofReal_exp]
  push_cast
  unfold θ
  congr 1
  ring

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
