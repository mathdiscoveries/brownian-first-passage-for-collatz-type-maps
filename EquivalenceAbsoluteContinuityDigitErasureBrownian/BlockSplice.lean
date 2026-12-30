/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BlockLaw
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BlockCounts
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.LocalPassage

/-!
# Uniform error when prepending a segment
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

theorem block_rescale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} {l D d r M : ℝ} (hl : 0 < l) (hD : l ≤ D) (hd : D ≤ l+d)
    (_hM : 0 ≤ M) (hv : ‖v‖ ≤ Real.sqrt l * M)
    (h : dist ((Real.sqrt D)⁻¹ • u) ((Real.sqrt l)⁻¹ • v) ≤ r) :
    ‖u - v‖ ≤ Real.sqrt D * r + Real.sqrt d * M := by
  have hd' : 0 ≤ d := by linarith
  have hD' := hl.trans_le hD
  have hs : Real.sqrt D - Real.sqrt l ≤ Real.sqrt d := by
    nlinarith [Real.sq_sqrt hl.le,Real.sq_sqrt hd',Real.sq_sqrt hD'.le,
      Real.sqrt_nonneg D,Real.sqrt_nonneg l,Real.sqrt_nonneg d,
      mul_nonneg (Real.sqrt_nonneg l) (Real.sqrt_nonneg d)]
  have hv' : ‖(Real.sqrt l)⁻¹ • v‖ ≤ M := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
    exact hv
  rw [dist_eq_norm] at h
  have he : u - v = Real.sqrt D • ((Real.sqrt D)⁻¹ • u - (Real.sqrt l)⁻¹ • v) +
      (Real.sqrt D - Real.sqrt l) • ((Real.sqrt l)⁻¹ • v) := by
    rw [smul_sub,sub_smul,smul_inv_smul₀ (by positivity),smul_inv_smul₀ (by positivity)]
    abel
  rw [he]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hD))]
  exact add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) (mul_le_mul hs hv'
    (norm_nonneg _) (Real.sqrt_nonneg _))

/-- Compare the incomplete first segment directly. For later times only
its endpoint error and the cost at the shared entrance accumulate. -/
theorem prepend_good {k : ℕ} (hk : 1 ≤ k)
    {x x' : ℕ} {z : Height} {G W : ℝ → EuclideanSpace ℝ (Option (Fin k → Fin F.p))}
    {y R T T' l D d K M E r : ℝ} (hy : 0 < y) (hl : 0 < l)
    (hy' : y ≤ Real.exp (R-l)) (hD : l ≤ D) (hd : D ≤ l+d)
    (hT : T-D = R-l) (hT' : T'-d = R-l) (_hd' : 0 ≤ d) (hM : 0 ≤ M)
    (hE : K * (Real.sqrt D * Real.log D) + Real.sqrt l * M ≤ E)
    (hg : F.BlockGood k y (R-l) T' E x' z G)
    (hx : F.LocalPassage k K T D x) (hx' : F.LocalPassage k K T' d x')
    (hw : ∀ t : ℝ, 0 ≤ t → t ≤ l → ‖W t‖ ≤ Real.sqrt l * M)
    (he : F.hit (Real.exp (T-D)) x = F.hit (Real.exp (T-D)) x')
    (ha : dist ((Real.sqrt D)⁻¹ • F.Vk k (Real.exp T) x (Real.exp (T-D)))
        ((Real.sqrt l)⁻¹ • W l) ≤ r)
    (hb : ∀ t : ℝ, 0 ≤ t → t ≤ l → ‖G 0 + W t‖ ≤ Real.sqrt l * M)
    {e : ℝ} (he0 : 0 ≤ e)
    (he1 : Fintype.card (Option (Fin k → Fin F.p)) * (4*(k : ℝ)) +
      (Real.sqrt D * r + Real.sqrt d * M) + K * (Real.sqrt d * Real.log d) ≤ e) :
    F.BlockGood k y R T (E+e) x z (fun u => G (max 0 (u-l)) + W (min u l)) := by
  rw [hT] at he ha
  obtain ⟨ht,hh⟩ := F.matched_tail hy' he hg.1
  refine ⟨ht,hh.trans hg.2.1,?_⟩
  intro u hu hur
  dsimp only
  by_cases hul : u ≤ l
  · rw [max_eq_right (hy'.trans (Real.exp_le_exp.mpr (by linarith))),
      max_eq_left (by linarith : u-l ≤ 0),min_eq_left hul]
    obtain ⟨s,_,_,_,_,hs⟩ := hx (Real.exp (R-u)) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_le_exp.mpr (by linarith))
    exact (norm_sub_le ..).trans ((add_le_add hs (hb u hu hul)).trans (by linarith))
  have hlu := le_of_not_ge hul
  rw [max_eq_right (sub_nonneg.mpr hlu),min_eq_right hlu]
  have hu' := hg.2.2 (u-l) (sub_nonneg.mpr hlu) (by linarith)
  rw [show R-l-(u-l) = R-u by ring] at hu'
  let a := max y (Real.exp (R-u))
  let b := Real.exp (R-l)
  have hab : a ≤ b := max_le hy' (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨s,_,_,_,_,hs⟩ := hx' b (by unfold b; rw [hT']) (Real.exp_le_exp.mpr (by linarith))
  have hj := F.splice_vector hk (Real.exp_pos T) (Real.exp_pos T') (hy.trans_le (le_max_left ..))
    hab (F.time_split (le_max_left ..) ht).1 (F.time_split (le_max_left ..) hg.1).1 he
  have hu'' := block_rescale hl hD hd hM (hw l hl.le le_rfl) ha
  let V := F.Vk k (Real.exp T) x
  let U := F.Vk k (Real.exp T') x'
  have eq : V a - (G (u-l) + W l) =
      ((V a - V b) - (U a - U b)) + (V b - W l) - U b + (U a - G (u-l)) := by abel
  rw [eq]
  exact (norm_add_le ..).trans ((add_le_add ((norm_sub_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add hj hu'')) hs)) hu').trans (by linarith))

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
