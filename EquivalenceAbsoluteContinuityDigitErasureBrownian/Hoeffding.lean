/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ErasureConverse
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ErasureSetup
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Hoeffding's inequality for the letters (Lemma 2(a) of the written proof)

* `Table.letters_sum_ge_le`: for `g` with values in `[a, b]` and `r ≥ 0`,
  `P(Σ_{i<n} (g(J_i) − E g) ≥ r) ≤ exp(−2 r² / (n (b − a)²))`.
* `Table.letters_sum_le_le`: the same bound for the lower tail (`r ≥ 0`).
* `Table.letters_expSum_gt_le`, `Table.letters_expSum_lt_le`, `Table.letters_expSum_dev_le`:
  the tails of `S_n − μ n` for `r ≥ 0`, with `b − a = d* = max_j d_j`.
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace Table

variable (F : Table)

/-- Hoeffding's inequality for a bounded function of i.i.d. uniform letters: if `g` takes values
in `[a, b]` and `r ≥ 0`, then `P(Σ_{i<n} (g(J_i) − E g(J_1)) ≥ r) ≤ exp(−2 r² / (n (b − a)²))`. -/
theorem letters_sum_ge_le (g : Fin F.p → ℝ) {a b : ℝ} (hg : ∀ j, g j ∈ Set.Icc a b) (n : ℕ)
    {r : ℝ} (hr : 0 ≤ r) :
    F.letters.real {J | r ≤ ∑ i ∈ Finset.range n, (g (J i) - ∫ J, g (J 0) ∂F.letters)} ≤
      Real.exp (-2 * r ^ 2 / (n * (b - a) ^ 2)) := by
  set m := ∫ J, g (J 0) ∂F.letters
  have hind : iIndepFun (fun i (J : ℕ → Fin F.p) => g (J i) - m) F.letters :=
    (F.iIndepFun_letters).comp (fun _ j => g j - m) (fun _ => measurable_of_finite _)
  have hsub : ∀ i < n, HasSubgaussianMGF (fun J : ℕ → Fin F.p => g (J i) - m)
      ((‖b - a‖₊ / 2) ^ 2) F.letters := by
    intro i _
    have h := hasSubgaussianMGF_of_mem_Icc (μ := F.letters) (X := fun J : ℕ → Fin F.p => g (J i))
      ((measurable_of_finite g).comp (measurable_pi_apply i)).aemeasurable
      (ae_of_all _ fun J => hg (J i))
    have hm : ∫ J, g (J i) ∂F.letters = m :=
      ((F.identDistrib_letters i).comp (measurable_of_finite g)).integral_eq
    rw [hm] at h
    exact h
  have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind hsub hr
  refine h.trans (le_of_eq (congrArg Real.exp ?_))
  have hc : ((((‖b - a‖₊ / 2) ^ 2 : ℝ≥0)) : ℝ) = (b - a) ^ 2 / 4 := by
    push_cast
    rw [Real.norm_eq_abs, div_pow, sq_abs]
    norm_num
  rw [hc, show 2 * (n : ℝ) * ((b - a) ^ 2 / 4) = (n * (b - a) ^ 2) / 2 by ring,
    div_div_eq_mul_div]
  ring

/-- The lower tail: `P(Σ_{i<n} (g(J_i) − E g(J_1)) ≤ −r) ≤ exp(−2 r² / (n (b − a)²))`. -/
theorem letters_sum_le_le (g : Fin F.p → ℝ) {a b : ℝ} (hg : ∀ j, g j ∈ Set.Icc a b) (n : ℕ)
    {r : ℝ} (hr : 0 ≤ r) :
    F.letters.real {J | ∑ i ∈ Finset.range n, (g (J i) - ∫ J, g (J 0) ∂F.letters) ≤ -r} ≤
      Real.exp (-2 * r ^ 2 / (n * (b - a) ^ 2)) := by
  have h := F.letters_sum_ge_le (fun j => -g j) (a := -b) (b := -a)
    (fun j => ⟨neg_le_neg (hg j).2, neg_le_neg (hg j).1⟩) n hr
  rw [show -a - -b = b - a by ring] at h
  refine le_trans (le_of_eq (congrArg F.letters.real ?_)) h
  ext J
  simp only [Set.mem_ofPred_eq, integral_neg]
  rw [show ∑ i ∈ Finset.range n, (-g (J i) - -∫ J, g (J 0) ∂F.letters) =
      -∑ i ∈ Finset.range n, (g (J i) - ∫ J, g (J 0) ∂F.letters) by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring]
  constructor <;> intro h <;> linarith

/-- `Σ_{i<n} (d_{J_i} − μ) = S_n − μ n`. -/
theorem sum_d_sub_mu (n : ℕ) (J : ℕ → Fin F.p) :
    ∑ i ∈ Finset.range n, ((F.d (J i) : ℝ) - ∫ J, (F.d (J 0) : ℝ) ∂F.letters) =
      (F.expSum n J : ℝ) - F.mu * n := by
  rw [F.integral_d_letters, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, expSum]
  push_cast
  ring

theorem d_mem_Icc (j : Fin F.p) : (F.d j : ℝ) ∈ Set.Icc 0 (F.dstar : ℝ) :=
  ⟨Nat.cast_nonneg _, by exact_mod_cast Finset.le_sup (f := F.d) (Finset.mem_univ j)⟩

/-- Upper tail of the exponent sum: `P(S_n ≥ μ n + r) ≤ exp(−2 r² / (n d*²))`. -/
theorem letters_expSum_gt_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    F.letters.real {J | F.mu * n + r ≤ (F.expSum n J : ℝ)} ≤
      Real.exp (-2 * r ^ 2 / (n * (F.dstar : ℝ) ^ 2)) := by
  have h := F.letters_sum_ge_le (fun j => (F.d j : ℝ)) F.d_mem_Icc n hr
  rw [sub_zero] at h
  refine le_trans (le_of_eq (congrArg F.letters.real ?_)) h
  ext J
  simp only [Set.mem_ofPred_eq, F.sum_d_sub_mu]
  constructor <;> intro h <;> linarith

/-- Lower tail of the exponent sum: `P(S_n ≤ μ n − r) ≤ exp(−2 r² / (n d*²))`. -/
theorem letters_expSum_lt_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    F.letters.real {J | (F.expSum n J : ℝ) ≤ F.mu * n - r} ≤
      Real.exp (-2 * r ^ 2 / (n * (F.dstar : ℝ) ^ 2)) := by
  have h := F.letters_sum_le_le (fun j => (F.d j : ℝ)) F.d_mem_Icc n hr
  rw [sub_zero] at h
  refine le_trans (le_of_eq (congrArg F.letters.real ?_)) h
  ext J
  simp only [Set.mem_ofPred_eq, F.sum_d_sub_mu]
  constructor <;> intro h <;> linarith

/-- Lemma 2(a) for the exponent sums: `P(|S_n − μ n| ≥ r) ≤ 2 exp(−2 r² / (n d*²))`. -/
theorem letters_expSum_dev_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    F.letters.real {J | r ≤ |(F.expSum n J : ℝ) - F.mu * n|} ≤
      2 * Real.exp (-2 * r ^ 2 / (n * (F.dstar : ℝ) ^ 2)) := by
  have hsub : {J : ℕ → Fin F.p | r ≤ |(F.expSum n J : ℝ) - F.mu * n|} ⊆
      {J | F.mu * n + r ≤ (F.expSum n J : ℝ)} ∪ {J | (F.expSum n J : ℝ) ≤ F.mu * n - r} := by
    intro J hJ
    simp only [Set.mem_ofPred_eq] at hJ
    rcases le_abs'.mp hJ with h | h
    · right; simp only [Set.mem_ofPred_eq]; linarith
    · left; simp only [Set.mem_ofPred_eq]; linarith
  calc F.letters.real {J | r ≤ |(F.expSum n J : ℝ) - F.mu * n|}
      ≤ F.letters.real ({J | F.mu * n + r ≤ (F.expSum n J : ℝ)} ∪
          {J | (F.expSum n J : ℝ) ≤ F.mu * n - r}) := measureReal_mono hsub
    _ ≤ F.letters.real {J | F.mu * n + r ≤ (F.expSum n J : ℝ)} +
          F.letters.real {J | (F.expSum n J : ℝ) ≤ F.mu * n - r} := measureReal_union_le _ _
    _ ≤ _ := by
        have := F.letters_expSum_gt_le n hr
        have := F.letters_expSum_lt_le n hr
        linarith

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
